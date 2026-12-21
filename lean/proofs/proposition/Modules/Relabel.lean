import Model

namespace Detection

def relabel (f : Pattern) (rx : Fin 5 → Fin 5) (cy : Fin 6 → Fin 6)
    (flipA : Fin 5 → Bool) (flipB : Fin 6 → Bool) : Pattern :=
  fun x y => (f (rx x) (cy y) != flipA x) != flipB y

def flipOutcome (r : Bool) (a : Option Bool) : Option Bool := a.map (fun x => x != r)

theorem flipOutcome_invol (r : Bool) (a : Option Bool) : flipOutcome r (flipOutcome r a) = a := by
  rcases a with _ | (_ | _) <;> cases r <;> rfl

theorem flipOutcome_eq (r : Bool) (a b : Option Bool) : flipOutcome r a = b ↔ a = flipOutcome r b := by
  constructor <;> intro h <;> have he := congrArg (flipOutcome r) h <;> simpa [flipOutcome_invol] using he

theorem lossy_relabel (eta : ℝ) (f : Pattern) (rx : Fin 5 → Fin 5) (cy : Fin 6 → Fin 6)
    (flipA : Fin 5 → Bool) (flipB : Fin 6 → Bool) (x : Fin 5) (y : Fin 6) (a b : Option Bool) :
    lossy eta (pr (relabel f rx cy flipA flipB)) x y a b =
      lossy eta (pr f) (rx x) (cy y) (flipOutcome (flipA x) a) (flipOutcome (flipB y) b) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    cases ha : flipA x <;> cases hb : flipB y <;> cases hf : f (rx x) (cy y) <;>
    simp [lossy, flipOutcome, relabel, pr, ha, hb, hf]

set_option maxRecDepth 4096 in
theorem local_relabel {eta : ℝ} (f : Pattern) (rx : Fin 5 → Fin 5) (cy : Fin 6 → Fin 6)
    (flipA : Fin 5 → Bool) (flipB : Fin 6 → Bool) (h : isLocal (lossy eta (pr f))) :
    isLocal (lossy eta (pr (relabel f rx cy flipA flipB))) := by
  obtain ⟨w,hw,hs,h⟩ := h
  let s : Strategy → Strategy := fun t =>
    (fun x => flipOutcome (flipA x) (t.1 (rx x)), fun y => flipOutcome (flipB y) (t.2 (cy y)))
  apply local_of_ensemble w s hw hs
  intro x y a b
  rw [lossy_relabel,h]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [indicator,s,flipOutcome_eq]

end Detection
#print axioms Detection.local_relabel
