import Model

namespace Detection

variable {ι : Type} [Fintype ι]

def mixture (w : ι → ℝ) (p : ι → Box) : Box := fun x y a b => ∑ i,w i * p i x y a b

theorem lossy_mixture (eta : ℝ) (w : ι → ℝ) (p : ι → Box) (hw : ∑ i,w i=1)
    (x : Fin 5) (y : Fin 6) (a b : Option Bool) :
    lossy eta (mixture w p) x y a b = ∑ i,w i * lossy eta (p i) x y a b := by
  cases a with
  | none =>
    cases b with
    | none => simp [lossy,← Finset.sum_mul,hw]
    | some b =>
      simp only [lossy,mixture,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro a ha
      ring
  | some a =>
    cases b with
    | none =>
      simp only [lossy,mixture,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro b hb
      ring
    | some b =>
      simp only [lossy,mixture,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

set_option maxRecDepth 4096 in
theorem local_mixture (eta : ℝ) (w : ι → ℝ) (p : ι → Box) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hp : ∀ i,isLocal (lossy eta (p i))) : isLocal (lossy eta (mixture w p)) := by
  classical
  choose v hv hV he using hp
  let u : ι × Strategy → ℝ := fun it => w it.1 * v it.1 it.2
  apply local_of_ensemble u Prod.snd
  · intro it
    exact mul_nonneg (hw _) (hv _ _)
  · rw [Fintype.sum_prod_type]
    simpa [u,← Finset.mul_sum,hV] using hW
  · intro x y a b
    rw [lossy_mixture eta w p hW,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i x y a b,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    unfold u indicator
    ring

end Detection
#print axioms Detection.local_mixture
