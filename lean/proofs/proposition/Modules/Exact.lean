import Model
import Target

namespace Detection

theorem frozen : wishpool_target_prop ↔
    ∃ eta : ℝ, 3/7 < eta ∧ eta ≤ 1 ∧ ∀ p : Box, isNoSignalling p → isLocal (lossy eta p) := Iff.rfl

end Detection
#print axioms Detection.frozen
