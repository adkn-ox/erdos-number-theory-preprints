import Integration.Global
import Integration.Release
import ErdosLean.Upper

/-! Erdős 451. The full upper-bound target, with no arithmetic or geometric
hypotheses. The core input is the rational logarithmic Jacobian theorem
from OpenAI's Lean proof of Vojta's conjecture. -/

namespace Erdos451

theorem gcd_bound : GcdBound := Shear.gcd_from_jacobian release383_jacobian

theorem erdos_451.upper_bound :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (least k : ℝ) < Real.exp (ε * (k:ℝ)) :=
  upper_of_gcd gcd_bound

end Erdos451

