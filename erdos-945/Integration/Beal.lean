import Integration.Pair
import Integration.Vanishing
import OAI.NumberTheory.Beal.SpectralBound.Inequality

/-! Erdős 945. The proof uses the spectral inequality from OpenAI's Lean proof
of Beal's conjecture. The absolute spectral height inequality is not a premise. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Erdos945

theorem distinct_values {X : ℝ} {n H : ℕ} (hx : 4 ≤ log X)
    (hl : 1 ≤ log (log X)) (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H) :
    (distinct n H : ℝ)/H ≤ 18 / (H:ℝ)^((1:ℝ)/4) + 650 * scale X / √(H:ℝ) :=
  relative_of_spectral OAI.NumberTheory.Beal.Spectral.inequality hx hl hn hs

theorem vanishing_fraction {α : Type*} {l : Filter α}
    (X : α → ℝ) (n H : α → ℕ) (hx : Tendsto X l atTop)
    (hn : ∀ᶠ i in l, (n i:ℝ)+H i ≤ X i)
    (hs : Tendsto (fun i => (H i:ℝ)/(scale (X i))^2) l atTop) :
    Tendsto (fun i => (distinct (n i) (H i):ℝ)/H i) l (𝓝 0) :=
  vanishing_of_spectral OAI.NumberTheory.Beal.Spectral.inequality X n H hx hn hs

theorem quadratic_bound :
    ∀ᶠ X : ℝ in atTop, (F X : ℝ) ≤ (660 * scale X)^2 :=
  quadratic_of_spectral OAI.NumberTheory.Beal.Spectral.inequality

theorem subquadratic_log :
    (fun X : ℝ => (F X:ℝ)) =o[atTop] (fun X : ℝ => (log X)^2) :=
  little_o quadratic_bound

theorem pairs_in_short_intervals :
    ∀ᶠ X : ℝ in atTop, ∃ a b : ℕ, a ≠ b ∧
      (a:ℝ) ∈ Set.Icc X (X + (1321 * scale X)^2) ∧
      (b:ℝ) ∈ Set.Icc X (X + (1321 * scale X)^2) ∧ τ a = τ b :=
  explicit_pairs quadratic_bound

theorem erdos_945 : Erdos945Prop :=
  ⟨fun _ => (2:ℝ), Asymptotics.isBigO_const_const 2
    (show (1:ℝ) ≠ 0 by norm_num) (atTop : Filter ℝ), explicit_polylog quadratic_bound⟩

theorem erdos_945.variants.constant : Erdos945Constant :=
  ⟨2, by norm_num, pair_square quadratic_bound⟩

theorem erdos_945.variants.equivalence : Erdos945Prop ↔ Erdos945Constant :=
  Erdos945.equivalence

end Erdos945
