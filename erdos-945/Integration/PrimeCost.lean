import Integration.Stability
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

/-! The two-slot comparison from release 385 bounds the number of large primes
whose squares divide some integer of a prescribed block. -/

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open NumberField Real Finset
open scoped Classical
noncomputable section
namespace Erdos945.Spectral

variable {n H : ℕ} (a : Test n H)
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]

include K in
lemma over_field (hsi : SpectralInequality) {X : ℝ} (hx : 4 ≤ log X)
    (hl : 1 ≤ log (log X)) (hn : (n:ℝ)+H ≤ X) :
    a.P.card * weight (cutoff H) ≤ 20 * log X := by
  by_contra! many
  let I := band (cutoff_ge a.pos)
  let d : Input K := data n H I a.flags a.fits (a.stable hx hl hn many) a.finite
  let g (p : ℕ) := log (cutoff H) * weight (cutoff H) -
    weight (cutoff H) * (flag (cutoff_ge a.pos) (a.j p)).fee (gram (first n H) (second n H))
  let f (v : FinPlace K) := (d.flag v).psi d.band +
    2*d.band.width*d.δ v - (d.flag v).w*d.S v
  have he (v : FinPlace K) : f v =
      (a.flags v).psi I - (a.flags v).w*(a.flags v).fee (gram (first n H) (second n H)) := by
    have hz : d.δ v = 0 := delta_point v n
    have hc : d.S v = (a.flags v).fee (gram (first n H) (second n H)) :=
      cost_eq _ _ _ _ _ _ _ _
    unfold f
    rw [hz,mul_zero,add_zero,hc]
    rfl
  have hs : (∑ᶠ v : FinPlace K, v.place.weight * f v) = ∑ p ∈ a.P, g p := by
    apply on_primes K a.P a.prime
    · intro v hv
      rw [he,Test.flags,ite_eq_left hv,psi]
      rfl
    · intro v hv
      rw [he,Test.flags,ite_eq_right hv,idle_null.psi_eq_zero]
      simp [idle]
  have hb : (∑ᶠ v : FinPlace K, v.place.weight * f v) ≤
      I.width * (d.j + 2*I.len + 4*theta I) := hsi d
  have hj : d.j = log (first n H * second n H)/2 := j_eq _ _ _ _ _ _ _
  rw [hs,hj] at hb
  have cost : ∑ p ∈ a.P, g p ≤ 20*log X := hb.trans (cost_bound hx hn a.pos)
  have lower : (a.P.card:ℝ)*weight (cutoff H) ≤ ∑ p ∈ a.P, g p := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    have he' := mul_le_mul_of_nonneg_left (fee_bound n a.pos (a.shift p hp).2)
      (wpos (cutoff_ge a.pos)).le
    unfold g
    linarith
  exact many.not_ge (lower.trans cost)

/-- Pass to a totally complex Galois field as required in the upstream theorem.
The rational prime weights still sum to one over every prime. -/
theorem prime_budget (hsi : SpectralInequality) {X : ℝ} (hx : 4 ≤ log X)
    (hl : 1 ≤ log (log X)) (hn : (n:ℝ)+H ≤ X) :
    a.P.card * weight (cutoff H) ≤ 20 * log X := by
  let E := CyclotomicField 4 ℚ
  have : IsCyclotomicExtension {4} ℚ E := by
    convert CyclotomicField.isCyclotomicExtension 4 ℚ using 1
    exact Subsingleton.elim _ _
  let : IsGalois ℚ E := IsCyclotomicExtension.isGalois {4} ℚ E
  let : IsTotallyComplex E :=
    IsCyclotomicExtension.Rat.isTotallyComplex E (by decide : 2 < 4)
  exact over_field a E hsi hx hl hn

end Erdos945.Spectral
