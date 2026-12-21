import Integration.Cost
import Integration.Weights

/-! No single line can contain many of the selected primes. -/

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open NumberField Real Finset
open scoped Classical
noncomputable section
namespace Erdos945.Spectral

structure Test (n H : ℕ) where
  pos : 1 ≤ H
  P : Finset ℕ
  j : ℕ → ℕ
  prime : ∀ p ∈ P, p.Prime
  large : ∀ p ∈ P, cutoff H < (p:ℝ)
  shift : ∀ p ∈ P, 0 < j p ∧ j p ≤ H
  dvd : ∀ p ∈ P, p^2 ∣ n + j p

namespace Test
variable {n H : ℕ} (a : Test n H)
variable {K : Type} [Field K] [NumberField K]

def flags (v : FinPlace K) := if v.resPrime.val ∈ a.P then
    flag (cutoff_ge a.pos) (a.j v.resPrime.val) else idle

lemma fits (v : FinPlace K) : (a.flags v).Fits v (fun i => (point K n i : K)) := by
  unfold flags
  split
  · rename_i h
    exact flag_fits _ v n _ (a.shift _ h).1 (a.large _ h) (a.dvd _ h)
  · exact idle_fits _ _

lemma finite : {v : FinPlace K | ¬ (a.flags v).Null}.Finite := by
  apply (above K a.P).finite_toSet.subset
  intro v hv
  apply (mem_above K).mpr
  by_contra hn
  exact hv (by simp [flags,hn,idle_null])

def line (z : Fin 2 → K) (p : ℕ) : Prop := z 1 + a.j p * z 0 = 0

lemma common {z : Fin 2 → K} (hz : z ≠ 0) {p q : ℕ} (hp : a.line z p) (hq : a.line z q) :
    a.j p = a.j q := by
  have hn : z 0 ≠ 0 := by
    intro he
    have hu : z 1 = 0 := by simpa [line,he] using hp
    apply hz
    ext i
    fin_cases i <;> simp [he,hu]
  exact_mod_cast mul_right_cancel₀ hn (add_left_cancel (hp.trans hq.symm))

lemma few {X : ℝ} (hx : 4 ≤ log X) (hl : 1 ≤ log (log X))
    (hn : (n:ℝ)+H ≤ X) {z : Fin 2 → K} (hz : z ≠ 0) :
    ((a.P.filter (a.line z)).card : ℝ) ≤ 4 * log X := by
  by_cases he : (a.P.filter (a.line z)).Nonempty
  · obtain ⟨p,hp⟩ := he
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    have hj := a.shift p hp
    have sub : a.P.filter (a.line z) ⊆ (n+a.j p).primeFactors := by
      intro q hq
      obtain ⟨hq,hq'⟩ := mem_filter.mp hq
      refine Nat.mem_primeFactors.mpr ⟨a.prime q hq, ?_, by omega⟩
      rw [a.common hz hp' hq']
      exact dvd_trans (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)) (a.dvd _ hq)
    have hm : ((n+a.j p : ℕ) : ℝ) ≤ X :=
      le_trans (by exact_mod_cast Nat.add_le_add_left hj.2 n : ((n+a.j p : ℕ) : ℝ) ≤ (n:ℝ)+H) hn
    have hs : scale X ≤ log X := div_le_self (by linarith) hl
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      ((omega_bound (by linarith) (by omega : 0 < n+a.j p) hm).trans (by linarith))
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    linarith

lemma stable {X : ℝ} (hx : 4 ≤ log X) (hl : 1 ≤ log (log X)) (hn : (n:ℝ)+H ≤ X)
    (many : 20 * log X < a.P.card * weight (cutoff H)) :
    Stable (band (cutoff_ge a.pos)) (a.flags (K:=K)) := by
  refine ⟨2, lt_of_le_of_lt (width _) one_lt_two, ?_⟩
  intro z hz
  let w := weight (cutoff H)
  let g (p : ℕ) := if a.line z p then -w/2 else w/2
  rw [on_primes K a.P a.prime g (fun v =>
    if (a.flags v).cross z = 0 then -(a.flags v).w/2 else (a.flags v).w/2) (by
      intro v hv
      simp only [flags,ite_eq_left hv,cross_flag,g,line]
      rfl) (by intro v hv; simp [flags,hv,idle])]
  have he : ∑ p ∈ a.P, g p =
      (a.P.card:ℝ)*w/2 - ((a.P.filter (a.line z)).card:ℝ)*w := by
    have eq (p : ℕ) : g p = w/2 - (if a.line z p then w else 0) := by
      unfold g
      split <;> ring
    simp_rw [eq]
    rw [sum_sub_distrib, ← sum_filter, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    ring
  rw [he]
  have hw : w ≤ 1 := by
    have hp : 0 < cutoff H := lt_of_lt_of_le zero_lt_two (cutoff_ge a.pos)
    exact (div_le_one hp).mpr (by linarith [log_le_sub_one_of_pos hp])
  have hs := mul_le_of_le_one_right
    (Nat.cast_nonneg (α:=ℝ) (a.P.filter (a.line z)).card) hw
  change 20 * log X < a.P.card * w at many
  linarith [a.few hx hl hn hz]

end Test
end Erdos945.Spectral
