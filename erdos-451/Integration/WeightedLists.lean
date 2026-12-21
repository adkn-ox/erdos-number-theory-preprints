import Integration.Preprint451

/-! A logarithmic bound on the sizes of the residues may replace a fixed
pointwise bound. The exceptional set is chosen independently for each z. -/
namespace Erdos451
open Real Finset

/-- Lists with bounded logarithmic height averaged with prime weights. -/
theorem weighted_lists (A η : ℝ) (hη : 0 < η) :
    ∃ M : ℕ, ∃ s₀ : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → s₀ ≤ mass S →
      ∀ (c : ℕ → ℤ) (T : Finset ℤ),
      (∀ z ∈ T, |(z : ℝ)| ≤ exp ((1-η) * mass S)) →
      (∀ z ∈ T, ∃ a : ℕ → ℤ, (∀ p ∈ S, z ≡ c p * a p [ZMOD (p:ℤ)]) ∧
        ∑ p ∈ S, log (p:ℝ) * log (1 + |(a p:ℝ)|) ≤ A * mass S) → T.card ≤ M := by
  obtain ⟨m,β,hm,hβ,_,price⟩ := row_parameters η hη
  let L := max 1 (A / β)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA : A ≤ L * β := (div_le_iff₀ hβ).mp (le_max_right _ _)
  obtain ⟨B,hB⟩ := exists_nat_gt (exp L)
  obtain ⟨M,C,lists⟩ := finite_lists m B hm
  refine ⟨M,max 1 C,?_⟩
  intro S hs hs' c T small lifts
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs'
  have hpos : 0 < mass S := by linarith
  refine lists S hs c T (η * mass S) (β * mass S) ?_ ?_ ?_
  · simpa only [sub_mul,one_mul] using small
  · intro z hz
    obtain ⟨a,congr,wt⟩ := lifts z hz
    let D := S.filter fun p => B < (a p).natAbs
    refine ⟨D,?_,?_⟩
    · have hp (p : ℕ) (h : p ∈ S) : 0 ≤ log (p:ℝ) :=
        log_nonneg (by exact_mod_cast (hs p h).one_le)
      apply le_of_mul_le_mul_left _ hL
      calc
        L * mass D = ∑ p ∈ D, log (p:ℝ) * L := by rw [mass,← sum_mul,mul_comm]
        _ ≤ ∑ p ∈ D, log (p:ℝ) * log (1 + |(a p:ℝ)|) := by
          apply sum_le_sum
          intro p ph
          obtain ⟨h,hh⟩ := mem_filter.mp ph
          have hr' : (B:ℤ) < ((a p).natAbs:ℤ) := by exact_mod_cast hh
          rw [Int.natCast_natAbs] at hr'
          have hr : (B:ℝ) < |(a p:ℝ)| := by exact_mod_cast hr'
          apply mul_le_mul_of_nonneg_left _ (hp p h)
          rw [← exp_le_exp, exp_log (by positivity)]
          linarith
        _ ≤ ∑ p ∈ S, log (p:ℝ) * log (1 + |(a p:ℝ)|) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p h _ =>
            mul_nonneg (hp p h) (log_nonneg (by linarith [abs_nonneg (a p:ℝ)])))
        _ ≤ A * mass S := wt
        _ ≤ L * (β * mass S) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hA hpos.le
    · intro p h he
      exact ⟨a p, le_of_not_gt (fun h' => he (mem_filter.mpr ⟨h,h'⟩)), congr p h⟩
  · linarith [mul_lt_mul_of_pos_right price hpos]

end Erdos451
