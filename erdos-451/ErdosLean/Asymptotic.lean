import ErdosLean.PrimeSplit

noncomputable section
namespace Erdos451
open Real Finset Filter

lemma log_twice : Tendsto (fun k : ℕ => log (2 * (k:ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))

lemma log_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, log (2 * (k:ℝ)) ≤ c * k := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < c/2 by positivity))]
    with k hk
  change ‖log (2 * (k : ℝ))‖ ≤ c/2 * ‖2 * (k:ℝ)‖ at hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ))] at hk
  linarith [le_abs_self (log (2*(k:ℝ)))]

lemma choose_cutoff (β : ℝ) (hβ : 0 < β) (J : ℕ) (hJ : 8 ≤ (J:ℝ) * β) (j₀ : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ j : ℕ, j₀ ≤ j ∧ 1 ≤ j ∧
        ((j:ℝ) - 1) * log (2*k) ≤ β*k ∧ ∀ L, (top k L).card ≤ J*j := by
  have hpos : 0 < β / (j₀ + (1:ℝ)) := by positivity
  filter_upwards [eventually_ge_atTop (2:ℕ), log_twice.eventually (eventually_gt_atTop 0),
    log_small _ hpos] with k hk hu he
  let U := log (2*(k:ℝ))
  change 0 < U at hu
  let j := ⌊β*k/U⌋₊+1
  have hj : β*k < j*U := (div_lt_iff₀ hu).mp (by simpa [j] using Nat.lt_floor_add_one (β*k/U))
  refine ⟨j,?_,Nat.succ_pos _,?_,?_⟩
  · have hh : U * (j₀+1 : ℝ) ≤ β*k := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < j₀ + 1)).mp
      change U ≤ _ at he
      rwa [div_mul_eq_mul_div] at he
    have : (j₀ : ℝ) ≤ j := le_of_mul_le_mul_left (by nlinarith) hu
    exact_mod_cast this
  · change ((j : ℝ) - 1)*U ≤ _
    dsimp [j]
    push_cast
    rw [add_sub_cancel_right]
    exact (le_div_iff₀ hu).mp (Nat.floor_le (by positivity))
  · intro L
    have h : ((top k L).card : ℝ) ≤ J * (j:ℝ) := by
      apply le_of_mul_le_mul_right _ hu
      refine (top_size hk L).trans ?_
      change _ ≤ _ * U
      linarith [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg (α := ℝ) k),
        mul_le_mul_of_nonneg_left hj.le (Nat.cast_nonneg (α := ℝ) J)]
    exact_mod_cast h

lemma envelope_small (η C : ℝ) (hη : 0 < η) (hC : 2 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ L, C^(top k L).card ≤ exp (η*k) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),log_twice.eventually (eventually_gt_atTop 0),
    log_twice.eventually_ge_atTop (8 * log C / η)] with k hk hu h L
  have hc : 0 < C := by linarith
  apply Real.le_exp_of_log_le
  rw [log_pow]
  apply le_of_mul_le_mul_right _ hu
  rw [div_le_iff₀ hη] at h
  linarith [mul_le_mul_of_nonneg_left (top_size hk L) (log_nonneg (show 1 ≤ C by linarith)),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]

lemma tail_budget {C : ℝ} {d J j : ℕ} (hC : 2 ≤ C) (hj : 1 ≤ j) (hd : d ≤ J*j) :
    C^d * (1/(4*C^J))^j ≤ 1/4 := by
  have hc : 0 < C := by linarith
  calc
    _ ≤ C^(J*j) * (1/(4*C^J))^j := by gcongr; linarith
    _ = (1/4:ℝ)^j := by
      rw [pow_mul,←mul_pow]
      congr 1
      field_simp
    _ ≤ _ := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1:ℝ)/4 ≤ 1) hj

lemma time_budget {t y : ℝ} {N : ℕ} (ht : 4 ≤ t) (hN : exp (3*t) ≤ N)
    (hy : y ≤ exp t) : y * (exp t / N) ≤ 1/4 := by
  have hn := (Real.exp_pos _).trans_le hN
  have ht' : 4 ≤ exp t := by linarith [Real.add_one_le_exp t]
  have h3 : exp (3*t) = exp t * exp t * exp t := by
    rw [←exp_add,←exp_add]; congr 1; ring
  rw [←mul_div_assoc,div_le_div_iff₀ hn (by norm_num : (0:ℝ)<4)]
  linarith [mul_le_mul_of_nonneg_right hy (exp_pos t).le,
    mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ exp t * exp t)]

lemma endpoint {k N R : ℕ} {t : ℝ} (ht : 4 ≤ t) (hk : log (2*k) ≤ t)
    (hN : (N : ℝ) < exp (3*t) + 1) (hr : (R:ℝ) ≤ exp t) :
    ((R * (2*k+N) : ℕ) : ℝ) < exp (5*t) := by
  have h3 := exp_le_exp.mpr (by linarith : t ≤ 3*t)
  have he : 4 ≤ exp t := by linarith [Real.add_one_le_exp t]
  have hh : 2*(k:ℝ) ≤ exp t := Real.le_exp_of_log_le hk
  have bound : 2*(k:ℝ)+N < exp t * exp (3*t) := by
    nlinarith [exp_pos (3*t)]
  push_cast
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr (by positivity))
  have hs := mul_lt_mul_of_pos_left bound (exp_pos t)
  rw [←exp_add,←exp_add,show t+(t+3*t) = 5*t by ring] at hs
  exact hs

end Erdos451
