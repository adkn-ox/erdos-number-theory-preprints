import ErdosLean.Asymptotic

/-! Erdős 451, with the arithmetic inequality isolated. -/
noncomputable section
namespace Erdos451
open Real Finset Filter

lemma row_parameters (η : ℝ) (hη : 0 < η) :
    ∃ (m : ℕ) (β : ℝ), 3 ≤ m ∧ 0 < β ∧ β < η ∧
      13 + ((m:ℝ)-2)*m*β < (m+1:ℝ)*η := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 3 (14 / η))
  obtain ⟨hm,hbig⟩ := max_lt_iff.mp hm
  rw [div_lt_iff₀ hη] at hbig
  have he : 1 < (m:ℝ)^2 := by nlinarith
  refine ⟨m,η/(m:ℝ)^2,by exact_mod_cast hm.le,by positivity,div_lt_self hη he,?_⟩
  have h : ((m:ℝ)-2)*m*(η/(m:ℝ)^2) ≤ η := by
    rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < (m:ℝ)^2)]
    nlinarith
  linarith

lemma sparse_budget {C : ℝ} (hC : 2 ≤ C) (M : ℕ) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, M * (1-1/C^2)^j ≤ (1/4:ℝ) := by
  have hp : (0:ℝ) < C := by linarith
  have h0 : 0 ≤ 1 - 1/C^2 := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  have h1 : 1 - 1/C^2 < 1 := sub_lt_self _ (by positivity)
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (M:ℝ)
  rw [mul_zero] at he
  exact eventually_atTop.1 (he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)))

/-- The arithmetic implication uses only the projective gcd inequality.
In particular it needs neither an input on short prime intervals nor any
assumption about the error or positivity of a Fourier average. -/
theorem gaps_of_gcd (hg : GcdBound) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ D : ℕ, 0 < D ∧ (D:ℝ) < exp (ε * (k:ℝ)) ∧
        ∀ x : ℕ, ∃ n : ℕ, x < n ∧ n ≤ x + D ∧ Admissible k n := by
  intro ε hε
  let η := ε/5
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hscale⟩ := split_scale hη
  obtain ⟨m,β,hm,hβ,hβη,price⟩ := row_parameters η hη
  obtain ⟨J,hJ⟩ := exists_nat_gt (8 / β)
  rw [div_lt_iff₀ hβ] at hJ
  let δ := 1/(4*C^J)
  have hc : 0 < C := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := by
    unfold δ
    apply div_le_self (by norm_num)
    linarith [one_le_pow₀ (by linarith : 1 ≤ C) (n:=J)]
  obtain ⟨B,hB⟩ := exists_nat_gt (C/δ)
  rw [div_lt_iff₀ hd,mul_comm (B:ℝ)] at hB
  obtain ⟨M,D,lists⟩ := short_lists hg m B hm
  obtain ⟨j₀,hj₀⟩ := sparse_budget hC M
  have large := tendsto_natCast_atTop_atTop.const_mul_atTop hη
  apply eventually_atTop.mp
  filter_upwards [hscale, choose_cutoff β hβ J hJ.le j₀, envelope_small η C hη hC,
    log_small η hη, large.eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually_ge_atTop D,
    eventually_ge_atTop (2:ℕ)] with k hwin cut env lsmall h4 hD hk
  obtain ⟨L,hL,hR,ratio⟩ := hwin
  obtain ⟨j,hj,hj1,hcut,hsize⟩ := cut
  let t := η*k
  let N := ⌈exp (3*t)⌉₊
  have hN : exp (3*t) ≤ (N:ℝ) := Nat.le_ceil _
  have hn : 0 < N := by exact_mod_cast (exp_pos _).trans_le hN
  have hkp : (0:ℝ) < k := by positivity
  have wide (p : ℕ) (hp : p ∈ top k L) := (mem_filter.mp hp).2
  have h : Sieve (top k L) (modulus (bot k L)) L N B M j C (log (2*k)) t (β*k) δ := by
    refine ⟨split_data _ _,hn,hL,?_,ratio,hC,?_,?_,hcut,
      mul_lt_mul_of_pos_right hβη hkp,hd,hd',hB.le,
      time_budget h4 hN (env L),tail_budget hC hj1 (hsize L),hj₀ _ hj,?_⟩
    · intro p hp
      have := wide p hp
      omega
    · intro p hp
      apply log_le_log (by exact_mod_cast ((split_data k L).prime p hp).pos)
      exact_mod_cast (mem_primeWindow.mp (mem_filter.mp hp).1).2.1.le
    · apply log_nonneg
      have : (2:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    · intro T box rows
      refine lists _ (split_data k L).prime _ T t (β*k) box rows ?_
      unfold t
      linarith [top_mass k L, mul_lt_mul_of_pos_right price hkp]
  have hit := h.translated_hit (bottom_pos k L) wide (fun p hp he =>
    dvd_prod_of_mem id (show p ∈ bot k L from mem_sdiff.mpr ⟨hp,he⟩))
  refine ⟨_,Nat.mul_pos (bottom_pos k L) (by omega),?_,hit⟩
  rw [show ε*(k:ℝ) = 5*t by unfold t η; ring]
  exact endpoint h4 lsmall (Nat.ceil_lt_add_one (exp_pos _).le) hR

theorem upper_of_gcd (hg : GcdBound) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (least k : ℝ) < exp (ε * (k:ℝ)) := by
  intro ε hε
  obtain ⟨K,hK⟩ := gaps_of_gcd hg ε hε
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨D,_,hD,hit⟩ := hK k hk
  obtain ⟨n,_,hn,ha⟩ := hit 0
  rw [zero_add] at hn
  exact lt_of_le_of_lt (Nat.cast_le.mpr ((least_le ha).trans hn)) hD

end Erdos451
