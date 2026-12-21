import ErdosLean.Separation

noncomputable section
namespace Erdos451
open Real Finset

/-- Finite hypotheses of the Fourier sieve. Only the list estimate involves heights. -/
structure Sieve (S : Finset ℕ) (R L N B M j : ℕ) (C U t b δ : ℝ) : Prop where
  data : PrimeData S R
  hN : 0 < N
  hL : 0 < L
  width : ∀ p ∈ S, 2 * L ≤ p
  ratio : ∀ p ∈ S, (p : ℝ) ≤ C * L
  hC : 2 ≤ C
  cap : ∀ p ∈ S, log (p : ℝ) ≤ U
  hu : 0 ≤ U
  cutoff : ((j:ℝ) - 1) * U ≤ b
  saving : b < t
  hd : 0 < δ
  hd' : δ ≤ 1
  hB : C ≤ δ * B
  far : C^S.card * (exp t / N) ≤ 1/4
  heavy : C^S.card * δ^j ≤ 1/4
  sparse : M * (1 - 1/C^2)^j ≤ 1/4
  lists : ∀ T : Finset ℤ, (∀ z ∈ T, |(z : ℝ)| ≤ exp (mass S - t)) →
    (∀ z ∈ T, Fits B S (fun p => mult S R p) b z) → T.card ≤ M

variable {S : Finset ℕ} {R L N B M j : ℕ} {C U t b δ : ℝ}

theorem Sieve.nonvanishing (s : Sieve S R L N B M j C U t b δ) (a : ℕ) :
    ∑ f : Word S, term L R a N f ≠ 0 := by
  classical
  let I := univ.erase (origin s.data)
  let A := fun f : Word S => |(num R f : ℝ)| ≤ exp (mass S - t) ∧ (highSet B f).card < j
  let G := I.filter A
  have count : G.card ≤ M := by
    rw [←card_image_of_injective G (num_inj s.data)]
    apply s.lists
    · intro z hz
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hf).2.1
    · intro z hz
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
      exact few_high s.data s.hu s.cap s.cutoff f (mem_filter.mp hf).2.2
  let ρ := 1 - 1/C^2
  have hC := s.hC
  have hρ : 0 ≤ ρ := sub_nonneg.mpr ((div_le_iff₀ (by nlinarith : 0 < C^2)).mpr (by nlinarith))
  have hd := s.hd
  let K := exp t / N + δ^j
  have hk : 0 ≤ K := by unfold K; positivity
  have err (f : Word S) (hf : f ∈ I) :
      ‖term L R a N f‖ ≤ envelope L f * K + if A f then ρ^j else 0 := by
    rw [norm_term]
    have nneg := envelope_nonneg L f
    have triv := mul_le_of_le_one_right (norm_nonneg (weight L f))
      (dir_le (modulus S) N (num R f))
    split_ifs with h
    · have big := support_large s.data s.hu s.cap s.cutoff s.saving f (mem_erase.mp hf).1 h.1
      exact (triv.trans (gap_weight s.data s.hC s.ratio f big)).trans
        (le_add_of_nonneg_left (mul_nonneg nneg hk))
    · rw [add_zero]
      by_cases small : |(num R f : ℝ)| ≤ exp (mass S - t)
      · have hb : j ≤ (highSet B f).card := le_of_not_gt (fun e => h ⟨small,e⟩)
        apply (triv.trans (large_weight s.data s.hL s.ratio s.hd s.hd' s.hB f hb)).trans
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) nneg
      · have far := far_kernel s.data s.hN f (lt_of_not_ge small)
        exact mul_le_mul (weight_le_env L f) (far.trans (le_add_of_nonneg_right (by positivity)))
          (norm_nonneg _) nneg
  have errSum : ‖∑ f ∈ I, term L R a N f‖ ≤ (3/4:ℝ) := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum err).trans
    rw [sum_add_distrib,←sum_mul,←sum_filter,sum_const,nsmul_eq_mul]
    have e : ∑ f ∈ I, envelope L f ≤ C^S.card :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun f _ _ => envelope_nonneg L f)).trans
        (sum_envelope s.hL s.width s.ratio)
    have e' : C^S.card * K ≤ 1/2 := by
      unfold K
      rw [mul_add]
      linarith [s.far,s.heavy]
    have e'' : (G.card : ℝ) * ρ^j ≤ 1/4 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (pow_nonneg hρ _)).trans s.sparse
    change _ + (G.card : ℝ) * ρ^j ≤ _
    linarith [mul_le_mul_of_nonneg_right e hk]
  intro hz
  rw [←sum_erase_add _ _ (mem_univ (origin s.data)), main_term s.data a s.hL s.hN] at hz
  have : ∑ f ∈ I, term L R a N f = -1 := eq_neg_of_add_eq_zero_left hz
  rw [this,norm_neg,norm_one] at errSum
  norm_num at errSum

theorem Sieve.translated_hit (s : Sieve S R L N B M j C U t b δ)
    {k : ℕ} (hr : 0 < R) (wide : ∀ p ∈ S, k + 7 * L < p)
    (other : ∀ p ∈ primeWindow k, p ∉ S → p ∣ R) :
    ∀ x : ℕ, ∃ n : ℕ, x < n ∧ n ≤ x + R * (2*k+N) ∧ Admissible k n :=
  fun x => window_hit s.data hr wide other x (s.nonvanishing _)

end Erdos451
