import ErdosLean.Expansion

noncomputable section
namespace Erdos451
open Real Finset

variable {S : Finset ℕ} {R B j L N : ℕ} {U b t C δ : ℝ}

lemma few_mass (hu : 0 ≤ U) (cap : ∀ p ∈ S, log (p : ℝ) ≤ U)
    (hj : ((j:ℝ)-1)*U ≤ b) (A : Finset S) (ha : A.card < j) :
    mass (A.image Subtype.val) ≤ b := by
  have hc : ((A.image Subtype.val).card : ℝ) + 1 ≤ j := by
    exact_mod_cast Nat.succ_le_of_lt (card_image_le.trans_lt ha)
  have he : mass (A.image Subtype.val) ≤ ∑ _i ∈ A.image Subtype.val, U := by
    apply sum_le_sum
    intro i hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    exact cap _ p.property
  rw [sum_const,nsmul_eq_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (by linarith : ((A.image Subtype.val).card:ℝ) ≤ j - 1) hu).trans hj)

lemma few_high (_h : PrimeData S R) (hu : 0 ≤ U) (cap : ∀ p ∈ S, log (p : ℝ) ≤ U)
    (hj : ((j:ℝ)-1)*U ≤ b) (f : Word S) (ha : (highSet B f).card < j) :
    Fits B S (fun p => mult S R p) b (num R f) := by
  refine ⟨(highSet B f).image Subtype.val, few_mass hu cap hj _ ha, ?_⟩
  intro p hp hnp
  let i : S := ⟨p,hp⟩
  refine ⟨ctr p (f i).val,?_,?_⟩
  · by_contra! hbig
    exact hnp (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hbig⟩,rfl⟩)
  · have hl := num_row R f i
    rw [Nat.cast_mul] at hl
    exact hl.trans ((ctr_mod _ _).symm.mul_left _)

lemma support_large (h : PrimeData S R) (hu : 0 ≤ U) (cap : ∀ p ∈ S, log (p : ℝ) ≤ U)
    (hj : ((j:ℝ)-1)*U ≤ b) (hb : b < t) (f : Word S) (hf : f ≠ origin h)
    (small : |(num R f : ℝ)| ≤ exp (mass S - t)) : j ≤ (supportSet f).card := by
  by_contra! ha
  have low := few_mass hu cap hj _ ha
  let A := (supportSet f).image Subtype.val
  let G := S \ A
  have hG : ∀ p ∈ G, Nat.Prime p := fun p hp => h.prime p (mem_sdiff.mp hp).1
  have hm : exp (mass G) ≤ exp (mass S - t) := by
    rw [modulus_eq hG]
    refine le_trans ?_ small
    have hm : modulus G ≤ (num R f).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (num_off h hf)) (support_div R f h)
    simpa using (Nat.cast_le (α := ℝ)).mpr hm
  have hsub : S ⊆ G ∪ A := by
    intro p hp
    by_cases hpa : p ∈ A
    · exact mem_union_right _ hpa
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hpa⟩)
  change mass A ≤ b at low
  linarith [Real.exp_le_exp.mp hm,mass_mono hsub,mass_union G A]

lemma product_gap {ι : Type} [Fintype ι] (g : ι → ℝ) (g0 : ∀ i, 0 ≤ g i)
    (g1 : ∀ i, g i ≤ 1) {A : Finset ι} (ha : j ≤ A.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (bound : ∀ i ∈ A, g i ≤ δ) :
    ∏ i, g i ≤ δ^j := by
  have main := prod_le_prod_of_subset_of_le_one₀ (subset_univ A)
    (fun i _ => g0 i) (fun i _ _ => g1 i)
  apply main.trans
  have h := prod_le_prod₀ (fun i _ => g0 i) bound
  rw [prod_const] at h
  exact h.trans (pow_le_pow_of_le_one hd hd' ha)

lemma gap_weight (h : PrimeData S R) (hC : 2 ≤ C) (ratio : ∀ p ∈ S, (p:ℝ) ≤ C * L)
    (f : Word S) (ha : j ≤ (supportSet f).card) : ‖weight L f‖ ≤ (1 - 1/C^2)^j := by
  rw [weight,norm_prod]
  have hc : 0 < C := by linarith
  apply product_gap _ (fun _ => norm_nonneg _) (fun _ => coeff_one ..) ha
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  · exact sub_le_self _ (by positivity)
  · intro i hi
    exact coeff_gap (h.prime _ i.property).pos hC (ratio _ i.property)
      (ctr_large (f i).isLt (mem_filter.mp hi).2) (ctr_small (f i).isLt)

lemma large_weight (h : PrimeData S R) (hL : 0 < L)
    (ratio : ∀ p ∈ S, (p:ℝ) ≤ C * L)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hB : C ≤ δ * B)
    (f : Word S) (ha : j ≤ (highSet B f).card) :
    ‖weight L f‖ ≤ envelope L f * δ^j := by
  apply (weight_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (envelope_nonneg _ _)
  apply product_gap _ (fun _ => norm_nonneg _) (fun _ => dir_le ..) ha hd.le hd'
  intro i hi
  let a := ctr i.val (f i).val
  have hbig : (B : ℝ) < |(a : ℝ)| := by
    simpa using (Nat.cast_lt (α := ℝ)).mpr (show B < a.natAbs from (mem_filter.mp hi).2)
  have hz : 0 < |(a:ℝ)| := lt_of_le_of_lt (by positivity) hbig
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 * ((2*L : ℕ):ℝ) * |(a:ℝ)| by positivity)
  apply (dir_decay (h.prime _ i.property).pos (ctr_small (f i).isLt)).trans
  apply (ratio i i.property).trans
  push_cast
  have hb' := hB.trans (mul_le_mul_of_nonneg_left hbig.le hd.le)
  nlinarith [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) L),
    show (0:ℝ) ≤ δ * |(a:ℝ)| * L by positivity]

lemma far_kernel (h : PrimeData S R) (hN : 0 < N)
    (f : Word S) (far : exp (mass S - t) < |(num R f : ℝ)|) :
    ‖dir (modulus S) N (num R f)‖ ≤ exp t / N := by
  rw [le_div_iff₀ (by positivity : 0 < (N:ℝ))]
  have hh := dir_decay (L := N) (modulus_pos h.prime) (num_small h f)
  have he : exp t * exp (mass S - t) = modulus S := by
    rw [←exp_add,show t + (mass S - t) = mass S by ring,modulus_eq h.prime]
  apply le_of_mul_le_mul_right _ (exp_pos (mass S - t))
  have hd : 0 ≤ ‖dir (modulus S) N (num R f)‖ * N := by positivity
  linarith [mul_le_mul_of_nonneg_left far.le hd, Nat.cast_nonneg (α := ℝ) (modulus S)]

end Erdos451
