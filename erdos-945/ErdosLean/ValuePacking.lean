import ErdosLean.SquareDivisors

/-! A finite packing bound for all blocks with a free parameter B. -/
noncomputable section
namespace Erdos945
open Finset Real

def excluded (n H : ℕ) (S : Finset ℕ) :=
  S.biUnion fun d => (Ioc n (n+H)).filter (fun m => d^2 ∣ m)

lemma excluded_le (n H : ℕ) (S : Finset ℕ) :
    ((excluded n H S).card:ℝ) ≤ ∑ d ∈ S, (hits n H 2 d:ℝ) := by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

lemma inverse_tail {B M : ℕ} (hB : 1 ≤ B) :
    ∑ d ∈ Ioc B M, 1/(d:ℝ)^2 ≤ 1/(B:ℝ) := by
  by_cases hm : B < M
  · let f (i : ℕ) := -(1:ℝ)/((i:ℝ)-1)
    rw [← Ico_add_one_add_one_eq_Ioc]
    have aux (i : ℕ) (hi : i ∈ Ico (B+1) (M+1)) :
        1/(i:ℝ)^2 ≤ f (i+1) - f i := by
      have := mem_Ico.mp hi
      have ht : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
      have ha : 0 < (i:ℝ)-1 := by linarith
      have hb : (0:ℝ) < i := by linarith
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      linarith
    apply (sum_le_sum aux).trans
    rw [Finset.sum_Ico_sub f (by omega : B+1 ≤ M+1)]
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_div]
    linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) M)]
  · rw [Ioc_eq_empty_of_le (le_of_not_gt hm),sum_empty]
    positivity

lemma medium_count {B : ℕ} {T : ℝ} (n H : ℕ) (hB : 1 ≤ B) (ht : 0 ≤ T) :
    ((excluded n H (Ioc B ⌊(B:ℝ)*T⌋₊)).card:ℝ) ≤ (H:ℝ)/B+B*T := by
  apply (excluded_le _ _ _).trans
  apply le_trans (b := ∑ d ∈ Ioc B ⌊(B:ℝ)*T⌋₊, ((H:ℝ) * (1/(d:ℝ)^2) + 1))
  · apply sum_le_sum
    intro i hi
    have := mem_Ioc.mp hi
    simpa [div_eq_mul_inv] using (hits_bound (r:=2) (n:=n) (H:=H) (by omega : 0 < i))
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  apply add_le_add
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (inverse_tail hB) (by positivity)
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))

theorem value_packing {n H B : ℕ} {X T : ℝ} (hx : 1 < log X)
    (hn : (n:ℝ)+H ≤ X) (hB : 1 ≤ B) (ht : 0 ≤ T) :
    (distinct n H : ℝ) ≤ 10*scale X*(B:ℝ)^2 + (H:ℝ)/B + B*T +
      ∑ p ∈ tailPrimes n H T, (hits n H 2 p:ℝ) := by
  let R := range (⌊4*scale X⌋₊ + 1) ×ˢ range (B^2 + 1)
  let A := excluded n H (Ioc B ⌊(B:ℝ)*T⌋₊)
  let C := excluded n H (tailPrimes n H T)
  let label (q : ℕ × ℕ) := 2^q.1 * q.2
  have sub : (Ioc n (n+H)).image τ ⊆ R.image label ∪ A.image τ ∪ C.image τ := by
    intro y hy
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    have hm₀ : m ≠ 0 := by omega
    by_cases h : rootPart m ≤ B
    · have hmx : (m:ℝ) ≤ X :=
        le_trans (by exact_mod_cast h₂ : (m:ℝ) ≤ (n:ℝ)+H) hn
      have ha : (firstCount m:ℝ) ≤ 4 * scale X :=
        (Nat.cast_le.mpr (card_filter_le _ _)).trans (omega_bound hx (by omega) hmx)
      have hr := (rest_bound m).trans (Nat.pow_le_pow_left h 2)
      exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨(firstCount m,rest m),mem_product.mpr
          ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor ha)),mem_range.mpr (by simpa)⟩,
          (split_tau hm₀).symm⟩))
    rcases root_alternative (T:=T) hm₀ hB (lt_of_not_ge h) with ⟨p,hp,hl,hd⟩|⟨d,hb,hd⟩
    · have hpm := Nat.mem_primeFactors.mpr
        ⟨hp,dvd_trans (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) hd,hm₀⟩
      exact mem_union_right _ (mem_image.mpr ⟨m,mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨prime_in_range hm hpm,hl⟩,mem_filter.mpr ⟨hm,hd⟩⟩,rfl⟩)
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨m,mem_biUnion.mpr
      ⟨d,hb,mem_filter.mpr ⟨hm,hd⟩⟩,rfl⟩))
  have hd : distinct n H ≤ R.card + A.card + C.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le)) card_image_le))
  have hr : (R.card:ℝ) ≤ 10 * scale X * (B:ℝ)^2 := by
    unfold R
    rw [card_product,card_range,card_range]
    push_cast
    have hl := one_le_scale hx
    have h₁ : (⌊4*scale X⌋₊:ℝ)+1 ≤ 5*scale X := by
      linarith [Nat.floor_le (by linarith : 0 ≤ 4 * scale X)]
    have h₂ : (B:ℝ)^2+1 ≤ 2*(B:ℝ)^2 := by
      linarith [one_le_pow₀ (by exact_mod_cast hB : 1 ≤ (B:ℝ)) (n:=2)]
    linarith [mul_le_mul h₁ h₂ (by positivity) (by linarith)]
  have he : (distinct n H:ℝ) ≤ (R.card:ℝ)+A.card+C.card := by exact_mod_cast hd
  apply he.trans
  rw [add_assoc (10*scale X*(B:ℝ)^2) ((H:ℝ)/B)]
  exact add_le_add (add_le_add hr (medium_count n H hB ht)) (excluded_le _ _ _)

end Erdos945
