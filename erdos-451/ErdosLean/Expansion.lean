import ErdosLean.Frequencies
import ErdosLean.Window

noncomputable section
namespace Erdos451
open Real Finset

variable {S : Finset ℕ} {R L N k : ℕ}

def weight (L : ℕ) (f : Word S) : ℂ := ∏ i : S, coeff i.val L (ctr i.val (f i).val)
def envelope (L : ℕ) (f : Word S) : ℝ := ∏ i : S, ‖dir i.val (2*L) (ctr i.val (f i).val)‖^2

def term (L R a N : ℕ) (f : Word S) : ℂ :=
  weight L f * ph (modulus S) (num R f * a) * dir (modulus S) N (num R f)

lemma norm_term (L R a N : ℕ) (f : Word S) :
    ‖term L R a N f‖ = ‖weight L f‖ * ‖dir (modulus S) N (num R f)‖ := by
  simp [term]

lemma main_term (h : PrimeData S R) (a : ℕ) (hl : 0 < L) (hn : 0 < N) :
    term L R a N (origin h) = 1 := by
  have hw : weight L (origin h) = 1 := by
    apply prod_eq_one
    intro i _
    simp [origin,ctr,coeff_zero _ hl]
  rw [term,hw,num_origin,dir_zero _ hn]
  simp

lemma expansion (h : PrimeData S R) (L a N : ℕ) :
    ∑ f : Word S, term L R a N f =
      (∑ j ∈ range N, ∏ i : S, ∑ b : Fin i.val,
        coeff i.val L (ctr i.val b.val) *
          ph i.val (ctr i.val b.val * ((R*(a+j):ℕ):ℤ))) / N := by
  have step (f : Word S) : term L R a N f =
      (∑ j ∈ range N, ∏ i : S,
        coeff i.val L (ctr i.val (f i).val) *
          ph i.val (ctr i.val (f i).val * ((R*(a+j):ℕ):ℤ))) / N := by
    rw [term,dir,←mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [prod_mul_distrib, ←phase_factor h f, Nat.cast_add, mul_add, ph_add, ph_mul _ _ j]
    exact mul_assoc _ _ _
  simp_rw [step]
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  exact (Fintype.prod_sum (fun (i : S) (b : Fin i.val) =>
    coeff i.val L (ctr i.val b.val) * ph i.val (ctr i.val b.val * ((R*(a+j):ℕ):ℤ)))).symm

/-- The arithmetic progression starts just beyond an arbitrary translate.
Its initial offset also keeps the product away from zero. -/
lemma window_hit (h : PrimeData S R) (hr : 0 < R)
    (wide : ∀ p ∈ S, k + 7*L < p)
    (other : ∀ p ∈ primeWindow k, p ∉ S → p ∣ R)
    (x : ℕ) (hnz : ∑ f : Word S, term L R (x/R+2*k+1) N f ≠ 0) :
    ∃ n : ℕ, x < n ∧ n ≤ x + R * (2*k+N) ∧ Admissible k n := by
  by_contra! hno
  apply hnz
  rw [expansion h]
  suffices (∑ j ∈ range N, ∏ i : S, ∑ b : Fin i.val,
        coeff i.val L (ctr i.val b.val) *
          ph i.val (ctr i.val b.val * ((R*(x/R+2*k+1+j):ℕ):ℤ))) = 0 by rw [this,zero_div]
  apply sum_eq_zero
  intro j hj
  let n := R*(x/R+2*k+1+j)
  have he : n = R*(x/R) + R*(2*k+1+j) := by unfold n; ring
  have hn : n ≤ x + R * (2*k+N) := by
    rw [he]
    exact Nat.add_le_add (Nat.mul_div_le x R)
      (Nat.mul_le_mul_left _ (by have := mem_range.mp hj; omega))
  have hg : R ≤ R*(2*k+1+j) := Nat.le_mul_of_pos_right _ (by omega)
  have hx : x < n := by
    have := Nat.mod_add_div x R
    have := Nat.mod_lt x hr
    omega
  have hbig : 2*k < n := by
    have := Nat.le_mul_of_pos_left (2*k+1+j) hr
    omega
  have hn' : ¬ Admissible k n := hno n hx hn
  rw [admissible_iff_residues] at hn'
  replace hn' : ¬ (∀ p ∈ primeWindow k, n % p = 0 ∨ k < n % p) := fun t => hn' ⟨hbig,t⟩
  push Not at hn'
  obtain ⟨p,hp,h0,hk⟩ := hn'
  have hpS : p ∈ S := by
    by_contra e
    exact h0 (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (other p hp e) _))
  apply prod_eq_zero (mem_univ (⟨p,hpS⟩ : S))
  apply support (h.prime p hpS).pos
  change ∀ t : ℕ, t ≤ 7 * L → ¬p ∣ n + t
  intro t ht hd
  have hlt : n % p + t < p := by linarith [wide p hpS]
  have e := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : t < p), Nat.mod_eq_of_lt hlt] at e
  omega

lemma envelope_nonneg (L : ℕ) (f : Word S) : 0 ≤ envelope L f :=
  prod_nonneg (fun _ _ => sq_nonneg _)

lemma sum_envelope {C : ℝ} (hl : 0 < L) (wide : ∀ p ∈ S, 2 * L ≤ p)
    (ratio : ∀ p ∈ S, (p:ℝ) ≤ C * L) :
    (∑ f : Word S, envelope L f) ≤ C^S.card := by
  have fac : (∑ f : Word S, envelope L f) =
     ∏ i : S, ∑ b : Fin i.val, ‖dir i.val (2*L) (ctr i.val b.val)‖^2 :=
    (Fintype.prod_sum (fun (i : S) (b : Fin i.val) =>
      ‖dir i.val (2*L) (ctr i.val b.val)‖^2)).symm
  rw [fac]
  have bound (i : S) (_ : i ∈ (univ : Finset S)) :
      (∑ b : Fin i.val, ‖dir i.val (2*L) (ctr i.val b.val)‖^2) ≤ C := by
    rw [parseval_dir (by omega) (wide i i.property), div_le_iff₀ (by positivity)]
    push_cast
    linarith [ratio i i.property,Nat.cast_nonneg (α := ℝ) i.val]
  simpa using prod_le_prod₀ (fun i _ => by positivity) bound

lemma weight_le (L : ℕ) (f : Word S) : ‖weight L f‖ ≤ envelope L f *
    ∏ i : S, ‖dir i.val (2*L) (ctr i.val (f i).val)‖ := by
  rw [weight,norm_prod,envelope,←prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => coeff_le ..)

lemma weight_le_env (L : ℕ) (f : Word S) : ‖weight L f‖ ≤ envelope L f :=
  (weight_le _ _).trans (mul_le_of_le_one_right (envelope_nonneg _ _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => dir_le ..)))

end Erdos451
