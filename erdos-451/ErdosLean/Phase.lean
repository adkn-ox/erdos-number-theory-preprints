import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary bounds for the discrete circle, using signed integer lifts. -/
noncomputable section
namespace Erdos451
open Real Finset
open scoped ComplexConjugate

def ph (q : ℕ) (z : ℤ) : ℂ :=
  Complex.exp ((↑((z : ℝ) / q) : ℂ) * (2 * Real.pi * Complex.I))

lemma ph_def (q : ℕ) (z : ℤ) : ph q z =
    Complex.exp (Complex.I * (↑(2 * Real.pi * ((z : ℝ)/q)) : ℂ)) := by
  unfold ph
  congr 1
  push_cast
  ring

@[simp] lemma ph_zero (q : ℕ) : ph q 0 = 1 := by simp [ph]
@[simp] lemma ph_norm (q : ℕ) (z : ℤ) : ‖ph q z‖ = 1 := by
  rw [ph_def, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma ph_add (q : ℕ) (x y : ℤ) : ph q (x+y) = ph q x * ph q y := by
  simp [ph, add_div, add_mul, Complex.exp_add]

lemma ph_neg (q : ℕ) (x : ℤ) : ph q (-x) = conj (ph q x) := by
  have a : ph q (-x) * ph q x = 1 := by rw [←ph_add]; simp
  have b : conj (ph q x) * ph q x = 1 := by rw [Complex.conj_mul', ph_norm]; norm_num
  apply mul_right_cancel₀ (show ph q x ≠ 0 from Complex.exp_ne_zero _)
  exact a.trans b.symm

lemma ph_mul (q : ℕ) (x : ℤ) (s : ℕ) : ph q (x * s) = (ph q x)^s := by
  unfold ph
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma ph_mod {q : ℕ} (hq : 0 < q) {x y : ℤ} (h : x ≡ y [ZMOD (q : ℤ)]) :
    ph q x = ph q y := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp h
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show y = x + q*a by omega, ph_add]
  have e : ph q (q*a) = 1 := by
    unfold ph
    push_cast
    rw [mul_comm (q : ℂ), mul_div_cancel_right₀ _ hq', Complex.exp_int_mul_two_pi_mul_I]
  rw [e,mul_one]

lemma chord {q : ℕ} {x : ℤ} (hq : 0 < q)
    (hx : 2 * |(x : ℝ)| ≤ q) :
    4 * |(x : ℝ)| / q ≤ ‖ph q x - 1‖ := by
  have h0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [ph_def, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    show |(2:ℝ)| = 2 by norm_num]
  have aux : |2 * π * ((x : ℝ) / q) / 2| = π * |(x : ℝ)| / q := by
    rw [abs_div, abs_mul, abs_mul, abs_div, abs_of_pos pi_pos,
      abs_of_pos h0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have h : |2 * π * ((x : ℝ) / q) / 2| ≤ π / 2 := by
    rw [aux, div_le_div_iff₀ h0 (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left hx pi_pos.le]
  have he := Real.mul_abs_le_abs_sin h
  rw [aux] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  have := Real.pi_pos
  field_simp
  ring_nf
  exact le_rfl

def ctr (q a : ℕ) : ℤ := if 2*a ≤ q then (a:ℤ) else (a:ℤ)-q

lemma ctr_mod (q a : ℕ) : ctr q a ≡ (a:ℤ) [ZMOD (q:ℤ)] := by
  unfold ctr
  split_ifs
  · exact Int.ModEq.refl _
  · rw [Int.modEq_iff_dvd]; convert! dvd_refl (q:ℤ) using 1; omega

lemma ctr_small {q a : ℕ} (h : a < q) : 2 * |(ctr q a : ℝ)| ≤ q := by
  have : 2 * |ctr q a| ≤ (q:ℤ) := by
    unfold ctr
    split_ifs
    · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ a)]; omega
    · rw [abs_of_nonpos (by omega : (a:ℤ) - q ≤ 0)]; omega
  exact_mod_cast this

lemma ctr_large {q a : ℕ} (h : a < q) (ha : a ≠ 0) : 1 ≤ |(ctr q a : ℝ)| := by
  have : (1:ℤ) ≤ |ctr q a| := by
    unfold ctr
    split_ifs
    · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ a)]; omega
    · rw [abs_of_nonpos (by omega : (a:ℤ) - q ≤ 0)]; omega
  exact_mod_cast this

/-- Normalized geometric progression. -/
def dir (q L : ℕ) (x : ℤ) : ℂ := (∑ s ∈ range L, (ph q x)^s) / L

lemma dir_zero (q : ℕ) {L : ℕ} (h : 0 < L) : dir q L 0 = 1 := by
  have h' : (L:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp [dir, h']

lemma dir_le (q L : ℕ) (x : ℤ) : ‖dir q L x‖ ≤ 1 := by
  by_cases h : L = 0
  · simp [dir,h]
  rw [dir,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : 0 < (L : ℝ))]
  simpa using norm_sum_le (range L) (fun s => ph q x ^ s)

lemma dir_decay {q L : ℕ} {x : ℤ} (hq : 0 < q) (hx : 2 * |(x : ℝ)| ≤ q) :
    ‖dir q L x‖ * (2 * L * |(x : ℝ)|) ≤ q := by
  by_cases h : L = 0
  · simp [h]
  let d := ∑ s ∈ range L, ph q x ^ s
  have hh : ‖d‖ * ‖ph q x - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    simpa [one_add_one_eq_two] using norm_sub_le (ph q x ^ L) (1:ℂ)
  have he := (mul_le_mul_of_nonneg_left (chord hq hx) (norm_nonneg d)).trans hh
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (q:ℝ))] at he
  change ‖d / L‖ * _ ≤ _
  rw [norm_div, Complex.norm_natCast,div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (L:ℝ))]
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) L)]

lemma ph_orthogonal {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : ¬ (q:ℤ) ∣ a) :
    ∑ i : Fin q, ph q (i.val * a) = 0 := by
  let j := (a % q).toNat
  have h0 : 0 ≤ a % (q:ℤ) := Int.emod_nonneg _ (by positivity)
  have h1 := Int.emod_lt_of_pos a (show 0 < (q:ℤ) by exact_mod_cast hq)
  have hj : j < q := by dsimp [j]; omega
  have hj' : j ≠ 0 := by
    intro he
    apply ha
    rw [Int.dvd_iff_emod_eq_zero]
    dsimp [j] at he
    omega
  have he : ph q (ctr q j) = ph q a :=
    ph_mod hq ((ctr_mod q j).trans (by simpa [j, Int.toNat_of_nonneg h0] using Int.mod_modEq a (q:ℤ)))
  have hn : ph q a - 1 ≠ 0 := by
    rw [← he]
    apply norm_pos_iff.mp
    have := ctr_large hj hj'
    exact lt_of_lt_of_le (by positivity) (chord hq (ctr_small hj))
  have e : ph q a ^ q = 1 := by
    rw [←ph_mul, ←ph_zero q]
    exact ph_mod hq (by rw [Int.modEq_iff_dvd,zero_sub]; exact dvd_neg.mpr (dvd_mul_left _ _))
  simp_rw [mul_comm _ a, ph_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ph q a)^i)]
  exact mul_right_cancel₀ hn (by rw [geom_sum_mul,e,sub_self,zero_mul])

end Erdos451
