import Integration.Flags

/-! Pad the mandatory row by its reflection and two coordinate rows.
This diagonalizes the Gram matrix at every complex embedding. -/

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open NumberField Real
open scoped Matrix Classical ComplexConjugate
noncomputable section
namespace Erdos945.Spectral

variable {K : Type} [Field K] [NumberField K]

def frame (K : Type) [Field K] [NumberField K] (n H : ℕ) :
    Matrix (Fin 4 ⊕ Fin 2) (Fin 2) (𝓞 K) :=
  Matrix.of (Sum.elim ![point K n, ![1, -(n:𝓞 K)], ![(n:𝓞 K)+H,0],
    ![0,((n:𝓞 K)+H)*H]] (fun _ => 0))

def gram (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a:ℂ),0;0,(b:ℂ)]

def first (n H : ℕ) : ℝ := 3 + ((n:ℝ)+H)^2
def second (n H : ℕ) : ℝ := 1 + 2*(n:ℝ)^2 + (((n:ℝ)+H)*H)^2

def data (n H : ℕ) (I : Band) (f : FinPlace K → Flag)
    (fits : ∀ v, (f v).Fits v (fun i => (point K n i : K)))
    (stable : Stable I f) (finite : {v | ¬ (f v).Null}.Finite) : Input K where
  band := I
  x := point K n
  x_ne_zero := by
    intro he
    simpa [point] using congrFun he 0
  flag := f
  fits := fits
  stable := stable
  finite := finite
  m := 4
  L := frame K n H
  slot _ := .inl 0
  slot_eq τ i := by
    fin_cases i <;> simp [frame,point]
  Ldummy _ _ := rfl

variable (n H : ℕ) (I : Band) (f : FinPlace K → Flag)
  (fits : ∀ v, (f v).Fits v (fun i => (point K n i : K)))
  (stable : Stable I f) (finite : {v | ¬ (f v).Null}.Finite)

set_option maxHeartbeats 600000 in
lemma xi (σ : K →+* ℂ) :
    (data n H I f fits stable finite).Xi σ = gram (first n H) (second n H) := by
  let L : Matrix (Fin 4 ⊕ Fin 2) (Fin 2) ℂ := (frame K n H).map fun x => σ x
  change 1 + Lᴴ * L = _
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;>
    simp [L, frame, point, gram, Fin.sum_univ_succ, first, second] <;> ring

lemma gram_det (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ‖(gram a b).det‖ = a*b := by
  simp [gram,Matrix.det_fin_two, Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb]

lemma gram_inverse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (gram a b)⁻¹ = gram a⁻¹ b⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,Matrix.mul_apply,ha.ne',hb.ne']

lemma fee {T : ℝ} (hT : 2 ≤ T) (j : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (flag hT j).fee (gram a b) =
      log (a*b)/4 + log (a⁻¹ + (j:ℝ)^2*b⁻¹)/2 := by
  have he : let v : Fin 2 → ℂ := fun i => (flag hT j).α i
            (v ᵥ* (gram a b)⁻¹) ⬝ᵥ v = ((a⁻¹ + (j:ℝ)^2*b⁻¹ : ℝ) : ℂ) := by
    rw [gram_inverse ha hb]
    simp [Flag.α, flag, gram, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  unfold Flag.fee
  dsimp only
  rw [gram_det a b ha hb, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < a⁻¹ + (j:ℝ)^2*b⁻¹)]

lemma j_eq :
    (data n H I f fits stable finite).j = log (first n H * second n H) / 2 := by
  have h₁ : 0 < first n H := by unfold first; positivity
  have h₂ : 0 < second n H := by unfold second; positivity
  simp only [Input.j, xi, gram_det _ _ h₁ h₂, Finset.expect_const Finset.univ_nonempty]

lemma cost_eq (v : FinPlace K) :
    (data n H I f fits stable finite).S v = (f v).fee (gram (first n H) (second n H)) := by
  simp only [Input.S, xi, Finset.expect_const Finset.univ_nonempty]
  rfl

end Erdos945.Spectral
