import OAI.NumberTheory.Vojta.Geometry.Boundary.LogarithmicJacobian
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import ErdosLean.ShortLists

/-! A finite collection of rational shears. Their ordinary Jacobian is one.
In the logarithmic Jacobian, only the product of the output coordinates remains. -/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Boundary
open scoped Classical
noncomputable section
namespace Erdos451.Shear

variable {m : ℕ}

structure Chart (m : ℕ) where
  j : Fin m
  q : Fin m → ℚ
  fixed : q j = 0

def out {E : Type} [Field E] [Algebra ℚ E] (a : Chart m) (x : Fin m → E) (i : Fin m) :=
  x i + algebraMap ℚ E (a.q i) * x a.j

def jac {E : Type} [Field E] (y : Fin m → E) := (∏ i, y i)⁻¹

def gain (v : Place ℚ) (y : Fin m → ℚ) : ℝ :=
  Real.log (v.abv (jac y)) - charge v y

variable {E : Type} [Field E] [Algebra ℚ E] [CharZero E]
  {x : Fin m → E} (h : IsTranscendenceBasis ℚ x) (a : Chart m)
include h
open KaehlerDifferential

lemma deriv (i : Fin m) :
    D ℚ E (out a x i) = kaehlerBasis h i +
      algebraMap ℚ E (a.q i) • kaehlerBasis h a.j := by
  rw [out, map_add, Derivation.leibniz, Derivation.map_algebraMap, smul_zero,
    add_zero, kaehlerBasis_apply, kaehlerBasis_apply]

lemma out_ne (i : Fin m) : out a x i ≠ 0 := by
  intro hi
  have he := deriv h a i
  rw [hi, map_zero] at he
  have he' := congrArg (fun z => (kaehlerBasis h).repr z i) he
  by_cases hj : a.j = i
  · subst i
    simp [a.fixed, -kaehlerBasis_apply] at he'
  · simp [hj, -kaehlerBasis_apply] at he'

lemma log_jac :
    jac (out a x) = (kaehlerBasis h).det (fun i => dlog ℚ (out a x i)) := by
  have mat : (kaehlerBasis h).toMatrix (fun i => D ℚ E (out a x i)) =
      1 + Matrix.replicateCol Unit (Pi.single a.j (1 : E)) *
        Matrix.replicateRow Unit (fun i => algebraMap ℚ E (a.q i)) := by
    ext i j
    simp [Module.Basis.toMatrix_apply, deriv h, -kaehlerBasis_apply, Matrix.mul_apply, Matrix.one_apply,
      Finsupp.single_apply, Pi.single_apply, mul_comm, eq_comm]
  unfold dlog
  rw [AlternatingMap.map_smul_univ, Module.Basis.det_apply, mat,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_single, a.fixed]
  simp [jac]

end Erdos451.Shear
