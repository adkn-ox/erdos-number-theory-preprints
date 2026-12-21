import Integration.Local

/-! A bounded direction determines a chart whenever at least one entry is
a unit. If every entry vanishes modulo p, the identity chart suffices. -/

open Finset Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
namespace Erdos451.Shear

abbrev Choice (m B : ℕ) := Fin m × (Fin m → Set.Icc (-(B:ℤ)) (B:ℤ))

variable {m B : ℕ}

def baseChoice (j : Fin m) (B : ℕ) : Choice m B :=
  (j, fun _ => ⟨0, by constructor <;> omega⟩)

def shear (t : Choice m B) : Chart m where
  j := t.1
  q i := if i = t.1 then 0 else - ((t.2 i).val : ℚ) / (t.2 t.1).val
  fixed := by simp

lemma base (j : Fin m) (B : ℕ) (x : Fin m → ℚ) :
    out (shear (baseChoice j B)) x = x := by
  ext i
  simp [out, shear, baseChoice]

lemma cross {p : ℕ} {a v : Fin m → ℤ} {c : ℤ}
    (h : ∀ i, v i ≡ c * a i [ZMOD (p:ℤ)]) (i j : Fin m) :
    (p:ℤ) ∣ a j * v i - a i * v j := by
  have he := ((h j).mul_left (a i)).trans
    ((show a i * (c * a j) = a j * (c * a i) by ring) ▸
      (h i).symm.mul_left (a j))
  exact he.dvd

lemma cancel (w : FinPlace ℚ) {a v : Fin m → ℤ} {c : ℤ}
    (h : ∀ i, v i ≡ c * a i [ZMOD (w.resPrime.val:ℤ)])
    (j : Fin m) (hj : ¬ (w.resPrime.val : ℤ) ∣ a j) (i : Fin m) :
    w.abv ((v i:ℚ) + (-(a i : ℚ) / (a j : ℚ)) * (v j:ℚ)) ≤
      (w.resPrime.val : ℝ)⁻¹ := by
  have hn : (a j : ℚ) ≠ 0 := by
    exact_mod_cast (show a j ≠ 0 by intro he; exact hj (he ▸ dvd_zero _))
  have hs := discount w (cross h i j)
  rw [← one_mul (w.abv _), ← (unit_iff w (a j)).mpr hj, ← map_mul]
  convert hs using 2
  push_cast
  field_simp
  ring

lemma aligned_gain (w : FinPlace ℚ) (j₀ : Fin m) (v : Fin m → ℤ)
    (h : Aligned B w.resPrime.val v)
    (hn : ∀ (t : Choice m B) i, out (shear t) (rat v) i ≠ 0) :
    ∃ t : Choice m B, ((m:ℝ) - 2) * log w.resPrime.val ≤
      gain (.fin w) (out (shear t) (rat v)) := by
  obtain ⟨c,hc⟩ := h
  choose a ha he using hc
  by_cases hu : ∃ j, ¬ (w.resPrime.val : ℤ) ∣ a j
  · obtain ⟨j,hj⟩ := hu
    have hh (i : Fin m) : a i ∈ Set.Icc (-(B:ℤ)) (B:ℤ) := by
      have := ha i
      constructor <;> omega
    let t : Choice m B := (j,fun i => ⟨a i,hh i⟩)
    refine ⟨t, special w (hn t) j ?_ ?_⟩
    · simpa [t, out, shear, rat] using integral w (v j)
    · intro i hi
      simpa [t, out, shear, rat, hi] using cancel w he j hj i
  · push Not at hu
    refine ⟨baseChoice j₀ B, special w (hn _) j₀ ?_ ?_⟩
    · rw [base]
      exact integral w _
    · intro i _
      rw [base]
      have hd := dvd_sub (dvd_mul_of_dvd_right (hu i) c) (he i).dvd
      rw [sub_sub_cancel] at hd
      exact discount w hd

end Erdos451.Shear
