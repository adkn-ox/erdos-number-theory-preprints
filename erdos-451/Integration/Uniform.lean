import Integration.Germs

/-! Specialize the rational logarithmic Jacobian theorem to a fixed finite
family of shears and remove the ultrafilter quantifier by contradiction. -/

open Filter MvPolynomial OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields OAI.NumberTheory.Vojta.Geometry.Boundary
open scoped Classical
noncomputable section
namespace Erdos451.Shear

attribute [local instance high] IntermediateField.algebra'
variable {m : ℕ} {A : Type} [Fintype A] [Nonempty A] (a : A → Chart m)

def Good (v : Fin m → ℤ) (H : ℝ) : Prop :=
  (∀ t i, out (a t) (rat v) i ≠ 0) ∧
  ∀ c : Place ℚ → A, (∑ᶠ w : Place ℚ, gain w (out (a (c w)) (rat v))) ≤ H

theorem generic (h : RationalLogJacobianBound)
    {S : Type} (u : Ultrafilter S) {H : S → ℝ} (hH : Tendsto H (u : Filter S) atTop)
    (v : S → Fin m → ℤ) (box : ∀ s i, |(v s i : ℝ)| ≤ Real.exp (H s))
    (gen : ∀ P : MvPolynomial (Fin m) ℚ, P ≠ 0 → ∀ᶠ s in (u : Filter S), Outside P (v s)) :
    ∀ᶠ s in (u : Filter S), Good a (v s) (H s) := by
  let F := IntermediateField.adjoin ℚ (Set.range (coords u v))
  let x : Fin m → F := fun i =>
    ⟨coords u v i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have hx : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp F.val (independent u v gen)
  have hg : IntermediateField.adjoin ℚ (Set.range x) = ⊤ := generators (coords u v)
  have ht : IsTranscendenceBasis ℚ x :=
    IntermediateField.tb_iff.mpr ⟨hx, top_unique (hg ▸
      (show IntermediateField.adjoin ℚ (Set.range x) ≤
        (IntermediateField.adjoin ℚ (Set.range x)).acl from IntermediateField.le_acl _))⟩
  choose ev hev hht using fun z : F => bounded u hH v box z.val z.property
  let y (t : A) := out (a t) x
  let z (t : A) (s : S) := out (a t) (rat (v s))
  have hy (t : A) (i : Fin m) : F.val (y t i) = ↑(fun s => z t s i) := by
    change F.val (out (a t) x i) = _
    rw [out, map_add, map_mul, AlgHom.commutes]
    exact eval_out u (coords u v) (fun s => rat (v s)) (fun _ => rfl) (a t) i
  have hj (t : A) : F.val (jac (y t)) = ↑(fun s => jac (z t s)) := by
    rw [jac, map_inv₀, map_prod]
    exact eval_jac u (fun i => F.val (y t i)) (z t) (hy t)
  have hn (t : A) : jac (y t) ≠ 0 :=
    inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => out_ne ht (a t) i)
  have hy' : ∀ᶠ s in (u : Filter S), ∀ t i, ev (y t i) s = z t s i := by
    exact eventually_all.mpr fun t => eventually_all.mpr fun i =>
      Germ.coe_eq.mp ((hev _).symm.trans (hy t i))
  have hj' : ∀ᶠ s in (u : Filter S), ∀ t, ev (jac (y t)) s = jac (z t s) := by
    exact eventually_all.mpr fun t => Germ.coe_eq.mp ((hev _).symm.trans (hj t))
  have hn' : ∀ᶠ s in (u : Filter S), ∀ t i, z t s i ≠ 0 := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun i => Ultrafilter.eventually_not.mpr ?_
    intro he
    have hz : F.val (y t i) = 0 := (hy t i).trans (Germ.coe_eq.mpr he)
    exact out_ne ht (a t) i (F.val.injective (hz.trans (map_zero F.val).symm))
  have hb := h S u H hH F F.val.toRingHom ev hev hht (Fin m) x hx hg
    (kaehlerBasis ht) A y (fun t => jac (y t)) (fun t => log_jac ht (a t)) hn 1 zero_lt_one
  filter_upwards [hb,hy',hj',hn'] with s hs h₁ h₂ h₃
  refine ⟨h₃,fun c => ?_⟩
  have hu := hs c
  simp only [h₁,h₂,one_mul] at hu
  exact hu

theorem uniform (h : RationalLogJacobianBound) :
    ∃ P : MvPolynomial (Fin m) ℚ, P ≠ 0 ∧ ∃ N : ℕ,
    ∀ v : Fin m → ℤ, Outside P v → ∀ H : ℝ, N ≤ H →
      (∀ i, |(v i : ℝ)| ≤ Real.exp H) → Good a v H := by
  by_contra! fail
  let S := Finset (MvPolynomial (Fin m) ℚ) × ℕ
  let P (s : S) := ∏ p ∈ s.1, if p = 0 then 1 else p
  have hn (s : S) : P s ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    split <;> simp_all only [ne_eq, one_ne_zero, not_false_eq_true]
  choose v hv H hH box bad using fun s : S => fail (P s) (hn s) s.2
  let u := Ultrafilter.of (atTop : Filter S)
  have hu : (u : Filter S) ≤ atTop := Ultrafilter.of_le _
  have snd : Tendsto (fun s : S => s.2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop ((∅, n) : S)] with s hs
    exact hs.2
  have ht : Tendsto H (u : Filter S) atTop :=
    (tendsto_atTop_mono hH (tendsto_natCast_atTop_atTop.comp snd)).mono_left hu
  have gen (p : MvPolynomial (Fin m) ℚ) (hp : p ≠ 0) :
      ∀ᶠ s in (u : Filter S), Outside p (v s) := by
    filter_upwards [(eventually_ge_atTop (({p},0) : S)).filter_mono hu] with s hs
    have hm : p ∈ s.1 := hs.1 (Finset.mem_singleton_self p)
    have he := hv s
    unfold Outside P at he
    rw [map_prod, Finset.prod_ne_zero_iff] at he
    simpa [hp, Outside] using he p hm
  obtain ⟨s,hs⟩ := (generic a h u ht v box gen).exists
  exact bad s hs

end Erdos451.Shear
