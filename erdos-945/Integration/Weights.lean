import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.Below

/-! Each rational prime carries total place weight one, including ramified primes. -/
open OAI.NumberTheory.Transcendence.Arith Finset
open scoped Classical
noncomputable section
namespace Erdos945.Spectral

variable (K : Type) [Field K] [NumberField K]

lemma weight_sum {p : ℕ} (hp : p.Prime) :
    ∑ v ∈ pPlaces K p, v.place.weight = 1 := by
  let b : Option Nat.Primes := some (⟨p,hp⟩ : Nat.Primes)
  have he₀ := Place.sum_weight_base K b
  have hf : Function.HasFiniteSupport (fun v : Place K => if v.base = b then v.weight else 0) :=
    (Place.finite_base K b).subset fun v hv => of_not_not fun h => hv (ite_eq_right h)
  have he := (Place.finsum_split hf).symm.trans he₀
  simp only [b,Place.base_inf,reduceCtorEq,ite_false,sum_const_zero,zero_add,Place.base_fin] at he
  rw [finsum_eq_sum_of_support_subset _ (s:=pPlaces K p)] at he
  · rw [← he]
    apply sum_congr rfl
    intro v hv
    have h : some v.resPrime = b := congrArg some (Subtype.ext (mem_pPlaces.mp hv))
    exact (ite_eq_left h).symm
  · intro v hv
    apply mem_pPlaces.mpr
    by_contra hn
    have he' : some v.resPrime ≠ b := fun h => hn (congrArg Subtype.val (Option.some.inj h))
    exact hv (ite_eq_right he')

def above (P : Finset ℕ) := P.biUnion (pPlaces K)

lemma mem_above {P : Finset ℕ} {v : FinPlace K} :
    v ∈ above K P ↔ v.resPrime.val ∈ P := by
  simp [above, mem_pPlaces]

lemma on_primes (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (g : ℕ → ℝ)
    (f : FinPlace K → ℝ)
    (hon : ∀ v, v.resPrime.val ∈ P → f v = g v.resPrime.val)
    (hoff : ∀ v, v.resPrime.val ∉ P → f v = 0) :
    (∑ᶠ v : FinPlace K, v.place.weight * f v) = ∑ p ∈ P, g p := by
  rw [finsum_eq_sum_of_support_subset _ (s:=above K P) (by
    intro v hv
    apply (mem_above K).mpr
    by_contra hn
    exact hv (by simp [hoff v hn]))]
  unfold above
  rw [sum_biUnion (by
    intro p _ q _ hne
    exact disjoint_left.mpr fun v h₁ h₂ =>
      hne ((mem_pPlaces.mp h₁).symm.trans (mem_pPlaces.mp h₂)))]
  apply sum_congr rfl
  intro p h
  conv => rhs; rw [← one_mul (g p), ← weight_sum K (hp p h), sum_mul]
  apply sum_congr rfl
  intro v hv
  have he := mem_pPlaces.mp hv
  rw [hon v (by rwa [he]),he]

end Erdos945.Spectral
