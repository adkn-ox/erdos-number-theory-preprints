import Integration.Preprint945

/-! Disjoint pairs of equal divisor counts. A pair is a two-element set. -/
namespace Erdos945
open Finset Real Filter

def Matching (s : Finset ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (∀ p ∈ P, p ⊆ s ∧ p.card = 2 ∧ (p.image τ).card = 1) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q)

/-- Greedy pairing leaves at most one element of each value. -/
theorem match_values (s : Finset ℕ) :
    ∃ P, Matching s P ∧ s.card ≤ 2 * P.card + (s.image τ).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : Set.InjOn τ (↑s)
    · exact ⟨∅, by simp [Matching], by simp [card_image_of_injOn h]⟩
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨x,hx,y,hy,he,hne⟩ := h
    change x ∈ s at hx
    change y ∈ s at hy
    let t := (s.erase x).erase y
    have sub : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
    have xt : x ∉ t := fun ht => notMem_erase x s (mem_of_mem_erase ht)
    have yt : y ∉ t := notMem_erase _ _
    have ss : t ⊂ s := ⟨sub, fun ht => xt (ht hx)⟩
    obtain ⟨P,⟨good,disj⟩,cnt⟩ := ih t ss
    let a : Finset ℕ := {x,y}
    have sep : ∀ p ∈ P, Disjoint a p := by
      intro p hp
      apply disjoint_left.mpr
      intro z hz hzp
      have ht := (good p hp).1 hzp
      simp only [a,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact xt ht
      · exact yt ht
    have ha : a ∉ P := fun hp => xt ((good a hp).1 (by simp [a]))
    refine ⟨insert a P, ⟨?_,?_⟩,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact ⟨insert_subset hx (singleton_subset_iff.mpr hy), by simp [a,hne], by simp [a,he]⟩
      · exact ⟨(good p hp).1.trans sub, (good p hp).2⟩
    · intro p hp q hq hne'
      rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
      · exact False.elim (hne' rfl)
      · exact sep _ hq
      · exact (sep _ hp).symm
      · exact disj p hp q hq hne'
    · have hsize : t.card = s.card - 1 - 1 := by
        unfold t
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy⟩), card_erase_of_mem hx]
      have hmon := card_le_card (image_subset_image (f:=τ) sub)
      rw [card_insert_of_notMem ha]
      omega

/-- At most the stated fraction of a long block needs to be left unpaired. -/
theorem matching_bound {X : ℝ} {n H : ℕ} (hx : 4 ≤ log X)
    (hl : 1 ≤ log (log X)) (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H) :
    ∃ P, Matching (Ioc n (n+H)) P ∧
      1 - (2 * (P.card:ℝ)) / H ≤ 18 / (H:ℝ)^((1:ℝ)/4) + 650 * scale X / √(H:ℝ) := by
  obtain ⟨P,hm,hc⟩ := match_values (Ioc n (n+H))
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hc
  change H ≤ 2 * P.card + distinct n H at hc
  have hc' : (H:ℝ) ≤ 2 * (P.card:ℝ) + distinct n H := by exact_mod_cast hc
  refine ⟨P,hm, le_trans ?_ (distinct_values hx hl hn hs)⟩
  have hp : (0:ℝ) < H := by linarith
  field_simp
  linarith

end Erdos945
