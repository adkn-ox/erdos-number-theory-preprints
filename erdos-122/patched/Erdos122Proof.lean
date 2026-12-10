module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# First descents for shifted arithmetic sequences

The classification part of Theorem 1 in Adam Henriksson's 8 December 2026 draft
*Clustering in shifted arithmetic sequences*. The obstruction spectrum uses only the shift.
-/

@[expose] public section
namespace ShiftedClustering
open Finset
noncomputable section

open scoped Classical in
/-- Inputs in the half-open prefix [0,n) belonging to S. -/
def prefixSet (S : Set ℕ) (n : ℕ) : Finset ℕ := (range n).filter (· ∈ S)

@[simp] theorem mem_prefixSet {S : Set ℕ} {n i : ℕ} :
    i ∈ prefixSet S n ↔ i < n ∧ i ∈ S := by simp [prefixSet]

/-- Natural density zero, using reciprocal-integer error tolerances. -/
def Null (S : Set ℕ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k * (prefixSet S n).card ≤ n

theorem null_mono {S T : Set ℕ} (h : S ⊆ T) (ht : Null T) : Null S := by
  intro k
  obtain ⟨N, hN⟩ := ht k
  refine ⟨N, fun n hn => le_trans (Nat.mul_le_mul_left k (card_le_card ?_)) (hN n hn)⟩
  intro i hi
  exact mem_prefixSet.mpr ⟨(mem_prefixSet.mp hi).1, h (mem_prefixSet.mp hi).2⟩

theorem null_union {S T : Set ℕ} (hs : Null S) (ht : Null T) : Null (S ∪ T) := by
  intro k
  obtain ⟨a, ha⟩ := hs (2*k)
  obtain ⟨b, hb⟩ := ht (2*k)
  refine ⟨max a b, fun n hn => ?_⟩
  have sub : prefixSet (S ∪ T) n ⊆ prefixSet S n ∪ prefixSet T n := by
    intro i hi
    obtain ⟨hn,hs | ht⟩ := mem_prefixSet.mp hi
    · exact mem_union_left _ (mem_prefixSet.mpr ⟨hn,hs⟩)
    · exact mem_union_right _ (mem_prefixSet.mpr ⟨hn,ht⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have hc := Nat.mul_le_mul_left k h
  have h₁ := ha n (le_trans (le_max_left ..) hn)
  have h₂ := hb n (le_trans (le_max_right ..) hn)
  rw [Nat.mul_add] at hc
  simp only [Nat.mul_assoc] at h₁ h₂
  omega

theorem null_initial (b : ℕ) : Null {i | i < b} := by
  intro k
  refine ⟨k*b, fun n hn => le_trans (Nat.mul_le_mul_left _ ?_) hn⟩
  have h : prefixSet {i | i < b} n ⊆ range b := by
    intro i hi
    exact mem_range.mpr (mem_prefixSet.mp hi).2
  simpa using card_le_card h

theorem outside_frequently {E S : Set ℕ} (he : ¬ Null E) (hs : Null S) (N : ℕ) :
    ∃ x ≥ N, x ∈ E ∧ x ∉ S := by
  by_contra! h
  apply he
  apply null_mono (T := S ∪ {i | i < N}) _ (null_union hs (null_initial N))
  intro x hx
  by_cases hn : N ≤ x
  · exact Or.inl (h x hn hx)
  · exact Or.inr (Nat.lt_of_not_ge hn)

private def through (Z : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => Z 0
  | k+1 => through Z k ∪ Z (k+1)

private theorem through_null {Z : ℕ → Set ℕ} (hZ : ∀ i, Null (Z i)) (k : ℕ) :
    Null (through Z k) := by
  induction k with
  | zero => exact hZ 0
  | succ k ih => exact null_union ih (hZ _)

private theorem into_through (Z : ℕ → Set ℕ) {i k : ℕ} (h : i ≤ k) :
    Z i ⊆ through Z k := by
  induction k with
  | zero => simp [Nat.eq_zero_of_le_zero h, through]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with e|e
    · subst i
      exact fun _ hx => Or.inr hx
    · exact fun _ hx => Or.inl (ih (by omega) hx)

/-- A single exceptional set suffices even for a countable family of stages. -/
theorem diagonal {Z : ℕ → Set ℕ} (hZ : ∀ k, Null (Z k)) :
    ∃ s : ℕ → ℕ, (∀ k, ∃ N, ∀ x ≥ N, k ≤ s x) ∧ Null {x | x ∈ Z (s x)} := by
  choose cut hcut using fun k => through_null hZ k k
  let eligible (x : ℕ) := (range (x+1)).filter fun k => cut k ≤ x
  let s (x : ℕ) := (eligible x).sup id
  have grow (k : ℕ) : ∃ N, ∀ x ≥ N, k ≤ s x := by
    refine ⟨max k (cut k), fun x hx => ?_⟩
    exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)
  have mono {x n : ℕ} (h : x ≤ n) : s x ≤ s n := by
    apply Finset.sup_le
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
    apply le_sup (f := id)
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi₁) (by omega)), hi₂.trans h⟩
  refine ⟨s, grow, fun k => ?_⟩
  obtain ⟨N,hN⟩ := grow k
  refine ⟨max N (cut 0), fun n hn => ?_⟩
  have ne : (eligible n).Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩⟩
  have mem : s n ∈ eligible n := by
    have h := Finset.max'_mem (eligible n) ne
    rw [Finset.max'_eq_sup', Finset.sup'_eq_sup] at h
    exact h
  have sub : prefixSet {x | x ∈ Z (s x)} n ⊆ prefixSet (through Z (s n)) n := by
    intro x hx
    obtain ⟨hh,hz⟩ := mem_prefixSet.mp hx
    exact mem_prefixSet.mpr ⟨hh, into_through Z (mono (Nat.le_of_lt hh)) hz⟩
  exact (Nat.mul_le_mul (hN n (by omega)) (card_le_card sub)).trans
    (hcut (s n) n (mem_filter.mp mem).2)

/-- The prefix counts input indices, including all multiplicities. -/
def below (f : ℕ → ℕ) (y : ℕ) : Finset ℕ :=
  (range (y+1)).filter fun n => n + f n ≤ y

@[simp] theorem mem_below {f : ℕ → ℕ} {n y : ℕ} : n ∈ below f y ↔ n + f n ≤ y := by
  simp only [below, mem_filter, mem_range]
  omega

def A (f : ℕ → ℕ) (y : ℕ) : ℕ := (below f y).card

theorem below_mono (f : ℕ → ℕ) {u v : ℕ} (h : u ≤ v) : below f u ⊆ below f v :=
  fun _ hn => mem_below.mpr ((mem_below.mp hn).trans h)

theorem A_mono (f : ℕ → ℕ) {u v : ℕ} (h : u ≤ v) : A f u ≤ A f v :=
  card_le_card (below_mono f h)

theorem A_bound (f : ℕ → ℕ) (y : ℕ) : A f y ≤ y+1 := by
  simpa [A, below] using card_le_card (filter_subset (fun n => n + f n ≤ y) (range (y+1)))

/-- The ceiling and the subtraction encode the strict upper endpoint. -/
def window (f : ℕ → ℕ) (x : ℕ) (w : ℝ) : Finset ℕ :=
  below f (x + (⌈w⌉₊ - 1)) \ below f x

theorem mem_window {f : ℕ → ℕ} {x n : ℕ} {w : ℝ} :
    n ∈ window f x w ↔ (x : ℝ) < (n + f n : ℕ) ∧ ((n + f n : ℕ) : ℝ) < x + w := by
  simp only [window, mem_sdiff, mem_below, not_le]
  by_cases h : x < n + f n
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_lt h)
    have hj' : 0 < j := by omega
    rw [hj, Nat.cast_add]
    have eqv := Nat.lt_ceil (α := ℝ) (n := j) (a := w)
    have hpos : (0 : ℝ) < j := by exact_mod_cast hj'
    constructor
    · rintro ⟨ha,_⟩
      have hh := eqv.mp (by omega)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨_, hb⟩
      have hh := eqv.mpr (by linarith)
      omega
  · have hh : ((n + f n : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.le_of_not_gt h
    exact ⟨fun p => (h p.2).elim, fun p => (not_lt_of_ge hh p.1).elim⟩

def hits (f : ℕ → ℕ) (x : ℕ) (w : ℝ) : ℕ := (window f x w).card

theorem hits_formula (f : ℕ → ℕ) (x : ℕ) (w : ℝ) :
    hits f x w = A f (x + (⌈w⌉₊ - 1)) - A f x :=
  card_sdiff_of_subset (below_mono f (Nat.le_add_right ..))

/-- The draft's convention makes the quotient zero when the shift vanishes. -/
def Small (F : ℕ → ℝ) (f : ℕ → ℕ) : Prop :=
  ∃ S : Set ℕ, Null S ∧ ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N, x ∉ S → f x ≠ 0 → (k : ℝ)*F x ≤ f x

def Grows (F : ℕ → ℝ) : Prop := ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N, (k : ℝ) ≤ F x
def Admissible (f : ℕ → ℕ) (F : ℕ → ℝ) : Prop := Grows F ∧ Small F f
def FrequentAbove (f : ℕ → ℕ) (F : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ x ≥ N, c * F x < hits f x (F x)
def Clusters (f : ℕ → ℕ) : Prop := ∀ F, Admissible f F → ∀ c, FrequentAbove f F c

def walk (f : ℕ → ℕ) (r : ℝ) (x : ℕ) : ℝ := A f x - r*x

theorem descent_exists (f : ℕ → ℕ) {r : ℝ} (hr : 1 < r) (x m : ℕ) :
    ∃ h : ℕ, m ≤ h ∧ walk f r (x+h) ≤ walk f r x := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((x : ℝ)+1)/(r-1))
  let h := max k m
  have hl : ((x : ℝ)+1)/(r-1) < h := lt_of_lt_of_le hk (by exact_mod_cast le_max_left k m)
  have hh := (div_lt_iff₀ (by linarith : 0 < r-1)).mp hl
  have bound : (A f (x+h) : ℝ) ≤ (x : ℝ) + h + 1 := by exact_mod_cast A_bound f (x+h)
  have hz : (0 : ℝ) ≤ A f x := by positivity
  refine ⟨h, le_max_right .., ?_⟩
  simp only [walk, Nat.cast_add]
  nlinarith

/-- Least return to or below the initial height after at least m steps. -/
def descent (f : ℕ → ℕ) {r : ℝ} (hr : 1 < r) (x m : ℕ) : ℕ :=
  Nat.find (descent_exists f hr x m)

theorem descent_spec (f : ℕ → ℕ) {r : ℝ} (hr : 1 < r) (x m : ℕ) :
    m ≤ descent f hr x m ∧ walk f r (x + descent f hr x m) ≤ walk f r x :=
  Nat.find_spec (descent_exists f hr x m)

theorem delayed_bound (f : ℕ → ℕ) {r : ℝ} (hr : 1 < r) (x m : ℕ) (hm : 0 < m) :
    ∃ a < m, descent f hr x m ≤ a + descent f hr (x+a) 1 := by
  let v := (range m).filter fun a => walk f r (x+a) ≤ walk f r x
  have ne : v.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hm, by simp⟩⟩
  let a := v.max' ne
  have ha := mem_filter.mp (max'_mem v ne)
  let t := descent f hr (x+a) 1
  have ht := descent_spec f hr (x+a) 1
  have hreturn : walk f r (x+(a+t)) ≤ walk f r x := by
    rw [← Nat.add_assoc]
    exact ht.2.trans ha.2
  have hend : m ≤ a+t := by
    by_contra! hh
    have mem : a+t ∈ v := mem_filter.mpr ⟨mem_range.mpr hh, hreturn⟩
    have hx : a+t ≤ a := le_max' _ _ mem
    have hp : 1 ≤ t := ht.1
    omega
  exact ⟨a, mem_range.mp ha.1, Nat.find_min' _ ⟨hend, hreturn⟩⟩

/-- The tolerances 1/d are cofinal among all positive rational tolerances.
At d=0 the set is empty. -/
def bad (f : ℕ → ℕ) {r : ℝ} (hr : 1 < r) (a d : ℕ) : Set ℕ :=
  {x | f x ≠ 0 ∧ f x < d * descent f hr (x+a) 1}

def Obstructed (f : ℕ → ℕ) (r : ℚ) : Prop :=
  ∃ hr : 1 < (r : ℝ), ∃ a d : ℕ, ¬ Null (bad f hr a d)

def Spectrum (f : ℕ → ℕ) : Set ℝ :=
  {t | t = 1 ∨ ∃ r : ℚ, t = (r : ℝ) ∧ Obstructed f r}

theorem obstruction_lower {f : ℕ → ℕ} {r : ℚ} (ho : Obstructed f r)
    {F : ℕ → ℝ} (hF : Admissible f F) {c : ℝ} (hc : c < r) : FrequentAbove f F c := by
  obtain ⟨hr,a,d,he⟩ := ho
  obtain ⟨hg,S,hS,hs⟩ := hF
  obtain ⟨k,hk⟩ := exists_nat_gt (max ((a : ℝ)+2) ((r : ℝ)*(a+1)/(r-c)))
  obtain ⟨N₁,h₁⟩ := hg k
  obtain ⟨N₂,h₂⟩ := hs d
  intro N
  obtain ⟨x,hx,hb,hout⟩ := outside_frequently he hS (max N (max N₁ N₂))
  obtain ⟨hf,hbad⟩ := hb
  have hlarge := h₁ x (by omega)
  have hsmall := h₂ x (by omega) hout hf
  let t := descent f hr (x+a) 1
  have hd : 0 < d := by
    by_contra! h
    have e : d = 0 := by omega
    simp [e] at hbad
  have hf' : (f x : ℝ) < d * (t : ℝ) := by exact_mod_cast hbad
  have hwt : F x < t := by
    exact (mul_lt_mul_iff_right₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mp (hsmall.trans_lt hf')
  have ha : (a : ℝ)+2 < F x := (lt_of_le_of_lt (le_max_left ..) hk).trans_le hlarge
  have hprod := (div_lt_iff₀ (sub_pos.mpr hc)).mp
    ((lt_of_le_of_lt (le_max_right ..) hk).trans_le hlarge)
  let u := ⌈F x⌉₊ - 1
  have hup : 0 < ⌈F x⌉₊ := Nat.ceil_pos.mpr (by linarith [show (0 : ℝ) ≤ a by positivity])
  have hu : u+1 = ⌈F x⌉₊ := by dsimp [u]; omega
  have hu₁ : (u : ℝ) < F x := Nat.lt_ceil.mp (by omega)
  have hu₂ : F x ≤ (u : ℝ)+1 := by
    calc F x ≤ (⌈F x⌉₊ : ℝ) := Nat.le_ceil _
         _ = (u : ℝ)+1 := by exact_mod_cast hu.symm
  have hau : a < u := by exact_mod_cast (show (a : ℝ) < u by linarith)
  have hv : u-a < t := by
    have hu' : u < t := by exact_mod_cast hu₁.trans hwt
    omega
  have noReturn := Nat.find_min (descent_exists f hr (x+a) 1) hv
  have hstep : walk f (r : ℝ) (x+a) < walk f (r : ℝ) (x+u) := by
    apply lt_of_not_ge
    intro h
    apply noReturn
    exact ⟨by omega, by rwa [show x+a+(u-a) = x+u by omega]⟩
  have hmono : (A f x : ℝ) ≤ A f (x+a) := by exact_mod_cast A_mono f (Nat.le_add_right x a)
  refine ⟨x, by omega, ?_⟩
  rw [hits_formula, Nat.cast_sub (A_mono f (Nat.le_add_right ..))]
  change c * F x < (A f (x+u) : ℝ) - A f x
  simp only [walk, Nat.cast_add] at hstep
  have hround := mul_le_mul_of_nonneg_left hu₂ (le_of_lt (lt_trans zero_lt_one hr))
  nlinarith

/-- All delayed widths exceeding f/k occur on a null set at an unobstructed slope. -/
private theorem delayed_exceptions {f : ℕ → ℕ} {r : ℚ} (hr : 1 < (r : ℝ))
    (ho : ¬ Obstructed f r) (m k : ℕ) (hm : 0 < m) :
    Null {x | f x ≠ 0 ∧ f x < k * (descent f hr x m + 1)} := by
  let d := k*(m+1)
  have hnull (i : ℕ) : Null (bad f hr i d) := by
    by_contra h
    exact ho ⟨hr,i,d,h⟩
  apply null_mono (T := through (fun i => bad f hr i d) m) _ (through_null hnull m)
  intro x hx
  obtain ⟨a,ha,hab⟩ := delayed_bound f hr x m hm
  let t := descent f hr (x+a) 1
  have ht : 1 ≤ t := (descent_spec f hr (x+a) 1).1
  have hmt : m*1 ≤ m*t := Nat.mul_le_mul_left m ht
  have hb : descent f hr x m + 1 ≤ (m+1)*t := by
    change descent f hr x m ≤ a+t at hab
    rw [Nat.add_mul, one_mul]
    omega
  exact into_through (fun i => bad f hr i d) ha.le
    ⟨hx.1, by simpa [d, Nat.mul_assoc] using hx.2.trans_le (Nat.mul_le_mul_left k hb)⟩

/-- A real threshold b gives an eventual upper bound in the epsilon sense. -/
def TailBound (f : ℕ → ℕ) (F : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ c > b, ∃ N : ℕ, ∀ x ≥ N, (hits f x (F x) : ℝ) ≤ c * F x

/-- A single integer-valued width attains the upper cut of the spectrum. -/
theorem integer_width_of_bound {f : ℕ → ℕ} {b : ℝ} (hb : b ∈ upperBounds (Spectrum f)) :
    ∃ W : ℕ → ℕ, Admissible f (fun x => (W x : ℝ)) ∧ TailBound f (fun x => (W x : ℝ)) b := by
  have hb₁ : 1 ≤ b := hb (show (1 : ℝ) ∈ Spectrum f from Or.inl rfl)
  have near (k : ℕ) := exists_rat_btwn (show b < b + 1/((k:ℝ)+1) from lt_add_of_pos_right _ (by positivity))
  choose q hq hq' using near
  have hr (k : ℕ) : 1 < (q k : ℝ) := hb₁.trans_lt (hq k)
  have clean (k : ℕ) : ¬ Obstructed f (q k) := fun h =>
    (not_le_of_gt (hq k)) (hb (Or.inr ⟨q k,rfl,h⟩))
  let H (k x : ℕ) := descent f (hr k) x (k+1)
  let Z (k : ℕ) : Set ℕ := {x | f x ≠ 0 ∧ f x < k*(H k x+1)}
  have hz (k : ℕ) : Null (Z k) := delayed_exceptions (hr k) (clean k) (k+1) k (by omega)
  obtain ⟨s,hgrow,hs⟩ := diagonal hz
  let W (x : ℕ) := H (s x) x + 1
  have dom (x : ℕ) : s x ≤ W x := by
    have h : s x + 1 ≤ H (s x) x := (descent_spec f (hr (s x)) x (s x+1)).1
    dsimp [W]; omega
  refine ⟨W, ⟨?_, ?_⟩, ?_⟩
  · intro k
    obtain ⟨N,hN⟩ := hgrow k
    exact ⟨N, fun x hx => by
      change (k : ℝ) ≤ W x
      exact_mod_cast (hN x hx).trans (dom x)⟩
  · refine ⟨_,hs,fun k => ?_⟩
    obtain ⟨N,hN⟩ := hgrow k
    refine ⟨N, fun x hx hout hf => ?_⟩
    have h : s x * W x ≤ f x := le_of_not_gt (fun h => hout ⟨hf,h⟩)
    change (k : ℝ) * (W x : ℝ) ≤ f x
    exact_mod_cast (Nat.mul_le_mul_right (W x) (hN x hx)).trans h
  · intro c hc
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
    obtain ⟨N,hN⟩ := hgrow k
    refine ⟨N, fun x hx => ?_⟩
    have hks : (k : ℝ) ≤ s x := by exact_mod_cast hN x hx
    have frac : 1/((s x : ℝ)+1) ≤ 1/((k : ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hqle : (q (s x) : ℝ) ≤ c := by linarith [hq' (s x)]
    have hh := (descent_spec f (hr (s x)) x (s x+1)).2
    change walk f _ (x + H (s x) x) ≤ walk f _ x at hh
    simp only [walk, Nat.cast_add] at hh
    rw [hits_formula, Nat.ceil_natCast, Nat.cast_sub (A_mono f (Nat.le_add_right ..))]
    simp only [W, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hn := mul_le_mul_of_nonneg_right hqle (by positivity : 0 ≤ (H (s x) x : ℝ))
    nlinarith [hr (s x)]

/-- Henriksson's classification for growing real widths on integer starts. -/
theorem first_descent_classification (f : ℕ → ℕ) : Clusters f ↔ ¬ BddAbove (Spectrum f) := by
  constructor
  · intro h ⟨b,hb⟩
    obtain ⟨W,hw,ht⟩ := integer_width_of_bound hb
    obtain ⟨N,hN⟩ := ht (b+1) (by linarith)
    obtain ⟨x,hx,hc⟩ := h _ hw (b+1) N
    exact (not_lt_of_ge (hN x hx)) hc
  · intro hu F hF c
    have hex : ∃ t ∈ Spectrum f, max 1 c < t := by
      by_contra! he
      exact hu ⟨max 1 c, he⟩
    obtain ⟨t,ht,htc⟩ := hex
    rcases ht with rfl | ⟨q,rfl,hq⟩
    · exact ((not_lt_of_ge (le_max_left ..)) htc).elim
    · exact obstruction_lower hq hF ((le_max_right ..).trans_lt htc)

section Limits

open Filter
open scoped Topology
open scoped ENNReal

theorem grows_iff {F : ℕ → ℝ} : Grows F ↔ Tendsto F atTop atTop := by
  rw [tendsto_atTop]
  constructor
  · intro h c
    obtain ⟨k,hk⟩ := exists_nat_gt c
    obtain ⟨N,hN⟩ := h k
    exact eventually_atTop.2 ⟨N,fun x hx => hk.le.trans (hN x hx)⟩
  · intro h k
    exact eventually_atTop.1 (h (k : ℝ))

private theorem zero_test {l : Filter ℕ} {u : ℕ → ℝ} (hn : ∀ᶠ n in l, 0 ≤ u n) :
    Tendsto u l (𝓝 0) ↔ ∀ k : ℕ, ∀ᶠ n in l, (k:ℝ)*u n ≤ 1 := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h k
    by_cases hk : k = 0
    · simp [hk]
    have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    filter_upwards [h (1/k) (by positivity), hn] with n hh hpos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hh
    linarith [(lt_div_iff₀ hk').mp hh]
  · intro h e he
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    filter_upwards [h (k+1),hn] with n hh hpos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
    apply lt_of_le_of_lt _ hk
    apply (le_div_iff₀ (by positivity : 0 < (k : ℝ)+1)).mpr
    rw [Nat.cast_add, Nat.cast_one, mul_comm] at hh
    exact hh

/-- The arithmetic density predicate used in the proof is ordinary natural density zero. -/
theorem null_iff (S : Set ℕ) :
    Null S ↔ Tendsto (fun n : ℕ => ((prefixSet S n).card : ℝ)/n) atTop (𝓝 0) := by
  rw [zero_test (Eventually.of_forall (fun n => by positivity))]
  constructor
  · intro h k
    obtain ⟨N,hN⟩ := h k
    apply eventually_atTop.2
    refine ⟨max N 1, fun n hn => ?_⟩
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [← mul_div_assoc, div_le_one hp]
    exact_mod_cast hN n (by omega)
  · intro h k
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h k)
    refine ⟨max N 1,fun n hn => ?_⟩
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hh := hN n (by omega)
    rw [← mul_div_assoc, div_le_one hp] at hh
    exact_mod_cast hh

/-- The paper's smallness assumption written with actual division, one exceptional
set of natural density zero, and the limit along its complement. -/
def RatioSmall (F : ℕ → ℝ) (f : ℕ → ℕ) : Prop :=
  ∃ E : Set ℕ, Tendsto (fun n : ℕ => ((prefixSet E n).card : ℝ)/n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => F n / (f n : ℝ)) (atTop ⊓ 𝓟 Eᶜ) (𝓝 0)

theorem small_iff {F : ℕ → ℝ} {f : ℕ → ℕ} (hpos : ∀ᶠ n in atTop, 0 ≤ F n) :
    Small F f ↔ RatioSmall F f := by
  have equiv (E : Set ℕ) :
      Tendsto (fun n : ℕ => F n / (f n : ℝ)) (atTop ⊓ 𝓟 Eᶜ) (𝓝 0) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N, x ∉ E → f x ≠ 0 → (k : ℝ)*F x ≤ f x := by
    have nonneg : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 Eᶜ, 0 ≤ F n / (f n : ℝ) := by
      apply eventually_inf_principal.mpr
      filter_upwards [hpos] with n hn _
      exact div_nonneg hn (by positivity)
    rw [zero_test nonneg]
    simp only [eventually_inf_principal, eventually_atTop, Set.mem_compl_iff]
    constructor
    · intro h k
      obtain ⟨N,hN⟩ := h k
      refine ⟨N,fun x hx he hf => ?_⟩
      have hh := hN x hx he
      simpa [← mul_div_assoc, div_le_one (show (0 : ℝ) < f x by exact_mod_cast Nat.pos_of_ne_zero hf)] using hh
    · intro h k
      obtain ⟨N,hN⟩ := h k
      refine ⟨N,fun x hx he => ?_⟩
      by_cases hh : f x = 0
      · simp [hh]
      · rw [← mul_div_assoc, div_le_one (show (0 : ℝ) < f x by exact_mod_cast Nat.pos_of_ne_zero hh)]
        exact hN x hx he hh
  simp only [Small, RatioSmall, ← null_iff, equiv]

theorem admissible_iff (f : ℕ → ℕ) (F : ℕ → ℝ) :
    Admissible f F ↔ Tendsto F atTop atTop ∧ RatioSmall F f := by
  constructor
  · rintro ⟨hg,hs⟩
    have ht := grows_iff.mp hg
    exact ⟨ht, (small_iff (tendsto_atTop.mp ht 0)).mp hs⟩
  · rintro ⟨ht,hs⟩
    exact ⟨grows_iff.mpr ht,(small_iff (tendsto_atTop.mp ht 0)).mpr hs⟩

def R (f : ℕ → ℕ) : ℝ≥0∞ := ⨆ t : Spectrum f, ENNReal.ofReal (t : ℝ)

private theorem R_le_iff (f : ℕ → ℕ) {b : ℝ} (hb : 0 ≤ b) :
    R f ≤ ENNReal.ofReal b ↔ b ∈ upperBounds (Spectrum f) := by
  simp only [R, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hb]
  exact ⟨fun h t ht => h ⟨t,ht⟩, fun h t => h t.property⟩

theorem clusters_iff_R_top (f : ℕ → ℕ) : Clusters f ↔ R f = ⊤ := by
  rw [first_descent_classification]
  constructor
  · intro h
    by_contra ht
    have he := ENNReal.ofReal_toReal ht
    exact h ⟨_,(R_le_iff f ENNReal.toReal_nonneg).mp he.ge⟩
  · rintro he ⟨b,hb⟩
    have h1 : 1 ≤ b := hb (Or.inl rfl)
    have hh := (R_le_iff f (by linarith : 0 ≤ b)).mpr hb
    rw [he,top_le_iff] at hh
    exact ENNReal.ofReal_ne_top hh

end Limits
end
end ShiftedClustering
