/-
  Monochromatic arithmetic progressions with prescribed lengths
  Based on the 8 December 2026 manuscript by Adam Henriksson.
  Independent Lean formalization using only the standard Lean 4 prelude.

  The main characterization uses exhaustive finite colour words. Its test is
  intentionally simple. The parity matrix in the manuscript is more efficient.
-/
namespace Erdos187

abbrev Colouring := Nat → Bool

/-- On the positive integers, coordinate zero denotes the integer one. -/
def Admissible (f : Nat → Nat) : Prop :=
  ∀ c : Colouring, ∃ b : Bool, ∀ D : Nat, ∃ d a : Nat,
    D < d ∧ ∀ i : Nat, i < f d → c (a + i*d) = b

/-- The two-sided version, with exactly one recurring colour. -/
def AdmissibleZ (f : Nat → Nat) : Prop :=
  ∀ c : Int → Bool, ∃ b : Bool, ∀ D : Nat, ∃ d : Nat, ∃ a : Int,
    D < d ∧ ∀ i : Nat, i < f d → c (a + ((i*d : Nat) : Int)) = b

private def Unbounded (P : Nat → Prop) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ P n

private theorem splitBits {P : Nat → Prop} (hp : Unbounded P) (bit : Nat → Bool) :
    ∃ b : Bool, Unbounded (fun n => P n ∧ bit n = b) := by
  by_cases hf : Unbounded (fun n => P n ∧ bit n = false)
  · exact ⟨false, hf⟩
  · obtain ⟨K, hK⟩ := Classical.not_forall.mp hf
    refine ⟨true, ?_⟩
    intro N
    obtain ⟨n, hn, hP⟩ := hp (max K N)
    have hKn := Nat.le_trans (Nat.le_max_left K N) hn
    have hNn := Nat.le_trans (Nat.le_max_right K N) hn
    cases e : bit n with
    | false => exact False.elim (hK ⟨n, hKn, hP, e⟩)
    | true => exact ⟨n, hNn, hP, e⟩

private structure Pool where
  mem : Nat → Prop
  large : Unbounded mem

private noncomputable def pickBit (p : Pool) (bit : Nat → Bool) : Bool :=
  Classical.choose (splitBits p.large bit)

private noncomputable def pools (row : Nat → Colouring) : Nat → Pool
  | 0 => ⟨fun _ => True, fun N => ⟨N, Nat.le_refl _, True.intro⟩⟩
  | k+1 =>
    let p := pools row k
    let bit := fun n => row n k
    ⟨fun n => p.mem n ∧ bit n = pickBit p bit,
      Classical.choose_spec (splitBits p.large bit)⟩

/-- A binary sequence of rows has a limit along arbitrarily late rows on every prefix. -/
private theorem diagonal (row : Nat → Colouring) :
    ∃ c : Colouring, ∀ s N : Nat, ∃ n, N ≤ n ∧ ∀ i, i < s → row n i = c i := by
  let c := fun k => pickBit (pools row k) (fun n => row n k)
  have agree : ∀ s n, (pools row s).mem n → ∀ i, i < s → row n i = c i := by
    intro s
    induction s with
    | zero => intro n _ i hi; omega
    | succ k ih =>
      intro n hn i hi
      change (pools row k).mem n ∧ row n k = c k at hn
      by_cases h : i = k
      · simpa [h] using hn.2
      · exact ih n hn.1 i (by omega)
  refine ⟨c, ?_⟩
  intro s N
  obtain ⟨n, hn, hp⟩ := (pools row s).large N
  exact ⟨n, hn, agree s n hp⟩

private theorem oneColour {P : Bool → Nat → Prop}
    (h : ∀ D, ∃ d, D < d ∧ ∃ b, P b d) :
    ∃ b, ∀ D, ∃ d, D < d ∧ P b d := by
  by_cases hf : ∀ D, ∃ d, D < d ∧ P false d
  · exact ⟨false, hf⟩
  · obtain ⟨K, hK⟩ := Classical.not_forall.mp hf
    refine ⟨true, ?_⟩
    intro D
    obtain ⟨d, hd, b, hb⟩ := h (max D K)
    have hD := Nat.lt_of_le_of_lt (Nat.le_max_left D K) hd
    have hK' := Nat.lt_of_le_of_lt (Nat.le_max_right D K) hd
    cases b with
    | false => exact False.elim (hK ⟨d, hK', hb⟩)
    | true => exact ⟨d, hD, hb⟩

/-- A success wholly visible before n, with the difference also bounded by n. -/
def Hit (f : Nat → Nat) (D n : Nat) (c : Colouring) : Prop :=
  ∃ d, d < n ∧ D < d ∧ ∃ a, a < n ∧
    ∀ i, i < f d → a + i*d < n ∧ c (a + i*d) = c a

private theorem hit_mono {f D n m c} (hn : n ≤ m) (h : Hit f D n c) :
    Hit f D m c := by
  obtain ⟨d, hd, hD, a, ha, hp⟩ := h
  refine ⟨d, by omega, hD, a, by omega, ?_⟩
  intro i hi
  exact ⟨Nat.lt_of_lt_of_le (hp i hi).1 hn, (hp i hi).2⟩

private theorem hit_congr {f D n c c'} (he : ∀ i, i < n → c i = c' i)
    (h : Hit f D n c) : Hit f D n c' := by
  obtain ⟨d, hd, hD, a, ha, hp⟩ := h
  refine ⟨d, hd, hD, a, ha, ?_⟩
  intro i hi
  obtain ⟨hj, heq⟩ := hp i hi
  exact ⟨hj, (he _ hj).symm.trans (heq.trans (he _ ha))⟩

private theorem exists_hit {f D c d a b} (hd : D < d)
    (h : ∀ i, i < f d → c (a + i*d) = b) : ∃ n, Hit f D n c := by
  refine ⟨a + f d*d + d + 1, d, by omega, hd, a, by omega, ?_⟩
  intro i hi
  have hm := Nat.mul_le_mul_right d (Nat.le_of_lt hi)
  have h0 := h 0 (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  exact ⟨by omega, (h i hi).trans (by simpa using h0.symm)⟩

private theorem admissible_iff_uniform (f : Nat → Nat) :
    Admissible f ↔ ∀ D, ∃ n, ∀ c, Hit f D n c := by
  constructor
  · intro hf D
    apply Classical.byContradiction
    intro hbad
    have bad : ∀ n, ∃ c, ¬Hit f D n c := fun n =>
      Classical.not_forall.mp (fun h => hbad ⟨n, h⟩)
    let row := fun n => Classical.choose (bad n)
    obtain ⟨c, hc⟩ := diagonal row
    obtain ⟨b, hb⟩ := hf c
    obtain ⟨d, a, hd, hp⟩ := hb D
    obtain ⟨s, hs⟩ := exists_hit hd hp
    obtain ⟨n, hn, he⟩ := hc s s
    exact (Classical.choose_spec (bad n)) (hit_mono hn
      (hit_congr (fun i hi => (he i hi).symm) hs))
  · intro hw c
    have successes : ∀ D, ∃ d, D < d ∧ ∃ b : Bool, ∃ a, ∀ i, i < f d → c (a+i*d) = b := by
      intro D
      obtain ⟨n, hn⟩ := hw D
      obtain ⟨d, _, hd, a, _, hh⟩ := hn c
      exact ⟨d, hd, c a, a, fun i hi => (hh i hi).2⟩
    obtain ⟨b, hb⟩ := oneColour successes
    refine ⟨b, ?_⟩
    intro D
    obtain ⟨d, hd, a, ha⟩ := hb D
    exact ⟨d, a, hd, ha⟩

/-- Exhaust all binary words of exactly n positions. -/
def allWords : (n : Nat) → ((Fin n → Bool) → Bool) → Bool
  | 0, test => test (fun i => Fin.elim0 i)
  | n+1, test =>
    allWords n (fun w => test (Fin.cases false w)) &&
    allWords n (fun w => test (Fin.cases true w))

private theorem allWords_spec (n : Nat) (test : (Fin n → Bool) → Bool) :
    allWords n test = true ↔ ∀ w, test w = true := by
  induction n with
  | zero =>
    constructor
    · intro h w
      have hw : w = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
      simpa only [hw] using h
    · exact fun h => h _
  | succ n ih =>
    simp only [allWords, Bool.and_eq_true, ih]
    constructor
    · intro h w
      have he : Fin.cases (w 0) (fun i => w i.succ) = w := by
        funext i
        exact Fin.cases (by rfl) (fun _ => by rfl) i
      rw [← he]
      cases w 0
      · exact h.1 _
      · exact h.2 _
    · exact fun h => ⟨fun _ => h _, fun _ => h _⟩

private def extendWord {n : Nat} (w : Fin n → Bool) (j : Nat) : Bool :=
  if h : j < n then w ⟨j,h⟩ else false

/-- Exhaust all permitted differences, starts, and term indices in one word. -/
def hitTest (f : Nat → Nat) (D n : Nat) (c : Colouring) : Bool :=
  (List.range n).any fun d =>
    decide (D < d) && (List.range n).any fun a =>
      (List.range (f d)).all fun i =>
        decide (a+i*d < n) && decide (c (a+i*d) = c a)

private theorem hitTest_spec (f D n c) : hitTest f D n c = true ↔ Hit f D n c := by
  simp [hitTest, Hit, List.any_eq_true, List.all_eq_true, List.mem_range]

/-- Computable test. Only f(d) for D < d < n can affect its answer. -/
def certificate (f : Nat → Nat) (D n : Nat) : Bool :=
  allWords n (fun w => hitTest f D n (extendWord w))

theorem certificate_spec (f D n) : certificate f D n = true ↔ ∀ c, Hit f D n c := by
  rw [certificate, allWords_spec]
  constructor
  · intro h c
    let w : Fin n → Bool := fun i => c i.val
    apply hit_congr (c := extendWord w)
    · intro i hi
      simp [extendWord, hi, w]
    · exact (hitTest_spec ..).mp (h w)
  · intro h w
    exact (hitTest_spec ..).mpr (h _)

/-- Exact classification by an intersection of unions of explicit finite tests. -/
theorem admissible_iff_certificates (f : Nat → Nat) :
    Admissible f ↔ ∀ D, ∃ n, certificate f D n = true := by
  simp only [certificate_spec, admissible_iff_uniform]

private def code : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private def decode (n : Nat) : Int :=
  if n % 2 = 0 then Int.ofNat (n/2) else Int.negSucc (n/2)

private theorem decode_code (z : Int) : decode (code z) = z := by
  cases z with
  | ofNat n => simp [decode, code]
  | negSucc n =>
    have h : (2*n+1)%2 ≠ 0 := by omega
    have e : (2*n+1)/2 = n := by omega
    simp [decode, code, h, e]

private theorem finite_bound (p : Nat → Nat) : ∀ k, ∃ s, ∀ i, i < k → p i < s := by
  intro k
  induction k with
  | zero => exact ⟨0,fun _ hi => by omega⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨max s (p k + 1), ?_⟩
    intro i hi
    by_cases h : i = k
    · rw [h]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)
    · exact Nat.lt_of_lt_of_le (hs i (by omega)) (Nat.le_max_left ..)

/-- A limit of far-out translates of c. Every finite progression in the limit
is reproduced at a nonnegative start in c, term for term. -/
private theorem twoSidedLimit (c : Colouring) :
    ∃ z : Int → Bool, ∀ (a : Int) (d k : Nat), ∃ s : Nat, ∀ i, i < k →
      c (s+i*d) = z (a + ((i*d : Nat) : Int)) := by
  let row : Nat → Colouring := fun n j => c ((decode j + (n : Int)).toNat)
  obtain ⟨v, hv⟩ := diagonal row
  refine ⟨fun x => v (code x), ?_⟩
  intro a d k
  obtain ⟨L, hL⟩ := finite_bound (fun i => code (a + ((i*d : Nat) : Int))) k
  obtain ⟨n, hn, he⟩ := hv L (-a).toNat
  have hcast : -a ≤ ((-a).toNat : Int) := by
    rw [Int.ofNat_toNat]; exact Int.le_max_left ..
  have ha : 0 ≤ a + (n : Int) := by omega
  refine ⟨(a + (n : Int)).toNat, ?_⟩
  intro i hi
  have h := he _ (hL i hi)
  simp only [row, decode_code] at h
  have heq : a + ((i*d : Nat) : Int) + (n : Int) = a + (n : Int) + ((i*d : Nat) : Int) := by omega
  simpa only [heq, Int.toNat_add_nat ha] using h

/-- The positive-integer and integer versions have identical admissible lengths. -/
theorem positive_iff_integer (f : Nat → Nat) : Admissible f ↔ AdmissibleZ f := by
  constructor
  · intro hf z
    obtain ⟨b, hb⟩ := hf (fun n => z (n : Int))
    refine ⟨b, ?_⟩
    intro D
    obtain ⟨d,a,hd,h⟩ := hb D
    exact ⟨d,(a : Int),hd,fun i hi => by simpa only [Int.natCast_add] using h i hi⟩
  · intro hf c
    obtain ⟨z, hz⟩ := twoSidedLimit c
    obtain ⟨b, hb⟩ := hf z
    refine ⟨b, ?_⟩
    intro D
    obtain ⟨d,a,hd,h⟩ := hb D
    obtain ⟨s, hs⟩ := hz a d (f d)
    exact ⟨d,s,hd,fun i hi => (hs i hi).trans (h i hi)⟩

theorem integer_iff_certificates (f : Nat → Nat) :
    AdmissibleZ f ↔ ∀ D, ∃ n, certificate f D n = true :=
  (positive_iff_integer f).symm.trans (admissible_iff_certificates f)

/-- A concrete set-valued answer in the "determine the admissible set" reading. -/
theorem classified_set :
    (fun f => ∀ D, ∃ n, certificate f D n = true) = AdmissibleZ := by
  funext f
  exact propext (integer_iff_certificates f).symm

/-- Eventual big-O for nonnegative integer functions. An integral constant suffices. -/
def BigO (f g : Nat → Nat) : Prop :=
  ∃ K N : Nat, ∀ n, N ≤ n → f n ≤ K * g n

private def markers (endOf : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (markers endOf k + 1) (endOf (markers endOf k) + 1)

private theorem marker_step (e : Nat → Nat) (k) :
    markers e k < markers e (k+1) :=
  Nat.le_max_left ..

private theorem marker_end (e : Nat → Nat) (k) :
    e (markers e k) < markers e (k+1) :=
  Nat.le_max_right ..

private theorem marker_mono (e : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    markers e i ≤ markers e j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases hij : i ≤ j
    · exact Nat.le_trans (ih hij) (Nat.le_of_lt (marker_step e j))
    · have heq : i = j+1 := by omega
      simp [heq]

private theorem marker_large (e : Nat → Nat) (k) : k ≤ markers e k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have h := marker_step e k; omega

/-- Raise an arbitrary admissible profile past any given thresholds on an unbounded
set while preserving both admissibility and every original value as a lower bound. -/
theorem inflate {f : Nat → Nat} (hf : Admissible f) (threshold : Nat → Nat) :
    ∃ g, Admissible g ∧ (∀ d, f d ≤ g d) ∧
      ∀ N, ∃ d, N ≤ d ∧ threshold d ≤ g d := by
  let windows := (admissible_iff_uniform f).mp hf
  let e := fun D => Classical.choose (windows D)
  let marked := fun d => ∃ k, markers e k = d
  let g := fun d => @ite Nat (marked d) (Classical.propDecidable _) (max (f d) (threshold d)) (f d)
  have keep : ∀ k d, markers e k < d → d < e (markers e k) → g d = f d := by
    intro k d hleft hright
    have hu : ¬marked d := by
      intro hx
      obtain ⟨j,rfl⟩ := hx
      by_cases hj : j ≤ k
      · have h := marker_mono e hj; omega
      · have h := marker_mono e (show k+1 ≤ j by omega)
        have h' := marker_end e k
        omega
    exact if_neg hu
  refine ⟨g, (admissible_iff_uniform g).mpr ?_, ?_, ?_⟩
  · intro D
    let m := markers e D
    refine ⟨e m, ?_⟩
    intro c
    obtain ⟨d,hd,hmd,a,ha,hp⟩ := Classical.choose_spec (windows m) c
    have hD : D ≤ m := marker_large e D
    refine ⟨d,hd,by omega,a,ha,?_⟩
    rw [keep D d hmd hd]
    exact hp
  · intro d
    by_cases h : marked d <;> simp [g, h, Nat.le_max_left]
  · intro N
    refine ⟨markers e N, marker_large e N, ?_⟩
    have h : marked (markers e N) := ⟨N,rfl⟩
    simp [g, h, Nat.le_max_right]

private theorem above_multiple (K v : Nat) : K*v < (K+1)*(v+1) := by
  rw [Nat.mul_add, Nat.add_mul]
  simp
  omega

/-- Every admissible function has a strictly larger admissible big-O class. -/
theorem no_maximal_rate {f : Nat → Nat} (hf : Admissible f) :
    ∃ g, Admissible g ∧ (∀ d, f d ≤ g d) ∧ ¬BigO g f := by
  obtain ⟨g,hg,hmajor,hspike⟩ := inflate hf (fun d => (d+1)*(f d+1))
  refine ⟨g,hg,hmajor,?_⟩
  intro h
  obtain ⟨K,N,hKN⟩ := h
  obtain ⟨d,hd,hs⟩ := hspike (max K N)
  have hK := Nat.le_trans (Nat.le_max_left K N) hd
  have hN := Nat.le_trans (Nat.le_max_right K N) hd
  have hi := above_multiple d (f d)
  have hm := Nat.mul_le_mul_right (f d) hK
  have hb := hKN d hN
  omega

private def listMax (F : Nat → Nat → Nat) (d : Nat) : Nat → Nat
  | 0 => F 0 d
  | i+1 => max (listMax F d i) (F (i+1) d)

private theorem listMax_ge (F : Nat → Nat → Nat) (d i j : Nat) (h : j ≤ i) :
    F j d ≤ listMax F d i := by
  induction i with
  | zero =>
    have he : j = 0 := by omega
    simp [he,listMax]
  | succ i ih =>
    by_cases hj : j ≤ i
    · exact Nat.le_trans (ih hj) (Nat.le_max_left ..)
    · have he : j = i+1 := by omega
      rw [he]; exact Nat.le_max_right ..

/-- No countable family, even one containing inadmissible functions, dominates
the class of all admissible profiles. -/
theorem no_countable_dominating_family (F : Nat → Nat → Nat) :
    ∃ g, AdmissibleZ g ∧ ∀ j, ¬BigO g (F j) := by
  have zeroOK : Admissible (fun _ => 0) := by
    intro c
    exact ⟨false,fun D => ⟨D+1,0,Nat.lt_succ_self _,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  obtain ⟨g,hg,_,hspike⟩ := inflate zeroOK (fun d => (d+1)*(listMax F d d + 1))
  refine ⟨g,(positive_iff_integer g).mp hg,?_⟩
  intro j hj
  obtain ⟨K,N,hKN⟩ := hj
  obtain ⟨d,hd,hs⟩ := hspike (max j (max K N))
  have hjd := Nat.le_trans (Nat.le_max_left j (max K N)) hd
  have h1 := Nat.le_trans (Nat.le_max_right j (max K N)) hd
  have hK := Nat.le_trans (Nat.le_max_left K N) h1
  have hN := Nat.le_trans (Nat.le_max_right K N) h1
  have hM := listMax_ge F d d j hjd
  have hm1 := Nat.mul_le_mul_left K hM
  have hm2 := Nat.mul_le_mul_right (listMax F d d) hK
  have hi := above_multiple d (listMax F d d)
  have hb := hKN d hN
  omega

theorem no_maximal_integer_rate {f : Nat → Nat} (hf : AdmissibleZ f) :
    ∃ g, AdmissibleZ g ∧ (∀ d, f d ≤ g d) ∧ ¬BigO g f := by
  obtain ⟨g,hg,hm,ho⟩ := no_maximal_rate ((positive_iff_integer f).mpr hf)
  exact ⟨g,(positive_iff_integer g).mp hg,hm,ho⟩

/-- For nondecreasing unbounded positive-in-the-tail integer profiles, this
is the integer-multiplier form of slow variation. K is the reciprocal
tolerance. Monotonicity then sandwiches every fixed real dilation. -/
def SlowlyVarying (f : Nat → Nat) : Prop :=
  ∀ q K : Nat, ∃ N, ∀ x, N ≤ x → K * (f (q*x) - f x) ≤ f x

def Nondecreasing (f : Nat → Nat) : Prop := ∀ {i j}, i ≤ j → f i ≤ f j
def UnboundedRate (f : Nat → Nat) : Prop := ∀ B, ∃ x, B ≤ f x

private def slope (i : Nat) := 2*(i+1)

private structure Stage where
  start : Nat
  peak : Nat
  resume : Nat

private def height (f : Nat → Nat) (i : Nat) (t : Stage) :=
  slope i * (f t.peak - f t.start)

private def ramp (f : Nat → Nat) (i : Nat) (t : Stage) (d : Nat) :=
  min (height f i t) (slope i * (f d - f t.start))

private theorem ramp_change (s cap base u v : Nat) (huv : u ≤ v) :
    min cap (s*(v-base)) ≤ min cap (s*(u-base)) + s*(v-u) := by
  have h := Nat.mul_le_mul_left s (show v-base ≤ (u-base)+(v-u) by omega)
  rw [Nat.mul_add] at h
  omega

private theorem listMax_upper (F : Nat → Nat → Nat) (d k B : Nat)
    (h : ∀ i, i ≤ k → F i d ≤ B) : listMax F d k ≤ B := by
  induction k with
  | zero => exact h 0 (Nat.le_refl _)
  | succ k ih => exact Nat.max_le.mpr ⟨ih (fun i hi => h i (by omega)), h _ (Nat.le_refl _)⟩

private theorem listMax_attains (F : Nat → Nat → Nat) (d k : Nat) :
    ∃ i, i ≤ k ∧ listMax F d k = F i d := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ k ih =>
    obtain ⟨i,hi,he⟩ := ih
    by_cases h : F (k+1) d ≤ listMax F d k
    · exact ⟨i,by omega,(Nat.max_eq_left h).trans he⟩
    · exact ⟨k+1,Nat.le_refl _,Nat.max_eq_right (by omega)⟩

private theorem regular_stages (f e m : Nat → Nat) (hm : Nondecreasing f) (hu : UnboundedRate f) :
    ∃ t : Nat → Stage, ∀ i,
      i ≤ (t i).start ∧ slope i * m i ≤ (t i).start ∧
      (t i).start ≤ (t i).peak ∧ 2 * f (t i).start < f (t i).peak ∧
      (t i).peak ≤ (t i).resume ∧ height f i (t i) ≤ f (t i).resume ∧
      (t i).resume ≤ (t (i+1)).start ∧ e (t i).resume ≤ (t (i+1)).start := by
  let large := fun B => Classical.choose (hu B)
  have hits (B) : B ≤ f (large B) := Classical.choose_spec (hu B)
  let mk := fun i prev =>
    let a := max prev (max i (slope i * m i))
    let b := max a (large (2*f a + 1))
    let c := max b (large (slope i * (f b - f a)))
    Stage.mk a b c
  let t : Nat → Stage := fun i => Nat.rec (mk 0 0)
    (fun j old => mk (j+1) (max old.resume (e old.resume))) i
  have specs (i prev) :
      i ≤ (mk i prev).start ∧ slope i * m i ≤ (mk i prev).start ∧
      (mk i prev).start ≤ (mk i prev).peak ∧
      2 * f (mk i prev).start < f (mk i prev).peak ∧
      (mk i prev).peak ≤ (mk i prev).resume ∧
      height f i (mk i prev) ≤ f (mk i prev).resume := by
    let a := (mk i prev).start
    let b := (mk i prev).peak
    refine ⟨Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..),
      Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..),
      Nat.le_max_left .., ?_, Nat.le_max_left .., ?_⟩
    · exact Nat.le_trans (hits (2*f a+1)) (hm (Nat.le_max_right ..))
    · exact Nat.le_trans (hits (slope i * (f b-f a))) (hm (Nat.le_max_right ..))
  refine ⟨t,?_⟩
  intro i
  have hs : ∃ prev, t i = mk i prev := by
    cases i with
    | zero => exact ⟨0,rfl⟩
    | succ i => exact ⟨_,rfl⟩
  obtain ⟨prev,he⟩ := hs
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := specs i prev
  rw [← he] at h1 h2 h3 h4 h5 h6
  exact ⟨h1,h2,h3,h4,h5,h6,
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..),
    Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)⟩

/-- No maximal rate persists even for nondecreasing, unbounded, slowly
varying functions. Ramps in the value f(d) start beyond a modulus of slow
variation and are capped before an unchanged forcing window. -/
theorem no_maximal_slow_rate {f : Nat → Nat} (hf : AdmissibleZ f)
    (hmono : Nondecreasing f) (hunb : UnboundedRate f) (hslow : SlowlyVarying f) :
    ∃ g, AdmissibleZ g ∧ Nondecreasing g ∧ UnboundedRate g ∧ SlowlyVarying g ∧
      (∀ d, f d ≤ g d) ∧ ¬BigO g f := by
  let windows := (admissible_iff_uniform f).mp ((positive_iff_integer f).mpr hf)
  let e := fun D => Classical.choose (windows D)
  let m := fun i => Classical.choose (hslow (slope i) (slope i * slope i))
  have mod_spec (i x) (hx : m i ≤ x) :
      (slope i*slope i)*(f (slope i*x)-f x) ≤ f x :=
    Classical.choose_spec (hslow (slope i) (slope i * slope i)) x hx
  obtain ⟨t, ht⟩ := regular_stages f e m hmono hunb
  let r := fun i d => ramp f i (t i) d
  let g := fun d => max (f d) (listMax r d d)
  have fg (d) : f d ≤ g d := Nat.le_max_left ..
  have early (i d) (h : d ≤ (t i).start) : r i d = 0 := by
    have hh := hmono h
    simp [r, ramp, Nat.sub_eq_zero_of_le hh]
  have low (i d) : r i d ≤ g d := by
    by_cases h : i ≤ d
    · exact Nat.le_trans (listMax_ge r d d i h) (Nat.le_max_right ..)
    · rw [early i d (Nat.le_trans (by omega) (ht i).1)]
      exact Nat.zero_le _
  have bound (i d) : r i d ≤ height f i (t i) := Nat.min_le_left ..
  have winner (d) : g d = f d ∨ ∃ i, g d = r i d := by
    by_cases h : listMax r d d ≤ f d
    · exact Or.inl (Nat.max_eq_left h)
    · obtain ⟨i,_,hi⟩ := listMax_attains r d d
      exact Or.inr ⟨i,(Nat.max_eq_right (by omega)).trans hi⟩
  have ab (i) := (ht i).2.2.1
  have bc (i) := (ht i).2.2.2.2.1
  have step (i) := (ht i).2.2.2.2.2.2.1
  have nextW (i) := (ht i).2.2.2.2.2.2.2
  have order {i j : Nat} (h : i ≤ j) : (t i).start ≤ (t j).start := by
    induction j with
    | zero =>
      have he : i = 0 := by omega
      simp [he]
    | succ j ih =>
      by_cases hj : i ≤ j
      · exact Nat.le_trans (ih hj) (Nat.le_trans (ab j) (Nat.le_trans (bc j) (step j)))
      · have he : i = j+1 := by omega
        simp [he]
  have same (i d) (hl : (t i).resume < d) (hr : d < e (t i).resume) : g d = f d := by
    apply Nat.max_eq_left
    apply listMax_upper
    intro j _
    by_cases hj : j ≤ i
    · have hcap := (ht j).2.2.2.2.2.1
      have hres : (t j).resume ≤ (t i).resume := by
        by_cases he : j = i
        · simp [he]
        · exact Nat.le_trans (step j) (Nat.le_trans (order (by omega : j+1 ≤ i))
            (Nat.le_trans (ab i) (bc i)))
      exact Nat.le_trans (bound j d) (Nat.le_trans hcap (hmono (by omega)))
    · have hj' := order (by omega : i+1 ≤ j)
      rw [early j d (Nat.le_trans (Nat.le_of_lt hr) (Nat.le_trans (nextW i) hj'))]
      exact Nat.zero_le _
  have good : AdmissibleZ g := by
    apply (positive_iff_integer g).mp
    apply (admissible_iff_uniform g).mpr
    intro D
    let C := (t D).resume
    refine ⟨e C,?_⟩
    intro c
    obtain ⟨d,hd,hC,a,ha,hp⟩ := Classical.choose_spec (windows C) c
    have hDC : D ≤ C := Nat.le_trans (ht D).1 (Nat.le_trans (ab D) (bc D))
    refine ⟨d,hd,by omega,a,ha,?_⟩
    rw [same D d hC hd]
    exact hp
  have gmono : Nondecreasing g := by
    intro x y hxy
    rcases winner x with h | ⟨i,h⟩
    · rw [h]; exact Nat.le_trans (hmono hxy) (fg y)
    · rw [h]
      apply Nat.le_trans _ (low i y)
      have hd := Nat.mul_le_mul_left (slope i) (Nat.sub_le_sub_right (hmono hxy) (f (t i).start))
      change min _ _ ≤ min _ _
      omega
  have grow : UnboundedRate g := by
    intro B
    obtain ⟨d,hd⟩ := hunb B
    exact ⟨d,Nat.le_trans hd (fg d)⟩
  have slow : SlowlyVarying g := by
    intro q K
    let T := max q K
    let H := listMax (fun i _ => height f i (t i)) 0 T
    obtain ⟨u,hu⟩ := hunb H
    obtain ⟨N,hN⟩ := hslow q K
    refine ⟨max N u,?_⟩
    intro x hx
    have hNx := Nat.le_trans (Nat.le_max_left N u) hx
    have hux := Nat.le_trans (Nat.le_max_right N u) hx
    rcases winner (q*x) with hy | ⟨i,hy⟩
    · rw [hy]
      exact Nat.le_trans (Nat.mul_le_mul_left K (Nat.sub_le_sub_left (fg x) _))
        (Nat.le_trans (hN x hNx) (fg x))
    · by_cases hi : i ≤ T
      · have hc : height f i (t i) ≤ H := listMax_ge (fun j _ => height f j (t j)) 0 T i hi
        have hle := Nat.le_trans (bound i (q*x)) (Nat.le_trans hc
          (Nat.le_trans hu (Nat.le_trans (hmono hux) (fg x))))
        simp [hy, Nat.sub_eq_zero_of_le hle]
      · have hq : q ≤ slope i := by
          have h := Nat.le_max_left q K
          dsimp [T] at hi
          unfold slope
          omega
        have hK : K ≤ slope i := by
          have h := Nat.le_max_right q K
          dsimp [T] at hi
          unfold slope
          omega
        by_cases hbefore : q*x ≤ (t i).start
        · simp [hy, early i _ hbefore]
        · have hspos : 0 < slope i := by unfold slope; omega
          have hmx : m i ≤ x := Nat.le_of_mul_le_mul_left
            (Nat.le_trans (ht i).2.1 (Nat.le_trans (Nat.le_of_not_ge hbefore)
              (Nat.mul_le_mul_right x hq))) hspos
          have hxy : x ≤ slope i*x := by
            simpa using Nat.mul_le_mul_right x (Nat.succ_le_of_lt hspos)
          have hh := ramp_change (slope i) (height f i (t i)) (f (t i).start)
            (f x) (f (slope i*x)) (hmono hxy)
          have hr : r i (q*x) ≤ r i (slope i*x) := by
            have hd := Nat.mul_le_mul_left (slope i) (Nat.sub_le_sub_right
              (hmono (Nat.mul_le_mul_right x hq)) (f (t i).start))
            change min _ _ ≤ min _ _
            omega
          change r i (slope i*x) ≤ r i x + _ at hh
          have hl := low i x
          have hdiff : g (q*x) - g x ≤ slope i * (f (slope i*x)-f x) := by omega
          have hscale := Nat.mul_le_mul_right (slope i * (f (slope i*x)-f x)) hK
          have hbase := mod_spec i x hmx
          rw [Nat.mul_assoc] at hbase
          exact Nat.le_trans (Nat.mul_le_mul_left K hdiff)
            (Nat.le_trans hscale (Nat.le_trans hbase (fg x)))
  refine ⟨g,good,gmono,grow,slow,fg,?_⟩
  intro hO
  obtain ⟨K,N,hKN⟩ := hO
  let i := max K N
  let b := (t i).peak
  let a := (t i).start
  have hNb : N ≤ b := Nat.le_trans (Nat.le_max_right K N) (Nat.le_trans (ht i).1 (ab i))
  have hlarge : 2 * f a < f b := (ht i).2.2.2.1
  have hdouble : f b < 2*(f b-f a) := by omega
  have hi : K ≤ i+1 := Nat.le_trans (Nat.le_max_left K N) (Nat.le_succ _)
  have hmul := Nat.mul_lt_mul_of_pos_left hdouble (Nat.succ_pos i)
  have hs : (i+1)*(2*(f b-f a)) = slope i * (f b-f a) := by
    unfold slope
    rw [← Nat.mul_assoc,Nat.mul_comm (i+1) 2]
  rw [hs] at hmul
  have hpeak : r i b = slope i * (f b-f a) := by simp [r,ramp,height,a,b]
  have h1 := Nat.mul_le_mul_right (f b) hi
  have h2 := low i b
  rw [hpeak] at h2
  have h3 := hKN b hNb
  exact (Nat.not_lt_of_ge (Nat.le_trans h3 h1)) (Nat.lt_of_lt_of_le hmul h2)

/-- Locality in the input profile. This is the clopen-test part of the
topological upper bound on membership in Baire space. -/
theorem certificate_local {f g : Nat → Nat} {D n : Nat}
    (h : ∀ d, D < d → d < n → f d = g d) : certificate f D n = certificate g D n := by
  have transport {s t : Nat → Nat} (he : ∀ d, D < d → d < n → s d = t d)
      (c) (hs : Hit s D n c) : Hit t D n c := by
    obtain ⟨d,hd,hD,a,ha,hp⟩ := hs
    refine ⟨d,hd,hD,a,ha,?_⟩
    rwa [← he d hD hd]
  have iffTrue : certificate f D n = true ↔ certificate g D n = true := by
    rw [certificate_spec,certificate_spec]
    exact ⟨fun hf c => transport h c (hf c),
      fun hg c => transport (fun d hl hr => (h d hl hr).symm) c (hg c)⟩
  cases h1 : certificate f D n <;> cases h2 : certificate g D n <;>
    simp_all

/-- The proposed Formal Conjectures statement, with the atTop frequency
quantifier expanded into its elementary cofinal form for natural numbers. -/
def RecursOnIntegers (f : Nat → Nat) : Prop :=
  ∀ C : Int → Bool, ∃ b : Bool, ∀ N : Nat, ∃ d : Nat,
    N ≤ d ∧ 0 < d ∧ ∃ a : Int, ∀ i : Nat, i < f d →
      C (a + (i : Int) * (d : Int)) = b

theorem integer_statement_exact (f : Nat → Nat) :
    AdmissibleZ f ↔ RecursOnIntegers f := by
  constructor
  · intro h C
    obtain ⟨b,hb⟩ := h C
    refine ⟨b,?_⟩
    intro N
    obtain ⟨d,a,hd,hp⟩ := hb N
    exact ⟨d,by omega,by omega,a,fun i hi => by simpa only [Int.natCast_mul] using hp i hi⟩
  · intro h C
    obtain ⟨b,hb⟩ := h C
    refine ⟨b,?_⟩
    intro N
    obtain ⟨d,hd,_,a,hp⟩ := hb (N+1)
    exact ⟨d,a,by omega,fun i hi => by simpa only [Int.natCast_mul] using hp i hi⟩

def answer (f : Nat → Nat) : Prop := ∀ D, ∃ n, certificate f D n = true

theorem erdos_187_set_answer : answer = RecursOnIntegers :=
  classified_set.trans (funext fun f => propext (integer_statement_exact f))

/-- Exact, small finite checks by reduction in Lean's kernel. -/
example : certificate (fun _ => 2) 0 2 = false := by decide
example : certificate (fun _ => 2) 0 3 = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
example : certificate (fun _ => 3) 0 8 = false := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
example : certificate (fun _ => 3) 0 9 = true := by decide

end Erdos187

#print axioms Erdos187.erdos_187_set_answer
#print axioms Erdos187.integer_iff_certificates
#print axioms Erdos187.positive_iff_integer
#print axioms Erdos187.certificate_local
#print axioms Erdos187.no_maximal_integer_rate
#print axioms Erdos187.no_countable_dominating_family
#print axioms Erdos187.no_maximal_slow_rate
