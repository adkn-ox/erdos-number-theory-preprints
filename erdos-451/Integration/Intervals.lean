import Integration.Limit

/-! Erdős 451. Uniform bounds on gaps and lower bounds on the number of hits,
including intervals beginning before the threshold 2k. -/

namespace Erdos451
open Real Filter Finset

/-- A common gap length for *all* translates at each sufficiently large k. -/
theorem uniform_gaps (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ D : ℕ, 0 < D ∧ (D:ℝ) < exp (ε * (k:ℝ)) ∧
      ∀ x : ℕ, ∃ n : ℕ, x < n ∧ n ≤ x + D ∧ Admissible k n :=
  eventually_atTop.2 (gaps_of_gcd gcd_bound ε hε)

/-- Count admissible endpoints in the half-open interval (x, x+N]. -/
def hitCount (k x N : ℕ) : ℕ :=
  ((Ioc x (x+N)).filter (Admissible k)).card

lemma count_of_gaps {k D : ℕ}
    (hit : ∀ x : ℕ, ∃ n : ℕ, x < n ∧ n ≤ x + D ∧ Admissible k n)
    (x N : ℕ) : N / D ≤ hitCount k x N := by
  choose f hl hu ha using hit
  let g (i : ℕ) := f (x+i*D)
  have mono {i j : ℕ} (h : i < j) : g i < g j := by
    have le := Nat.mul_le_mul_right D (show i+1 ≤ j from h)
    rw [add_mul,one_mul] at le
    exact lt_of_le_of_lt ((hu _).trans (show x+i*D+D ≤ x+j*D by omega)) (hl _)
  unfold hitCount
  rw [← card_range (N / D)]
  apply card_le_card_of_injOn g
  · intro i hi
    have hi' : i+1 ≤ N / D := mem_range.mp hi
    have le := (Nat.mul_le_mul_right D hi').trans (Nat.div_mul_le_self N D)
    rw [add_mul,one_mul] at le
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.le_add_right _ _) (hl _),
      (hu _).trans (show x+i*D+D ≤ x+N by omega)⟩,ha _⟩
  · intro i _ j _ he
    rcases lt_trichotomy i j with h|h|h
    · exact ((mono h).ne he).elim
    · exact h
    · exact ((mono h).ne he.symm).elim

/-- Above any fixed exponential length, the proportion of hits is larger than
any fixed exponentially decaying fraction. Both exponents can be arbitrarily
small, and the threshold does not depend on the starting point or length. -/
theorem uniform_count (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ x N : ℕ, exp (α * k) ≤ (N:ℝ) →
      (N:ℝ) / exp (δ * k) < (hitCount k x N : ℝ) := by
  let η := min α (δ/2)
  have hp : 0 < η := lt_min hα (by positivity)
  have he := tendsto_natCast_atTop_atTop.const_mul_atTop hp
  filter_upwards [uniform_gaps η hp,he.eventually_ge_atTop 1] with k hg hlarge
  obtain ⟨D,hd,hD,hit⟩ := hg
  intro x N hn
  have hk : (0:ℝ) ≤ k := by positivity
  have hDN : D ≤ N := by
    have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left α (δ/2)) hk)
    exact_mod_cast hD.le.trans (h.trans hn)
  have hD' : 2 * (D:ℝ) ≤ exp (δ * k) := by
    have h₂ : 2 ≤ exp (η * k) := by linarith [add_one_le_exp (η * k)]
    calc
      _ ≤ exp (η * k) * exp (η * k) :=
        mul_le_mul h₂ hD.le (by positivity) (exp_pos _).le
      _ = exp ((η + η) * k) := by rw [← exp_add,add_mul]
      _ ≤ exp (δ * k) := exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by have : η ≤ δ/2 := min_le_right _ _; linarith) hk)
  have m := Nat.div_pos hDN hd
  have hN : N < (N/D) * (2*D) := by
    have h := Nat.mul_le_mul_right D (show 1 ≤ N / D from m)
    rw [one_mul] at h
    rw [show N/D * (2*D) = N/D * D + N/D * D by ring]
    exact lt_of_lt_of_le (Nat.lt_div_mul_add hd) (Nat.add_le_add_left h _)
  rw [div_lt_iff₀ (exp_pos _)]
  have hN' : (N:ℝ) < ((N/D:ℕ):ℝ) * (2*(D:ℝ)) := by exact_mod_cast hN
  exact hN'.trans_le (mul_le_mul (Nat.cast_le.mpr (count_of_gaps hit x N)) hD'
    (by positivity) (by positivity))

end Erdos451
