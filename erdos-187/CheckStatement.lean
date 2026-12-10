import Erdos187

/- Independent statement check for the set-valued reading of Erdős #187.
   The target uses a finite index for the progression and expands frequent
   occurrence at infinity into the standard cofinality quantifier on Nat. -/
namespace Erdos187Review

def HasAP (C : Int → Bool) (b : Bool) (d k : Nat) : Prop :=
  ∃ a : Int, ∀ j : Fin k, C (a + (j.val : Int) * (d : Int)) = b

def Works (f : Nat → Nat) : Prop :=
  ∀ C : Int → Bool, ∃ b : Bool, ∀ lower : Nat, ∃ d : Nat,
    lower ≤ d ∧ 0 < d ∧ HasAP C b d (f d)

theorem exact_set :
    (fun f : Nat → Nat => ∀ D, ∃ n, Erdos187.certificate f D n = true) = Works := by
  funext f
  apply propext
  change Erdos187.answer f ↔ Works f
  rw [Erdos187.erdos_187_set_answer]
  constructor
  · intro h C
    obtain ⟨b,hb⟩ := h C
    refine ⟨b,?_⟩
    intro N
    obtain ⟨d,hN,hd,a,ha⟩ := hb N
    exact ⟨d,hN,hd,a,fun j => ha j.val j.isLt⟩
  · intro h C
    obtain ⟨b,hb⟩ := h C
    refine ⟨b,?_⟩
    intro N
    obtain ⟨d,hN,hd,a,ha⟩ := hb N
    exact ⟨d,hN,hd,a,fun i hi => ha ⟨i,hi⟩⟩

end Erdos187Review

#print axioms Erdos187Review.exact_set
