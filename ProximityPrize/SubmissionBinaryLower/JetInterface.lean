import Mathlib.Tactic
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false

inductive Branch where
  | e
  | d
  | z

def Local (k : Branch) (m b ν L V : ℤ) : Prop :=
  match k with
  | .e => -4 ≤ V ∧ (2 ≤ m → -2 ≤ V) ∧ (m=0 → b=0 → 0 ≤ V) ∧
      (m=0 → 1 ≤ b → b ≤ 2 → -2 ≤ V) ∧
      (m=1 → (b%4=1 → 0 ≤ V) ∧ (b%4=2 → -2 ≤ V) ∧
        (b%4=3 → -2 ≤ V) ∧ (b=0 → 2 ≤ ν → -2 ≤ V) ∧ (b=0 → 4 ≤ ν → 4 ≤ V))
  | .d => -2 ≤ V ∧ (m=0 → b=0 → 0 ≤ V) ∧
      (m=1 → (b%4=0 → 2 ≤ V) ∧ (b%4=1 → 0 ≤ V) ∧ (b%4=3 → 4 ≤ V))
  | .z => V=0 ∧ (m=1 → (0 ≤ L → 2 ≤ L) ∧ (4 ≤ L → 6 ≤ L))

def Price (k : Branch) (Z Y : ℤ) : ℤ :=
  match k with
  | .e => 16*Z+2*Y
  | .d => 8*Z+Y
  | .z => 0

end ProximityPrize.SubmissionBinaryLower.FifthJet
