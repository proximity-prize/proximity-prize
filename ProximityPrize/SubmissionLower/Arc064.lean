import ProximityPrize.SubmissionLower.LiftCases
import ProximityPrize.SubmissionLower.Arc053
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def boostPrice (b u : ℕ) :=
  if (u=7 ∧ b=23) ∨ (u=10 ∧ b≤15) then millionBillion 104 else primary.price u

def test (_ u : ℕ) : Trial :=
  if u=7 then liftSeven else liftTen

theorem test_ok (b u : ℕ) :
    (test b u).Checked ∧ limits (test b u) (fun e i => decide (graphI e i ((test b u).price i) true)) = true := by
  unfold test
  split
  · exact ⟨PassliftSeven.valid,by decide +kernel⟩
  exact ⟨PassliftTen.valid,by decide +kernel⟩

def boostI (b u : ℕ) :=
  let W := test b u
  decide (boostPrice b u = primary.price u ∨ (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    boostPrice b u + 198 + W.price (85-u) < target))

theorem test_ready {b u : ℕ} (hg : garden b u) (_hu : 5 ≤ u) : boostI b u = true := by
  by_cases h : (u=7 ∧ b=23) ∨ (u=10 ∧ b≤15)
  · unfold garden at hg
    rcases h with ⟨rfl,rfl⟩|⟨rfl,hb⟩
    · decide +kernel
    · have : 13≤b := by omega
      interval_cases b <;> decide +kernel
  unfold boostI
  exact decide_eq_true (Or.inl (by unfold boostPrice;rw [if_neg h]))

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    narrow b u ∨ Contact.GridCertificate 132001 b u (boostPrice b u) := by
  by_cases hn : narrow b u
  · exact Or.inl hn
  unfold narrow at hn
  unfold garden at hg
  right
  have he : (u=7 ∧ b=23) ∨ (u=10 ∧ 13≤b ∧ b≤15) := by omega
  rcases he with ⟨rfl,rfl⟩|⟨rfl,hl,hh⟩
  · exact box7_23
  · interval_cases b
    · exact box10_13
    · exact box10_14
    · exact box10_15
end Aster71.Tests
end
