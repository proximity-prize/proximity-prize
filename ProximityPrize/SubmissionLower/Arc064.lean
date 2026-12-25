import ProximityPrize.SubmissionLower.LiftCases
import ProximityPrize.SubmissionLower.Arc053
import ProximityPrize.SubmissionLower.Arc054
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def narrow (b u : ℕ) :=
  (u=5 ∧ 2≤b ∧ b≤18) ∨
  (u=6 ∧ 2≤b ∧ b≤21) ∨
  (u=7 ∧ 3≤b ∧ b≤22) ∨
  (u=8 ∧ 3≤b ∧ b≤24) ∨
  (u=9 ∧ 7≤b ∧ b≤25) ∨
  (u=10 ∧ 16≤b ∧ b≤20)

def boostPrice (b u : ℕ) :=
  if (u=9 ∧ b≤6) ∨ (u=7 ∧ b=23) ∨ (u=10 ∧ b≤15) then millionBillion 104 else primary.price u

def test (_ u : ℕ) : Trial :=
  if u=7 then liftSeven else if u=10 then liftTen else afterNine

theorem test_ok (b u : ℕ) :
    (test b u).Checked ∧ limits (test b u) (fun e i => decide (graphI e i ((test b u).price i) true)) = true := by
  unfold test
  split
  · exact ⟨PassliftSeven.valid,by decide +kernel⟩
  split
  · exact ⟨PassliftTen.valid,by decide +kernel⟩
  exact ⟨PassafterNine.valid,by decide +kernel⟩

def boostI (b u : ℕ) :=
  let W := test b u
  decide (boostPrice b u = primary.price u ∨ (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    boostPrice b u + 197 + W.price (84-u) < target))

theorem test_ready {b u : ℕ} (hg : garden b u) (_hu : 5 ≤ u) : boostI b u = true := by
  by_cases h : (u=9 ∧ b≤6) ∨ (u=7 ∧ b=23) ∨ (u=10 ∧ b≤15)
  · unfold garden at hg
    rcases h with ⟨rfl,hb⟩|⟨rfl,rfl⟩|⟨rfl,hb⟩
    · have : 3≤b := by omega
      interval_cases b <;> decide +kernel
    · decide +kernel
    · have : 13≤b := by omega
      interval_cases b <;> decide +kernel
  unfold boostI
  exact decide_eq_true (Or.inl (by unfold boostPrice;rw [if_neg h]))

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    narrow b u ∨ Contact.GridCertificate 132006 b u (boostPrice b u) := by
  by_cases hn : narrow b u
  · exact Or.inl hn
  unfold narrow at hn
  unfold garden at hg
  right
  have he : (u=9 ∧ 3≤b ∧ b≤6) ∨ (u=7 ∧ b=23) ∨ (u=10 ∧ 13≤b ∧ b≤15) := by omega
  rcases he with ⟨rfl,hl,hh⟩|⟨rfl,rfl⟩|⟨rfl,hl,hh⟩
  · interval_cases b
    · exact box9_3
    · exact box9_4
    · exact box9_5
    · exact box9_6
  · exact box7_23
  · interval_cases b
    · exact box10_13
    · exact box10_14
    · exact box10_15
end Aster71.Tests
end
