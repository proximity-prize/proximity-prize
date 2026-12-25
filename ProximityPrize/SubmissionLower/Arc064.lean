import ProximityPrize.SubmissionLower.Arc053
import ProximityPrize.SubmissionLower.Arc054
import ProximityPrize.SubmissionLower.Arc055
import ProximityPrize.SubmissionLower.Arc056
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
  (u=9 ∧ 7≤b ∧ b≤24) ∨
  (u=10 ∧ 15≤b ∧ b≤18)

def boostPrice (b u : ℕ) :=
  if u=9 ∧ b≤6 then millionBillion 104 else primary.price u

def test (_ _ : ℕ) : Trial := afterNine

theorem test_ok (b u : ℕ) :
    (test b u).Checked ∧ limits (test b u) (fun e i => decide (graphI e i ((test b u).price i) true)) = true := by
  unfold test
  exact ⟨PassafterNine.valid,by decide +kernel⟩

def boostI (b u : ℕ) :=
  let W := test b u
  decide (boostPrice b u = primary.price u ∨ (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    boostPrice b u + 206 + W.price (88-u) < target))

theorem test_ready {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) : boostI b u = true := by
  by_cases h : u=9 ∧ b≤6
  · obtain ⟨rfl,hb⟩ := h
    have : 3≤b := by unfold garden at hg;omega
    interval_cases b <;> decide +kernel
  unfold boostI
  exact decide_eq_true (Or.inl (by unfold boostPrice;rw [if_neg h]))

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    narrow b u ∨ Contact.GridCertificate 132005 b u (boostPrice b u) := by
  by_cases hn : narrow b u
  · exact Or.inl hn
  unfold narrow at hn
  unfold garden at hg
  have he : u = 9 := by omega
  subst u
  have hl : 3≤b := by omega
  have hh : b≤6 := by omega
  right
  interval_cases b
  · exact box9_3
  · exact box9_4
  · exact box9_5
  · exact box9_6
end Aster71.Tests
end
