import ProximityPrize.SubmissionLower.LiftCases
import ProximityPrize.SubmissionLower.Arc053
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def outlying (b u : ℕ) :=
  (u=8 ∧ b=25) ∨ (u=9 ∧ 26≤b ∧ b≤27) ∨ (u=11 ∧ 15≤b ∧ b≤17)

instance {b u} : Decidable (outlying b u) := by unfold outlying;infer_instance

def boostPrice (b u : ℕ) :=
  if outlying b u then millionBillion 135 else primary.price u

def test (_ _ : ℕ) : Trial := liftSide

theorem test_ok (b u : ℕ) :
    (test b u).Checked ∧ limits (test b u) (fun e i => decide (graphI e i ((test b u).price i) true)) = true :=
  ⟨PassliftSide.valid,by unfold test;decide +kernel⟩

def boostI (b u : ℕ) :=
  let W := test b u
  decide (boostPrice b u = primary.price u ∨ (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    boostPrice b u + 209 + W.price (90-u) < target))

theorem test_ready {b u : ℕ} (_hg : garden b u) (_hu : 5 ≤ u) : boostI b u = true := by
  by_cases h : outlying b u
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩
    · decide +kernel
    · interval_cases b <;> decide +kernel
    · interval_cases b <;> decide +kernel
  unfold boostI
  exact decide_eq_true (Or.inl (by unfold boostPrice;rw [ite_eq_right h]))

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    narrow b u ∨ Contact.GridCertificate 132029 b u (boostPrice b u) := by
  by_cases hn : narrow b u
  · exact Or.inl hn
  unfold narrow at hn
  unfold garden at hg
  right
  have he : outlying b u := by unfold outlying;omega
  rw [boostPrice,ite_eq_left he]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩
  · exact box8_25
  · interval_cases b
    · exact box9_26
    · exact box9_27
  · interval_cases b
    · exact box11_15
    · exact box11_16
    · exact box11_17

end Aster71.Tests
end
