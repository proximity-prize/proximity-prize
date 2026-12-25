import ProximityPrize.SubmissionLower.Arc054
import ProximityPrize.SubmissionLower.Arc059
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def narrow (b u : ℕ) :=
  (u=5 ∧ 2≤b ∧ b≤18) ∨ (u=6 ∧ 2≤b ∧ b≤20) ∨ (u=7 ∧ 3≤b ∧ b≤21) ∨ (u=8 ∧ 3≤b ∧ b≤22) ∨ (u=9 ∧ 3≤b ∧ b≤21) ∨ (u=10 ∧ 6≤b ∧ b≤16)

def boostPrice (b u : ℕ) :=
  if (u=7 ∧ b=22) ∨ (u=8 ∧ b=23) ∨ (u=9 ∧ b=22) then millionBillion 175 else primary.price u

def test (_ _ : ℕ) : Trial := highB

theorem test_ok (b u : ℕ) :
    (test b u).Checked ∧ limits (test b u) (fun e i => decide (graphI e i ((test b u).price i) true)) = true :=
  ⟨Pass54.highB_checked, by unfold test; decide +kernel⟩

def boostI (b u : ℕ) :=
  let W := test b u
  decide (boostPrice b u = primary.price u ∨ (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    boostPrice b u + 201 + W.price (85-u) < target))

theorem test_ready {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) : boostI b u = true := by
  unfold garden at hg
  have hh : u ≤ 10 := by omega
  interval_cases u
  · have hl : 2 ≤ b := by omega
    have hh : b ≤ 18 := by omega
    interval_cases b <;> decide +kernel
  · have hl : 2 ≤ b := by omega
    have hh : b ≤ 20 := by omega
    interval_cases b <;> decide +kernel
  · have hl : 3 ≤ b := by omega
    have hh : b ≤ 22 := by omega
    interval_cases b <;> decide +kernel
  · have hl : 3 ≤ b := by omega
    have hh : b ≤ 23 := by omega
    interval_cases b <;> decide +kernel
  · have hl : 3 ≤ b := by omega
    have hh : b ≤ 22 := by omega
    interval_cases b <;> decide +kernel
  · have hl : 6 ≤ b := by omega
    have hh : b ≤ 15 := by omega
    interval_cases b <;> decide +kernel

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    narrow b u ∨ Contact.GridCertificate 131996 b u (boostPrice b u) := by
  by_cases hn : narrow b u
  · exact Or.inl hn
  right
  unfold narrow at hn
  unfold garden at hg
  have hh : u ≤ 9 := by omega
  interval_cases u
  · omega
  · omega
  · have hb : b = 22 := by omega
    subst b; exact large7_22
  · have hb : b = 23 := by omega
    subst b; exact large8_23
  · have hb : b = 22 := by omega
    subst b; exact large9_22
end Aster71.Tests
end

section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {E : Type} [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {fam : Family} {ρ : K →+* k} {R H : Form k}

local notation "jets" => fieldJet E ρ fam
theorem improve (src : Source ρ fam R E)
    (h : First fam jets R H) (hg : garden H.totalDegree (Raw.index H)) :
    Rich fam jets R H (boostPrice H.totalDegree (Raw.index H)) := by
  obtain ⟨q⟩ := src.table
  have he := test_ready hg (beyond_four src h hg)
  unfold boostI at he
  rcases of_decide_eq_true he with he|⟨h₁,h₂,h₃,h₄⟩
  · rw [he]
    exact h.toRich
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := h.toRich.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 201) _) h₄)
  obtain ⟨checked,halt⟩ := test_ok H.totalDegree (Raw.index H)
  obtain ⟨hg',hk⟩ := hG.focus q src.seed checked hd
  exact hg'.reject q src.seed (stopped halt (hg'.possible src.seed hk))
end Aster71.Contact
end
end
