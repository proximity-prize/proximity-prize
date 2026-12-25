import ProximityPrize.SubmissionLower.Arc054
import ProximityPrize.SubmissionLower.Arc055
import ProximityPrize.SubmissionLower.Arc056
import ProximityPrize.SubmissionLower.Arc057
import ProximityPrize.SubmissionLower.Arc058
import ProximityPrize.SubmissionLower.Arc059
import ProximityPrize.SubmissionLower.Arc060
import ProximityPrize.SubmissionLower.Arc061
import ProximityPrize.SubmissionLower.Arc062
import ProximityPrize.SubmissionLower.Arc063
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def narrow (b u : ℕ) :=
  (u=5 ∧ 2≤b ∧ b≤18) ∨ (u=6 ∧ 2≤b ∧ b≤20) ∨
  (u=7 ∧ 3≤b ∧ b≤21) ∨ (u=8 ∧ 3≤b ∧ b≤21) ∨ (u=9 ∧ 16≤b ∧ b≤18)

def boostPrice (b u : ℕ) :=
  if u=9 then millionBillion 116 else
  if u=8 then millionBillion (if b≤5 then 111 else 113) else
  if (u=7 ∧ 13≤b) ∨ (u=6 ∧ 17≤b) then millionBillion 113 else primary.price u

def test (b u : ℕ) : Trial :=
  if u=9 then nine else
  if u=8 ∧ b≤5 then eight else
  if u=8 ∧ b≤12 then highEight else
  if u=6 then six else seven
theorem test_ok (b u : ℕ) :
    (test b u).Checked ∧ limits (test b u) (fun e i => decide (graphI e i ((test b u).price i) true)) = true := by
  unfold test
  split_ifs
  · exact ⟨Pass54.nine_checked,by decide +kernel⟩
  · exact ⟨Pass57.eight_checked,by decide +kernel⟩
  · exact ⟨Pass58.highEight_checked,by decide +kernel⟩
  · exact ⟨Pass56.six_checked,by decide +kernel⟩
  · exact ⟨Pass55.seven_checked,by decide +kernel⟩

def boostI (b u : ℕ) :=
  let W := test b u
  decide (boostPrice b u = primary.price u ∨ (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    boostPrice b u + 194 + W.price (83-u) < target))

theorem test_ready {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) : boostI b u = true := by
  unfold garden at hg
  have hh : u ≤ 9 := by omega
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
  · have hl : 11 ≤ b := by omega
    have hh : b ≤ 20 := by omega
    interval_cases b <;> decide +kernel

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    narrow b u ∨ Contact.GridCertificate 131950 b u (boostPrice b u) := by
  by_cases hn : narrow b u
  · exact Or.inl hn
  right
  unfold narrow at hn
  unfold garden at hg
  have hl : 7 ≤ u := by omega
  have hh : u ≤ 9 := by omega
  interval_cases u
  · have : b = 22 := by omega
    subst b
    exact large7_22
  · have ha : 22 ≤ b := by omega
    have hb : b ≤ 23 := by omega
    interval_cases b
    · exact large8_22
    · exact large8_23
  · have ha : 11 ≤ b := by omega
    have hb : b ≤ 20 := by omega
    interval_cases b
    · exact large9_11
    · exact large9_12
    · exact large9_13
    · exact large9_14
    · exact large9_15
    · omega
    · omega
    · omega
    · exact large9_19
    · exact large9_20
end Aster71.Tests
end
/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]


open Tests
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
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 194) _) h₄)
  obtain ⟨checked,halt⟩ := test_ok H.totalDegree (Raw.index H)
  obtain ⟨hg',hk⟩ := hG.focus q src.seed checked hd
  exact hg'.reject q src.seed (stopped halt (hg'.possible src.seed hk))

theorem focused (ρ : K →+* k) (fam : Family) (hcount : 245500000000000000 = fam.labels.card) :
    ∃ R H, Source ρ fam R E ∧ First fam (fieldJet E ρ fam) R H ∧
      ((narrow H.totalDegree (Raw.index H) ∧ Rich fam (fieldJet E ρ fam) R H (boostPrice H.totalDegree (Raw.index H))) ∨
       crest H.totalDegree (Raw.index H)) := by
  obtain ⟨R,H,src,h,hg⟩ := confined (E:=E) ρ fam hcount
  refine ⟨R,H,src,h,?_⟩
  rcases hg with hg|hg
  · have hr := improve src h hg
    rcases reduce_pairs hg (beyond_four src h hg) with hn|hc
    · exact Or.inl ⟨hn,hr⟩
    exact (grid_reject src hr hc le_rfl (fun _ hz => fam.degree hz)).elim
  exact Or.inr hg
end Aster71.Contact
end
end
