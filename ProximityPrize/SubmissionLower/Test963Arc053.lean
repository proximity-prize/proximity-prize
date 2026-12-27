import ProximityPrize.SubmissionLower.Test963Dues
import ProximityPrize.SubmissionLower.Test963Arc048
import ProximityPrize.SubmissionLower.Test963Arc049
import ProximityPrize.SubmissionLower.Test963Arc050
import ProximityPrize.SubmissionLower.Test963Arc051
import ProximityPrize.SubmissionLower.Test963Arc052
import ProximityPrize.SubmissionLower.Test963LiftCases

set_option autoImplicit false

section Arc053
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def nextTry (b u : ℕ) :=
  if u=3 then afterThree else if b≤6 then afterShort else if b=7 then afterMiddle else afterFour
def lastTry (b u v : ℕ) :=
  if u=3 ∧ v=3 then lastSix else
  if u=4 ∧ b=7 ∧ v=4 then lastRise else
  if u=4 ∧ 8≤b ∧ v=4 then lastEven else
  if (u=4 ∧ b≤6 ∧ v=4) ∨ (u=3 ∧ v=5) then lastMiddle else
  if (u=4 ∧ v=3) ∨ (u=3 ∧ v=4) then lastLow else lastHigh

theorem early {b u : ℕ} (hu : 3≤u) (hv : u≤4) (hb : b≤30) :
    graphI b u (due u) true ∨ Contact.GridCertificate 132042 b u (primary.price u) := by
  interval_cases u
  · by_cases he : b ≤ 14
    · left; interval_cases b <;> decide +kernel
    right
    interval_cases b
    · exact box3_15
    · exact box3_16
    · exact box3_17
    · exact box3_18
    · exact box3_19
    · exact box3_20
    · exact box3_21
    · exact box3_22
    · exact box3_23
    · exact box3_24
    · exact box3_25
    · exact box3_26
    · exact box3_27
    · exact box3_28
    · exact box3_29
    · exact box3_30
  · by_cases he : b ≤ 16
    · left; interval_cases b <;> decide +kernel
    right
    interval_cases b
    · exact box4_17
    · exact box4_18
    · exact box4_19
    · exact box4_20
    · exact box4_21
    · exact box4_22
    · exact box4_23
    · exact box4_24
    · exact box4_25
    · exact box4_26
    · exact box4_27
    · exact box4_28
    · exact box4_29
    · exact box4_30

theorem next_checked (b u : ℕ) : (nextTry b u).Checked := by
  unfold nextTry
  split_ifs
  · exact PassafterThree.valid
  · exact PassafterShort.valid
  · exact PassafterMiddle.valid
  · exact PassafterFour.valid
theorem last_checked (b u v : ℕ) : (lastTry b u v).Checked := by
  unfold lastTry
  split_ifs
  · exact PasslastSix.valid
  · exact PasslastRise.valid
  · exact PasslastEven.valid
  · exact PasslastMiddle.valid
  · exact PasslastLow.valid
  · exact PasslastHigh.valid

theorem lastSix_ok : limits lastSix (fun e i => decide (graphI e i (lastSix.price i) true)) = true := by decide +kernel
theorem lastRise_ok : limits lastRise (fun e i => decide (graphI e i (lastRise.price i) true)) = true := by decide +kernel
theorem lastEven_ok : limits lastEven (fun e i => decide (graphI e i (lastEven.price i) true)) = true := by decide +kernel
theorem lastMiddle_ok : limits lastMiddle (fun e i => decide (graphI e i (lastMiddle.price i) true)) = true := by decide +kernel
theorem lastLow_ok : limits lastLow (fun e i => decide (graphI e i (lastLow.price i) true)) = true := by decide +kernel
theorem lastHigh_ok : limits lastHigh (fun e i => decide (graphI e i (lastHigh.price i) true)) = true := by decide +kernel

theorem stopped {W : Trial} {b t : ℕ}
    (hl : limits W (fun e i => decide (graphI e i (W.price i) true)) = true)
    (h : possible W b t) : GraphStop b t (W.price t) true :=
  graph_sound (of_decide_eq_true (limits_sound hl h))

theorem last_stop {a b t u v : ℕ} (h : possible (lastTry a u v) b t) :
    GraphStop b t ((lastTry a u v).price t) true := by
  apply stopped _ h
  unfold lastTry
  split_ifs
  · exact lastSix_ok
  · exact lastRise_ok
  · exact lastEven_ok
  · exact lastMiddle_ok
  · exact lastLow_ok
  · exact lastHigh_ok

def retryI (b u : ℕ) :=
  let W := nextTry b u
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    firstDue b u + 220 + W.price (95-u) < target) &&
  limits W (fun e v =>
    let V := lastTry b u v
    decide (graphI e v (W.price v) true ∨
      (V.r≤b+e ∧ V.t≤u+v ∧
       Ahead b u (primary.price u) V.z ∧ Ahead e v (W.price v) V.z ∧
       firstDue b u + due v + 220 + V.price (95-u-v) < target ∧
       e≤30 ∧ (v≤4 ∨ primary.price v ≤ due v))))

theorem retry_ok {b u : ℕ} (hg : garden b u) (hu : u ≤ 4) : retryI b u = true := by
  unfold garden at hg
  have hl : 3 ≤ u := by omega
  interval_cases u
  · have ha : 10 ≤ b := by omega
    have hb : b ≤ 14 := by omega
    interval_cases b <;> decide +kernel
  · have ha : 5 ≤ b := by omega
    have hb : b ≤ 16 := by omega
    interval_cases b <;> decide +kernel
end Aster71.Tests
end
end Arc053

section Arc064
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def outlying (b u : ℕ) :=
  (u=11 ∧ 15≤b ∧ b≤17)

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
    boostPrice b u + 220 + W.price (95-u) < target))

theorem test_ready {b u : ℕ} (_hg : garden b u) (_hu : 5 ≤ u) : boostI b u = true := by
  by_cases h : outlying b u
  · obtain ⟨rfl,hl,hh⟩ := h
    interval_cases b <;> decide +kernel
  unfold boostI
  exact decide_eq_true (Or.inl (by unfold boostPrice;rw [ite_eq_right h]))

def wideGarden (b u : ℕ) :=
  narrow b u ∨
  (u=7 ∧ b=24) ∨ (u=8 ∧ 25≤b ∧ b≤26) ∨ (u=9 ∧ 26≤b ∧ b≤28) ∨
  (u=10 ∧ (b=4 ∨ b=5 ∨ 24≤b ∧ b≤26)) ∨
  (u=11 ∧ (7≤b ∧ b≤14 ∨ 18≤b ∧ b≤21)) ∨ (u=12 ∧ 14≤b ∧ b≤15)

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    wideGarden b u ∨ Contact.GridCertificate 132042 b u (boostPrice b u) := by
  by_cases hn : wideGarden b u
  · exact Or.inl hn
  unfold wideGarden narrow at hn
  unfold garden at hg
  right
  have he : outlying b u := by
    unfold outlying
    rcases hg with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩ <;>
      norm_num at hn ⊢ <;> omega
  rw [boostPrice,ite_eq_left he]
  obtain ⟨rfl,hl,hh⟩ := he
  interval_cases b
  · exact box11_15
  · exact box11_16
  · exact box11_17

end Aster71.Tests
end
end Arc064
