import ProximityPrize.SubmissionLower.Dues
import ProximityPrize.SubmissionLower.Arc048
import ProximityPrize.SubmissionLower.Arc049
import ProximityPrize.SubmissionLower.Arc050
import ProximityPrize.SubmissionLower.Arc051
import ProximityPrize.SubmissionLower.Arc052
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def nextTry (u : ℕ) := if u=3 then afterThree else afterFour
def lastTry (u v : ℕ) := if u+v=6 then lastSix else if u+v≤7 then lastLow else if u+v=8 then lastMiddle else lastHigh

theorem early {b u : ℕ} (hu : 3≤u) (hv : u≤4) (hb : b≤27) :
    graphI b u (due u) true ∨ Contact.GridCertificate 132029 b u (primary.price u) := by
  interval_cases u
  · by_cases he : b ≤ 13
    · left; interval_cases b <;> decide +kernel
    right
    interval_cases b
    · exact box3_14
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

theorem next_checked (u : ℕ) : (nextTry u).Checked := by
  unfold nextTry
  split
  · exact PassafterThree.valid
  exact PassafterFour.valid
theorem last_checked (u v : ℕ) : (lastTry u v).Checked := by
  unfold lastTry
  split
  · exact PasslastSix.valid
  split
  · exact PasslastLow.valid
  split
  · exact PasslastMiddle.valid
  exact PasslastHigh.valid

theorem six_ok : limits lastSix (fun e i => decide (graphI e i (lastSix.price i) true)) = true := by decide +kernel
theorem low_ok : limits lastLow (fun e i => decide (graphI e i (lastLow.price i) true)) = true := by decide +kernel
theorem middle_ok : limits lastMiddle (fun e i => decide (graphI e i (lastMiddle.price i) true)) = true := by decide +kernel
theorem high_ok : limits lastHigh (fun e i => decide (graphI e i (lastHigh.price i) true)) = true := by decide +kernel

theorem stopped {W : Trial} {b t : ℕ}
    (hl : limits W (fun e i => decide (graphI e i (W.price i) true)) = true)
    (h : possible W b t) : GraphStop b t (W.price t) true :=
  graph_sound (of_decide_eq_true (limits_sound hl h))

theorem last_stop {b t u v : ℕ} (h : possible (lastTry u v) b t) :
    GraphStop b t ((lastTry u v).price t) true := by
  apply stopped _ h
  unfold lastTry
  split
  · exact six_ok
  split
  · exact low_ok
  split
  · exact middle_ok
  · exact high_ok

def retryI (b u : ℕ) :=
  let W := nextTry u
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    due u + 209 + W.price (90-u) < target) &&
  limits W (fun e v =>
    let V := lastTry u v
    decide (graphI e v (W.price v) true ∨
      (V.r≤b+e ∧ V.t≤u+v ∧
       Ahead b u (primary.price u) V.z ∧ Ahead e v (W.price v) V.z ∧
       due u + due v + 209 + V.price (90-u-v) < target ∧
       e≤27 ∧ (v≤4 ∨ primary.price v ≤ due v))))

theorem retry_ok {b u : ℕ} (hg : garden b u) (hu : u ≤ 4) : retryI b u = true := by
  unfold garden at hg
  have hl : 3 ≤ u := by omega
  interval_cases u
  · have ha : 10 ≤ b := by omega
    have hb : b ≤ 13 := by omega
    interval_cases b <;> decide +kernel
  · have ha : 5 ≤ b := by omega
    have hb : b ≤ 16 := by omega
    interval_cases b <;> decide +kernel
end Aster71.Tests
end
