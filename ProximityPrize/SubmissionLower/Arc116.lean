import ProximityPrize.SubmissionLower.PayBlock00
import ProximityPrize.SubmissionLower.PayBlock01
import ProximityPrize.SubmissionLower.PayBlock02
import ProximityPrize.SubmissionLower.PayBlock03
import ProximityPrize.SubmissionLower.PayBlock04
import ProximityPrize.SubmissionLower.PayBlock05
import ProximityPrize.SubmissionLower.PayBlock06
import ProximityPrize.SubmissionLower.PayBlock07
import ProximityPrize.SubmissionLower.PayBlock08
import ProximityPrize.SubmissionLower.PayBlock09
import ProximityPrize.SubmissionLower.PayBlock10
import ProximityPrize.SubmissionLower.PayBlock11
import ProximityPrize.SubmissionLower.PayBlock12
import ProximityPrize.SubmissionLower.PayBlock13
import ProximityPrize.SubmissionLower.PayBlock14
import ProximityPrize.SubmissionLower.PayBlock15
import ProximityPrize.SubmissionLower.PayBlock16
import ProximityPrize.SubmissionLower.PayBlock17
import ProximityPrize.SubmissionLower.PayBlock18
import ProximityPrize.SubmissionLower.PayBlock19
import ProximityPrize.SubmissionLower.PayBlock20
import ProximityPrize.SubmissionLower.PayBlock21
import ProximityPrize.SubmissionLower.Arc115
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def pickpay00 : {V : Trial // V.Checked} := ⟨pay00,Passpay00.valid⟩
def pickpay01 : {V : Trial // V.Checked} := ⟨pay01,Passpay01.valid⟩
def pickpay02 : {V : Trial // V.Checked} := ⟨pay02,Passpay02.valid⟩
def pickpay03 : {V : Trial // V.Checked} := ⟨pay03,Passpay03.valid⟩
def pickpay04 : {V : Trial // V.Checked} := ⟨pay04,Passpay04.valid⟩
def pickpay05 : {V : Trial // V.Checked} := ⟨pay05,Passpay05.valid⟩
def pickpay06 : {V : Trial // V.Checked} := ⟨pay06,Passpay06.valid⟩
def pickpay07 : {V : Trial // V.Checked} := ⟨pay07,Passpay07.valid⟩
def pickpay08 : {V : Trial // V.Checked} := ⟨pay08,Passpay08.valid⟩
def pickpay09 : {V : Trial // V.Checked} := ⟨pay09,Passpay09.valid⟩
def pickpay10 : {V : Trial // V.Checked} := ⟨pay10,Passpay10.valid⟩
def pickpay11 : {V : Trial // V.Checked} := ⟨pay11,Passpay11.valid⟩
def pickpay12 : {V : Trial // V.Checked} := ⟨pay12,Passpay12.valid⟩
def pickpay13 : {V : Trial // V.Checked} := ⟨pay13,Passpay13.valid⟩
def pickpay14 : {V : Trial // V.Checked} := ⟨pay14,Passpay14.valid⟩
def pickpay15 : {V : Trial // V.Checked} := ⟨pay15,Passpay15.valid⟩
def pickpay16 : {V : Trial // V.Checked} := ⟨pay16,Passpay16.valid⟩
def pickpay17 : {V : Trial // V.Checked} := ⟨pay17,Passpay17.valid⟩
def pickpay18 : {V : Trial // V.Checked} := ⟨pay18,Passpay18.valid⟩
def pickpay19 : {V : Trial // V.Checked} := ⟨pay19,Passpay19.valid⟩
def pickpay20 : {V : Trial // V.Checked} := ⟨pay20,Passpay20.valid⟩
def pickpay21 : {V : Trial // V.Checked} := ⟨pay21,Passpay21.valid⟩
def pickpay22 : {V : Trial // V.Checked} := ⟨pay22,Passpay22.valid⟩
def pickpay23 : {V : Trial // V.Checked} := ⟨pay23,Passpay23.valid⟩
def pickpay24 : {V : Trial // V.Checked} := ⟨pay24,Passpay24.valid⟩
def pickpay25 : {V : Trial // V.Checked} := ⟨pay25,Passpay25.valid⟩
def pickpay26 : {V : Trial // V.Checked} := ⟨pay26,Passpay26.valid⟩
def pickpay27 : {V : Trial // V.Checked} := ⟨pay27,Passpay27.valid⟩
def pickpay28 : {V : Trial // V.Checked} := ⟨pay28,Passpay28.valid⟩
def pickpay29 : {V : Trial // V.Checked} := ⟨pay29,Passpay29.valid⟩
def pickpay30 : {V : Trial // V.Checked} := ⟨pay30,Passpay30.valid⟩
def pickpay31 : {V : Trial // V.Checked} := ⟨pay31,Passpay31.valid⟩
def pickpay32 : {V : Trial // V.Checked} := ⟨pay32,Passpay32.valid⟩
def pickpay33 : {V : Trial // V.Checked} := ⟨pay33,Passpay33.valid⟩
def pickpay34 : {V : Trial // V.Checked} := ⟨pay34,Passpay34.valid⟩
def pickpay35 : {V : Trial // V.Checked} := ⟨pay35,Passpay35.valid⟩
def pickpay36 : {V : Trial // V.Checked} := ⟨pay36,Passpay36.valid⟩
def pickpay37 : {V : Trial // V.Checked} := ⟨pay37,Passpay37.valid⟩
def pickpay38 : {V : Trial // V.Checked} := ⟨pay38,Passpay38.valid⟩
def pickpay39 : {V : Trial // V.Checked} := ⟨pay39,Passpay39.valid⟩
def picklastOf0 : {V : Trial // goodLast V} := ⟨lastOf0,PasslastOf0.valid,by decide +kernel⟩
def picklastOf1 : {V : Trial // goodLast V} := ⟨lastOf1,PasslastOf1.valid,by decide +kernel⟩
def picklastOf2 : {V : Trial // goodLast V} := ⟨lastOf2,PasslastOf2.valid,by decide +kernel⟩
def picklastOf3 : {V : Trial // goodLast V} := ⟨lastOf3,PasslastOf3.valid,by decide +kernel⟩
def picklastOf4 : {V : Trial // goodLast V} := ⟨lastOf4,PasslastOf4.valid,by decide +kernel⟩
def picklastOf5 : {V : Trial // goodLast V} := ⟨lastOf5,PasslastOf5.valid,by decide +kernel⟩
def picklastOf6 : {V : Trial // goodLast V} := ⟨lastOf6,PasslastOf6.valid,by decide +kernel⟩
def picklastOf7 : {V : Trial // goodLast V} := ⟨lastOf7,PasslastOf7.valid,by decide +kernel⟩
def picklastOf8 : {V : Trial // goodLast V} := ⟨lastOf8,PasslastOf8.valid,by decide +kernel⟩
def day (b u : ℕ) : {V : Trial // V.Checked} :=
  if u=5 then (if b≤6 then pickpay00 else if b≤11 then pickpay01 else if b≤13 then pickpay02 else if b≤18 then pickpay03 else pickpay04) else
  if u=6 then (if b≤3 then pickpay10 else if b≤4 then pickpay11 else if b≤5 then pickpay12 else if b≤6 then pickpay13 else if b≤7 then pickpay14 else if b≤8 then pickpay15 else if b≤9 then pickpay16 else if b≤10 then pickpay17 else if b≤11 then pickpay18 else if b≤12 then pickpay19 else if b≤13 then pickpay20 else if b≤14 then pickpay21 else if b≤15 then pickpay22 else if b≤16 then pickpay23 else if b≤19 then pickpay24 else pickpay25) else
  if u=7 then (if b≤7 then pickpay29 else if b≤14 then pickpay30 else if b≤16 then pickpay31 else if b≤19 then pickpay32 else pickpay33) else
  if u=8 then (if b≤11 then pickpay34 else pickpay35) else
  if u=9 then (if b≤4 then pickpay36 else if b≤12 then pickpay37 else pickpay38) else
  (pickpay39)
def encore (b u : ℕ) : {V : Trial // V.Checked} :=
  if u=5 then (if b≤6 then pickpay00 else if b≤9 then pickpay01 else if b≤10 then pickpay05 else if b≤11 then pickpay06 else if b≤12 then pickpay07 else if b≤13 then pickpay08 else if b≤14 then pickpay09 else if b≤18 then pickpay03 else pickpay04) else
  if u=6 then (if b≤3 then pickpay10 else if b≤4 then pickpay11 else if b≤5 then pickpay12 else if b≤6 then pickpay13 else if b≤7 then pickpay14 else if b≤8 then pickpay26 else if b≤9 then pickpay27 else if b≤10 then pickpay28 else if b≤11 then pickpay18 else if b≤12 then pickpay19 else if b≤13 then pickpay20 else if b≤14 then pickpay21 else if b≤15 then pickpay22 else if b≤16 then pickpay23 else if b≤19 then pickpay24 else pickpay25) else
  if u=7 then (if b≤7 then pickpay29 else if b≤14 then pickpay30 else if b≤16 then pickpay31 else if b≤19 then pickpay32 else pickpay33) else
  if u=8 then (if b≤11 then pickpay34 else pickpay35) else
  if u=9 then (if b≤4 then pickpay36 else if b≤12 then pickpay37 else pickpay38) else
  (pickpay39)
def dusk (extra : Bool) (x y b u : ℕ) : {V : Trial // goodLast V} :=
  if extra ∧ y=5 ∧ u=10 ∧ b=20 then picklastOf0 else
  if y=6 ∧ u=11 ∧ b=15 ∧ x≤9 then picklastOf1 else
  if extra ∧ y=5 ∧ u=10 ∧ b=19 then picklastOf2 else
  if y=6 ∧ u=11 ∧ b=14 ∧ x≤8 then picklastOf3 else
  if u=8 ∨ (y=5 ∧ x=19) then picklastOf4 else
  if b<13 ∧ u≤10 then picklastOf5 else
  if b<13 then picklastOf6 else
  if u=9 then picklastOf7 else picklastOf8

def night (extra : Bool) (b u e v : ℕ) : Trial := (dusk extra b u (b+e) (u+v)).val
def shortI (V : Trial) := limits V (fun e v => decide (v≤12 ∧ e≤broad.limit v)) = true
instance {V} : Decidable (shortI V) := by unfold shortI; infer_instance
def event (b u : ℕ) :=
  middle b u = income b u ∨
    (passesI (encore b u).val (night true b u) b u (income b u) (middle b u) = true ∧
      shortI (encore b u).val)
instance {b u} : Decidable (event b u) := by unfold event; infer_instance
def schedule (b u : ℕ) :=
  passesI (day b u).val (night false b u) b u (middle b u) (primary.price u) = true ∧
  shortI (day b u).val ∧ event b u ∧
  (u=5 → graphI b u (income b u) (decide (b≤14))) ∧
  Below b u (209+b) (90+u) (income b u)
instance {b u : ℕ} : Decidable (schedule b u) := by unfold schedule; infer_instance
theorem priced5 {b : ℕ} (hl : 2 ≤ b) (hu : b ≤ 19) : schedule b 5 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced6 {b : ℕ} (hl : 2 ≤ b) (hu : b ≤ 21) : schedule b 6 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced7 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 23) : schedule b 7 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced8 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 24) : schedule b 8 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced9 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 25) : schedule b 9 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced10 {b : ℕ} (hl : 6 ≤ b) (hu : b ≤ 23) : schedule b 10 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced {b u : ℕ} (hg : narrow b u) : schedule b u := by
  rcases hg with h|h|h|h|h|h <;> obtain ⟨rfl,hl,hu⟩ := h
  · exact priced5 hl hu
  · exact priced6 hl hu
  · exact priced7 hl hu
  · exact priced8 hl hu
  · exact priced9 hl hu
  · exact priced10 hl hu

end Aster71.Tests
end
