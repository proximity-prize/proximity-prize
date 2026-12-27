-- BillRoute
import ProximityPrize.SubmissionLower.Test963Arc115
import ProximityPrize.SubmissionLower.Test963PayBlock20
import ProximityPrize.SubmissionLower.Test963PayBlock21
import ProximityPrize.SubmissionLower.Test963HingeLayer
import ProximityPrize.SubmissionLower.Test963HingePay
import ProximityPrize.SubmissionLower.Test963HingePool
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def getlastOf0 : {V : Trial // goodLast V} := ⟨lastOf0,PasslastOf0.valid.checked,by decide +kernel⟩
def getlastOf1 : {V : Trial // goodLast V} := ⟨lastOf1,PasslastOf1.valid.checked,by decide +kernel⟩
def getlastOf2 : {V : Trial // goodLast V} := ⟨lastOf2,PasslastOf2.valid.checked,by decide +kernel⟩
def getlastOf3 : {V : Trial // goodLast V} := ⟨lastOf3,PasslastOf3.valid.checked,by decide +kernel⟩
def getlastOf4 : {V : Trial // goodLast V} := ⟨lastOf4,PasslastOf4.valid.checked,by decide +kernel⟩
def getlastOf5 : {V : Trial // goodLast V} := ⟨lastOf5,PasslastOf5.valid.checked,by decide +kernel⟩
def getlastOf6 : {V : Trial // goodLast V} := ⟨lastOf6,PasslastOf6.valid.checked,by decide +kernel⟩
def getlastOf7 : {V : Trial // goodLast V} := ⟨lastOf7,PasslastOf7.valid.checked,by decide +kernel⟩
def getlastOf8 : {V : Trial // goodLast V} := ⟨lastOf8,PasslastOf8.valid.checked,by decide +kernel⟩
def getlastOf9 : {V : Trial // goodLast V} := ⟨lastOf9,PasslastOf9.valid.checked,by decide +kernel⟩
def getlastOf10 : {V : Trial // goodLast V} := ⟨lastOf10,PasslastOf10.valid.checked,by decide +kernel⟩
def getlastOf11 : {V : Trial // goodLast V} := ⟨lastOf11,PasslastOf11.valid.checked,by decide +kernel⟩
def getlastOf12 : {V : Trial // goodLast V} := ⟨lastOf12,PasslastOf12.valid.checked,by decide +kernel⟩
def getlastOf13 : {V : Trial // goodLast V} := ⟨lastOf13,PasslastOf13.valid.checked,by decide +kernel⟩
def nightBy : ℕ → {V : Trial // goodLast V}
  | 0 => getlastOf0
  | 1 => getlastOf1
  | 2 => getlastOf2
  | 3 => getlastOf3
  | 4 => getlastOf4
  | 5 => getlastOf5
  | 6 => getlastOf6
  | 7 => getlastOf7
  | 8 => getlastOf8
  | 9 => getlastOf9
  | 10 => getlastOf10
  | 11 => getlastOf11
  | 12 => getlastOf12
  | _ => getlastOf13

def via (xs : List ℕ) (e v : ℕ) : Trial :=
  (nightBy (((xs[v-3]?.getD 0)/16^(e-1))%16)).val

theorem via_ok (xs : List ℕ) (e v : ℕ) : goodLast (via xs e v) := (nightBy _).property
end Aster71.Tests
end
