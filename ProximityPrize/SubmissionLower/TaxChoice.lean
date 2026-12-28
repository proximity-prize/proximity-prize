import ProximityPrize.SubmissionLower.TaxAdd6
import ProximityPrize.SubmissionLower.TaxAdd5
import ProximityPrize.SubmissionLower.TaxAdd4
import ProximityPrize.SubmissionLower.TaxAdd0
import ProximityPrize.SubmissionLower.TaxAdd1
import ProximityPrize.SubmissionLower.TaxAdd2
import ProximityPrize.SubmissionLower.TaxAdd3
import ProximityPrize.SubmissionLower.TaxPack0
import ProximityPrize.SubmissionLower.TaxPack1
import ProximityPrize.SubmissionLower.TaxPack2
import ProximityPrize.SubmissionLower.TaxPack3
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1982000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

def shortLast : Trial := ⟨1,245,105,0,[]⟩
def cheapLast : LastTax := ⟨shortLast,2,1,taxTest.sound (M:=[]) (N:=[]) (by decide +kernel),by decide +kernel⟩
def direct5 : Third := ⟨finalTax5,173,67,PassfinalTax5.valid,cheapLast,0,by decide +kernel⟩
def direct6 : Third := ⟨finalTax6,173,67,PassfinalTax6.valid,cheapLast,0,by decide +kernel⟩
def direct7 : Third := ⟨finalTax7,184,72,PassfinalTax7.valid,cheapLast,0,by decide +kernel⟩
def direct8 : Third := ⟨finalTax8,168,68,PassfinalTax8.valid,cheapLast,0,by decide +kernel⟩
def direct9 : Third := ⟨finalTax9,180,73,PassfinalTax9.valid,cheapLast,0,by decide +kernel⟩
def direct10 : Third := ⟨finalTax10,159,66,PassfinalTax10.valid,cheapLast,0,by decide +kernel⟩
def direct13 : Third := ⟨finalTax13,169,70,PassfinalTax13.valid,cheapLast,0,by decide +kernel⟩
def direct14 : Third := ⟨finalTax14,169,70,PassfinalTax14.valid,cheapLast,0,by decide +kernel⟩
def direct15 : Third := ⟨finalTax15,170,70,PassfinalTax15.valid,cheapLast,0,by decide +kernel⟩
def direct16 : Third := ⟨finalTax16,180,72,PassfinalTax16.valid,cheapLast,0,by decide +kernel⟩
def direct17 : Third := ⟨finalTax17,169,68,PassfinalTax17.valid,cheapLast,0,by decide +kernel⟩
def direct18 : Third := ⟨finalTax18,172,70,PassfinalTax18.valid,cheapLast,0,by decide +kernel⟩
def direct19 : Third := ⟨finalTax19,170,70,PassfinalTax19.valid,cheapLast,0,by decide +kernel⟩
def direct21 : Third := ⟨finalTax21,174,71,PassfinalTax21.valid,cheapLast,0,by decide +kernel⟩
def direct23 : Third := ⟨finalTax23,173,70,PassfinalTax23.valid,cheapLast,0,by decide +kernel⟩
def direct24 : Third := ⟨finalTax24,178,73,PassfinalTax24.valid,cheapLast,0,by decide +kernel⟩
def direct25 : Third := ⟨finalTax25,178,73,PassfinalTax25.valid,cheapLast,0,by decide +kernel⟩
def direct26 : Third := ⟨finalTax26,175,72,PassfinalTax26.valid,cheapLast,0,by decide +kernel⟩
def direct27 : Third := ⟨finalTax27,171,70,PassfinalTax27.valid,cheapLast,0,by decide +kernel⟩
def direct29 : Third := ⟨finalTax29,165,65,PassfinalTax29.valid,cheapLast,0,by decide +kernel⟩
def direct30 : Third := ⟨finalTax30,162,65,PassfinalTax30.valid,cheapLast,0,by decide +kernel⟩
def direct31 : Third := ⟨finalTax31,169,67,PassfinalTax31.valid,cheapLast,0,by decide +kernel⟩
def direct32 : Third := ⟨finalTax32,161,65,PassfinalTax32.valid,cheapLast,0,by decide +kernel⟩
def direct33 : Third := ⟨finalTax33,157,64,PassfinalTax33.valid,cheapLast,0,by decide +kernel⟩
def direct34 : Third := ⟨finalTax34,168,65,PassfinalTax34.valid,cheapLast,0,by decide +kernel⟩
def direct35 : Third := ⟨finalTax35,165,66,PassfinalTax35.valid,cheapLast,0,by decide +kernel⟩
def direct36 : Third := ⟨finalTax36,162,66,PassfinalTax36.valid,cheapLast,0,by decide +kernel⟩
def direct37 : Third := ⟨finalTax37,176,74,PassfinalTax37.valid,cheapLast,0,by decide +kernel⟩
def direct38 : Third := ⟨finalTax38,173,74,PassfinalTax38.valid,cheapLast,0,by decide +kernel⟩
def direct39 : Third := ⟨finalTax39,167,69,PassfinalTax39.valid,cheapLast,0,by decide +kernel⟩
def direct40 : Third := ⟨finalTax40,162,69,PassfinalTax40.valid,cheapLast,0,by decide +kernel⟩
def direct41 : Third := ⟨finalTax41,160,69,PassfinalTax41.valid,cheapLast,0,by decide +kernel⟩
def direct42 : Third := ⟨finalTax42,159,69,PassfinalTax42.valid,cheapLast,0,by decide +kernel⟩
def direct48 : Third := ⟨finalTax48,220,94,PassfinalTax48.valid,cheapLast,0,by decide +kernel⟩
def direct49 : Third := ⟨finalTax49,220,94,PassfinalTax49.valid,cheapLast,0,by decide +kernel⟩
def direct50 : Third := ⟨finalTax50,216,90,PassfinalTax50.valid,cheapLast,0,by decide +kernel⟩
def direct51 : Third := ⟨finalTax51,216,90,PassfinalTax51.valid,cheapLast,0,by decide +kernel⟩
def direct52 : Third := ⟨finalTax52,228,95,PassfinalTax52.valid,cheapLast,0,by decide +kernel⟩
def direct53 : Third := ⟨finalTax53,230,92,PassfinalTax53.valid,cheapLast,0,by decide +kernel⟩
def direct54 : Third := ⟨finalTax54,222,93,PassfinalTax54.valid,cheapLast,0,by decide +kernel⟩
def taxAt : ℕ → Third
  | 0 => pickfinalTax0
  | 1 => pickfinalTax1
  | 2 => pickfinalTax2
  | 3 => pickfinalTax3
  | 4 => pickfinalTax4
  | 5 => direct5
  | 6 => direct6
  | 7 => direct7
  | 8 => direct8
  | 9 => direct9
  | 10 => direct10
  | 11 => pickfinalTax11
  | 12 => pickfinalTax12
  | 13 => direct13
  | 14 => direct14
  | 15 => direct15
  | 16 => direct16
  | 17 => direct17
  | 18 => direct18
  | 19 => direct19
  | 20 => pickfinalTax20
  | 21 => direct21
  | 22 => pickfinalTax22
  | 23 => direct23
  | 24 => direct24
  | 25 => direct25
  | 26 => direct26
  | 27 => direct27
  | 28 => pickfinalTax28
  | 29 => direct29
  | 30 => direct30
  | 31 => direct31
  | 32 => direct32
  | 33 => direct33
  | 34 => direct34
  | 35 => direct35
  | 36 => direct36
  | 37 => direct37
  | 38 => direct38
  | 39 => direct39
  | 40 => direct40
  | 41 => direct41
  | 42 => direct42
  | 43 => pickfinalTax43
  | 44 => pickfinalTax44
  | 45 => pickfinalTax45
  | 46 => pickfinalTax46
  | 47 => pickfinalTax47
  | 48 => direct48
  | 49 => direct49
  | 50 => direct50
  | 51 => direct51
  | 52 => direct52
  | 53 => direct53
  | 54 => direct54
  | _ => pickfinalTax0

def finalPath (xs : List ℕ) (e v : ℕ) : Third :=
  taxAt (((xs[v-3]?.getD 0)/256^(e-1))%256)

def Funded (b u : ℕ) : Prop :=
  ∃ n, Climb b u n ∧
    ((u=5 ∧ b≤14 ∨ n=income b u) ∧ (u=5 → graphI b u n (decide (b≤14))) ∧
      Below b u (247+b) (106+u) (income b u))

end Aster71.Tests
end
