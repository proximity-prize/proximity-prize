import ProximityPrize.SubmissionLower.Oct86Aux
import ProximityPrize.SubmissionLower.Band78A1_Banks
import ProximityPrize.SubmissionLower.Band78_RectHelper
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option Elab.async false
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.Helper5

section Computable
open _root_.Lower6960 _root_.Research6969
open Lower6960.HelperSource
open Research6969.TransitionArithmetic (value value_eq)
open Research6966.FarSourceArithmetic (Request)
open P1_7 (Bank debit)
open Koala6978.Band78A1.Banks
open Koala6978.RectHelper (virtBank)

inductive HelperTest where
  | twoSlopes | jetBoundary

def HelperTest.slope : HelperTest → ℕ
  | .twoSlopes => 2
  | .jetBoundary => 1

def HelperTest.excess : HelperTest → ℕ
  | .twoSlopes => 0
  | .jetBoundary => 7

def HelperTest.seed : HelperTest → ℕ := fun _ => 1

def helperReserve (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 20
  | ⟨4, _⟩ => 80

def helperU (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 13776
  | ⟨1, _⟩ => 15080
  | ⟨2, _⟩ => 18800
  | ⟨3, _⟩ => 41072
  | ⟨4, _⟩ => 154348

abbrev bankG_455_632_139 (u : ℕ) : P1_7.Bank := ⟨⟨455, 632, 139, u⟩, 2883935272960, 4483689134⟩
theorem bankG_455_632_139_ok (u : ℕ) : P3_7_1.BankOK (bankG_455_632_139 u) := bank_ok_fast 455 632 139 u 2883935272960 4483689134 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_494_687_151 (u : ℕ) : P1_7.Bank := ⟨⟨494, 687, 151, u⟩, 3689470230528, 6250595735⟩
theorem bankG_494_687_151_ok (u : ℕ) : P3_7_1.BankOK (bankG_494_687_151 u) := bank_ok_fast 494 687 151 u 3689470230528 6250595735 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_638_887_195 (u : ℕ) : P1_7.Bank := ⟨⟨638, 887, 195, u⟩, 7930203602944, 17324923694⟩
theorem bankG_638_887_195_ok (u : ℕ) : P3_7_1.BankOK (bankG_638_887_195 u) := bank_ok_fast 638 887 195 u 7930203602944 17324923694 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_1305_1815_399 (u : ℕ) : P1_7.Bank := ⟨⟨1305, 1815, 399, u⟩, 67628013977600, 302261167394⟩
theorem bankG_1305_1815_399_ok (u : ℕ) : P3_7_1.BankOK (bankG_1305_1815_399 u) := bank_ok_fast 1305 1815 399 u 67628013977600 302261167394 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_3645_5069_1114 (u : ℕ) : P1_7.Bank := ⟨⟨3645, 5069, 1114, u⟩, 1469759990005760, 18330609979027⟩
theorem bankG_3645_5069_1114_ok (u : ℕ) : P3_7_1.BankOK (bankG_3645_5069_1114 u) := bank_ok_fast 3645 5069 1114 u 1469759990005760 18330609979027 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => bankG_455_632_139 u
  | ⟨1, _⟩ => bankG_494_687_151 u
  | ⟨2, _⟩ => bankG_638_887_195 u
  | ⟨3, _⟩ => bankG_1305_1815_399 u
  | ⟨4, _⟩ => bankG_3645_5069_1114 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)
theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact bankG_455_632_139_ok u
  · exact bankG_494_687_151_ok u
  · exact bankG_638_887_195_ok u
  · exact bankG_1305_1815_399_ok u
  · exact bankG_3645_5069_1114_ok u

/- Generic lemmas and bank data adapted from gunjoh001, Apache-2.0,
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. -/
theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) := bankAt_ok k (helperU k)
end Computable
end Koala6978.Band78A1.Helper5
