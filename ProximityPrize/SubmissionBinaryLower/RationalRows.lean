import ProximityPrize.SubmissionBinaryLower.FarkasCore
import Mathlib.Data.Rat.Lemmas
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.RationalRows
open FQ
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable def coord (xs:List ℚ):Nat->ℚ :=
 @List.rec ℚ (fun _=>Nat->ℚ) (fun _=>0)
  (fun x _ ih i => @Nat.casesOn (fun _=>ℚ) i x (fun j=>ih j)) xs
noncomputable def Ct (xs:List ℚ) (e:E) :ℚ :=
 @E.rec (fun _=>ℚ) (coord xs) (fun c=>c) (fun _ _ a b=>a+b)
  (fun _ _ a b=>a-b) (fun c _ a=>c*a) (fun _ c a=>a*c) (fun _ a=>-a) e
noncomputable def iV (xs:List ℚ) (r:R):Prop :=
 @R.casesOn (fun _=>Prop) r (fun a b=>Ct xs a<=Ct xs b)
  (fun a b=>Ct xs a < Ct xs b) (fun a b=>Ct xs a>=Ct xs b)
  (fun a b=>Ct xs a > Ct xs b) (fun a b=>Ct xs a=Ct xs b)
@[reducible] noncomputable def AllQ (xs:List ℚ) (rs:List R):Prop :=
 @List.rec R (fun _=>Prop) True (fun r _ ih=>iV xs r/\ih) rs
end ProximityPrize.SubmissionBinaryLower.RationalRows
