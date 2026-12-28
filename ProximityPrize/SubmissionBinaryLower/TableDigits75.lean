set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
/-- Read one group of base-91 digits. Values 0 through 90 use ASCII 35 through
126 with the hyphen omitted. The input groups are in most significant order. -/
def accDigits75 (cs:List UInt8) (x:Nat):Nat :=
 match cs with
 | []=>x
 | c::tail=>
  let v:=c.toNat
  accDigits75 tail (x*91+(v-35-(bif Nat.ble 46 v then 1 else 0)))
/-- Natural number represented by a concatenation of base-91 digit groups. -/
def n75 (cs:List String):Nat:=cs.foldl (fun x s=>accDigits75 s.toByteArray.data.toList x) 0
end ProximityPrize.SubmissionBinaryLower
