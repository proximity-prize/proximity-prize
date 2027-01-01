import ProximityPrize.SubmissionLower.SlimDeck19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Contact
open Swell Swell.MarkMove18
/- A grid node i is floor(j * full / den). Only the index j's
   displacement from the consecutive grid and the ordinate are stored. -/
def sg19(x:ℕ):Bundle:=
 let v:=payload19 x
 let full:=Nat.land v 2097151
 let den:=field19 v 21 4095
 let s:=field19 v 33 15
 let t:=Nat.succ (field19 v 37 31)
 let step:=Nat.add s t
 let dm:=Nat.sub (Nat.shiftLeft 1 s) 1
 let ym:=Nat.sub (Nat.shiftLeft 1 t) 1
 let z:=Nat.shiftRight v 42
 header19 x (readLevels19 (fun i=>
  let row:=Nat.shiftRight z (Nat.mul step i)
  let j:=Nat.add (Nat.succ i) (Nat.land row dm)
  (Nat.div (Nat.mul j full) den,field19 row s ym)) (field19 x 311 1023) 0)
end Aster71.Contact
