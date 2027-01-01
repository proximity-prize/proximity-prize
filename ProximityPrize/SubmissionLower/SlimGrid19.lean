import ProximityPrize.SubmissionLower.SlimDeck19
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
namespace Aster71.Contact
open Swell Swell.MarkMove18
/- A grid node i is floor(j * full / den). Only the index j's
   displacement from the consecutive grid and the ordinate are stored. -/
def sg19(x:ℕ):Bundle:=
 let b:=slim19 x
 let n:=(x >>> 311)%1024
 let h:=323+70*((x >>> 321)%2)+71*((x >>> 322)%2)
 let v:=x >>> h
 let full:=v%2097152
 let den:=(v >>> 21)%4096
 let s:=(v >>> 33)%16
 let t:=(v >>> 37)%32+1
 let z:=v >>> 42
 ⟨b.v,⟨b.o.cap,b.o.z,(List.range n).map (fun i=>
  let row:=z >>> ((s+t)*i)
  let j:=i+1+row%(1 <<< s)
  (j*full/den,(row >>> s)%(1 <<< t)))⟩⟩
end Aster71.Contact
