import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def qHu:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2]
def qHt:List BF64:=[elt 0xffcf359ea65baeb3,elt 0x76c0795493fcf409,elt 0xa40ffd4e06ea1aa1,elt 0x8a99eb0c5e3c1eda,elt 0xef3c7477ff8d5acc,elt 0xf9ac7625f5d22961,elt 0x7aa50d96cb27e3b5,elt 0x96038081c41d8f01,elt 0xed2fdfd5301d886,elt 0x3dc79480f1f4a8e0,elt 0x833bc39830cde9aa,elt 0xfd56aa54bc4fdeed,elt 0xcccc26f58f047035,elt 0x5697422ca9b25c48,elt 0xa16a16e9ab0fc7a8,1]
private theorem a7:YKR=plus qHu (shift 6 qHt):=by decide +kernel
theorem split4:Ndom=linear emb qHu+(linear emb qHt)^(2^6):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,a7,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY ucB ubQ ube
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem qHv (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=k3t (C A.eta) B.num B.den
  (U.natDegree:ℤ)<=18560\/27000<=(U.natDegree:ℤ)\/
   4*kz0 (A.secondG B) U sites<=3*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,_,bound⟩:=urb A B 4 J e jn en gd ed num sites qHu qHt 32768
   (by decide) (udv emb qHu 5 (by decide) (by decide +kernel)) ucw.split4
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
 by_cases small:S.U.natDegree<=18560
 ·left;omega
 right
 by_cases large:27000<=S.U.natDegree
 ·left;omega
 right
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 have hd:(linear emb qHt).natDegree=32768:=udv emb qHt 15 (by decide) (by decide +kernel)
 let M:=(34034+S.U.natDegree)/3
 have first:=f.u1E hd 1 422 1266 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
 let B0:=(33768+45*S.U.natDegree)/64
 have second:=f.ujm sep hd (f.witness first) 422 1000 45 64 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
 have pay:=bound B0 second
 unfold B0 at pay
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG
