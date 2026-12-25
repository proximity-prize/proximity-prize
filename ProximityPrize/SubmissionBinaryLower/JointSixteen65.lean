import ProximityPrize.SubmissionBinaryLower.JointLayer64
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low4:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594]
def high4:List BF64:=[elt 18433010755362860723,elt 8556972696170984457,elt 11821946058436123297,elt 9987272087023918810,elt 17238781532404800204,elt 17990884516848347489,elt 8837484785089110965,elt 10809624825448730369,elt 1068195326101411974,elt 4451690038215092448,elt 9456366901015734698,elt 18254965420506210029,elt 14757212915094548533,elt 6239528568338144328,elt 11631134180490856360,1]
private theorem row_eq4:row21=plus low4 (shift 6 high4):=by decide +kernel
theorem split4:Ndom=linear emb low4+(linear emb high4)^(2^6):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eq4,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.B6444Field

namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6444Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
/-- In the middle degree interval at height sixteen, the first cut leaves
    space for a second interpolation on the same set of common roots. -/
theorem middleSixteen65 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  (U.natDegree:ℤ)≤18560 ∨ 27000≤(U.natDegree:ℤ) ∨
   4*Mass (A.secondG B) U sites≤3*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,_,bound⟩:=prepareFresh64 A B 4 J e jn en gd ed num sites low4 high4 32768
   (by decide) (linear_degree emb low4 5 (by decide) (by decide +kernel)) B6444Field.split4
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 by_cases small:S.U.natDegree≤18560
 ·left;omega
 right
 by_cases large:27000≤S.U.natDegree
 ·left;omega
 right
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 have hd:(linear emb high4).natDegree=32768:=linear_degree emb high4 15 (by decide) (by decide +kernel)
 let M:=(34034+S.U.natDegree)/3
 have first:=f.splitCut63 hd 1 422 1266 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
 let B0:=(33768+45*S.U.natDegree)/64
 have second:=f.layer64 sep hd (f.witness first) 422 1000 45 64 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
 have pay:=bound B0 second
 unfold B0 at pay
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
