import ProximityPrize.SubmissionBinaryLower.TwoBand69
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.JGrid53

set_option Elab.async false
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def lowPair69 : List BF64 := [elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681]
def highPair69 : List BF64 := [elt 955542819736927190, elt 4208519503648908298, elt 13021120317473202487, elt 9281985181368909573, elt 12352434683252023807, elt 7747691223880749925, elt 16575778242268773647, elt 18064842067500897013, elt 14562687645878116690, elt 9703962476141050970, elt 854866226662789113, elt 3242185458614496027, elt 8483308108332748046, elt 16496163080682504988, elt 7171768176953493829, elt 6853309722230355048, elt 758289552086356379, elt 1]
private theorem rowEqPair69:row21=plus lowPair69 (shift 4 highPair69):=by decide +kernel
theorem splitPair69:Ndom=linear emb lowPair69+(linear emb highPair69)^(2^4):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,rowEqPair69,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
def CutPair69 (heightU denZ m:ℤ) : Prop :=
 let t:=heightU-4*denZ
 t≤64000 ∨ 94000≤t ∨ 100000≤heightU ∨
 (64000≤t ∧ t≤70300 ∧ 48*m≤2097152+24*denZ+17*heightU) ∨
 (70300≤t ∧ t≤94000 ∧ 16*(2*t-131072)≤20*denZ+heightU) ∨
 (70300≤t ∧ t≤94000 ∧ 96*m≤2097152+24*denZ+49*heightU)

theorem joint4Pair69 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^2)) (ed:B.den=e^(2^2))
  (num:2^2*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  CutPair69 U.natDegree B.den.natDegree (Mass (A.secondG B) U sites):=by
 intro U
 obtain ⟨S,a,f,dy,_,dz,bound⟩:=prepareFresh64 A B 2 J e jn en gd ed num sites lowPair69 highPair69 131072
  (by decide) (linear_degree emb lowPair69 3 (by decide) (by decide +kernel)) splitPair69
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=4*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 unfold CutPair69
 dsimp only
 let v:=S.U.natDegree-16*S.e.natDegree
 by_cases lo:v≤64000
 ·left;unfold v at lo;omega
 right
 by_cases hi:94000≤v
 ·left;unfold v at hi;omega
 right
 by_cases big:100000≤S.U.natDegree
 ·left;omega
 right
 let d:=S.e.natDegree
 let c:=d+S.U.natDegree/16
 let k:=c+4*d
 let u:=2*c+2*d
 have hv:S.U.natDegree=16*d+v:=by unfold v d;omega
 have cc:d+max d a.natDegree≤c:=by unfold c d;omega
 have uu:u<v:=by unfold u c;omega
 have ku:k<v:=by unfold k c;omega
 have hu:v+u<131072:=by unfold u c;omega
 have pk:d+d+u≤c+k:=by unfold u k;omega
 by_cases mid:v≤70300
 ·let M:=(d+131072+S.U.natDegree+k)/3
  have cut:=f.twoRows69 (d:=d) rfl hv cc 1 u k 3 M (by decide) (by decide)
    pk uu ku hu (.inl le_rfl) (by unfold M;omega) (by unfold k u;omega)
  have pay:=bound _ (f.witness cut)
  unfold M k c at pay
  left
  unfold d at hv pay
  omega
 right
 by_cases close:2*v≤131072+k
 ·left
  unfold k c at close
  unfold d at hv close
  omega
 right
 let M:=(d+131072+3*S.U.natDegree+k)/6
 have cut:=f.twoRows69 (d:=d) rfl hv cc 3 u k 6 M (by decide) (by decide)
    pk uu ku hu (.inr (by omega)) (by unfold M;omega) (by unfold k u;omega)
 have pay:=bound _ (f.witness cut)
 unfold M k c at pay
 unfold d at hv pay
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
