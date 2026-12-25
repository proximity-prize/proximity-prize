import ProximityPrize.SubmissionBinaryLower.JMass48
import ProximityPrize.SubmissionBinaryLower.TShape60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6444Field
local notation "emb" => (algebraMap BF64 K)
theorem source_at_zero67 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 ord x (ext (planeMap (A.secondG B)))=0 →
 (squarePolarAllowance D x=1 ∨ alphaThreeCredit D x=1) →
 ord x (ext (A.terminalY B))=0:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw[atSite.site_values.2.1,atSite.site_values.2.2]
 intro g0 h
 have hk:kind.isNode=1:=by
  clear * - h
  cases kind <;> norm_num [TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at *
 have hh:=pr.originY1 hk
 change (data.pointNumbers x m).secondNumerator=0 at g0
 rw[g0,if_neg (by decide)] at hh
 exact hh
/-- Even at a deeper level, truncate the two powers at level 9.
The two summands in the locator have distinct top degrees modulo 2048. -/
theorem source_lower9_67 (input:NativeInputs A r) (j:ℕ) (hj:9≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) :
  1024≤yDegree (terminalCoordinates A B r):=by
 let JJ:=J^(2^(j-9))
 let ee:=e^(2^(j-9))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^9):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^9):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^9*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 obtain ⟨S,a,f,dy,_,_⟩:=B6444Jet.prepare A B 9 JJ ee jj ne gd ed num ∅ low9 high9 1024
  (by decide) (linear_degree emb low9 10 (by decide) (by decide +kernel)) split9
 change S.U.natDegree=(alphaY (C A.eta) B.num B.den).natDegree at dy
 have top:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
 have low:1024≤(alphaY (C A.eta) B.num B.den).natDegree:=by omega
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 exact_mod_cast low
/-- Even at a deeper level, truncate the two powers at level 10.
The two summands in the locator have distinct top degrees modulo 4096. -/
theorem source_lower10_67 (input:NativeInputs A r) (j:ℕ) (hj:10≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) :
  2048≤yDegree (terminalCoordinates A B r):=by
 let JJ:=J^(2^(j-10))
 let ee:=e^(2^(j-10))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^10):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^10):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^10*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 obtain ⟨S,a,f,dy,_,_⟩:=B6444Jet.prepare A B 10 JJ ee jj ne gd ed num ∅ low10 high10 512
  (by decide) (linear_degree emb low10 11 (by decide) (by decide +kernel)) split10
 change S.U.natDegree=(alphaY (C A.eta) B.num B.den).natDegree at dy
 have top:S.U.natDegree=max (4096*S.e.natDegree+2048) (4096*a.natDegree):=f.top
 have low:2048≤(alphaY (C A.eta) B.num B.den).natDegree:=by omega
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 exact_mod_cast low
end
end ProximityPrize.SubmissionBinaryLower.T60
