import ProximityPrize.SubmissionBinaryLower.LightForm54
import ProximityPrize.SubmissionBinaryLower.EvenMiddle52
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
open scoped BigOperators
attribute [local irreducible] Ndom
noncomputable section
namespace Light54

open B6430Wall1R
def Meter (kind:TerminalSiteKind) (n:TerminalPointNumbers) (ρ:ℤ):Prop:=
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let j:=kind.lowAllowance
 let R:=8*n.determinantRoot-4*w+a+n.finalSource
 ∀ O:ℤ,Limits n kind.isNode O →
 R≤24+9*kind.isNode+31*j∨5*R+15*kind.isNode-62*j-31-15*a-20*O≤2*ρ
theorem income {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
 {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
 (data:A.TerminalData B r) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (cut pole:K[X]) {x:L} {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
 {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (c:rootMultiplicity x (cut.map jK)=0) (t:rootMultiplicity x (pole.map jK)=0):
 Meter kind (data.pointNumbers x m) (refund49 D cut pole x):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have av:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 obtain ⟨me,al,_⟩:=atSite.site_values
 rw [me,extended_polynomial_order] at ro
 rw [extended_polynomial_order] at me av
 have rr:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*kind.isNode+
  (8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource):=by
  have det:n.determinant=2*n.determinantRoot:=pr.det_eq
  have sv:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
  rw [ro,sv,det]
  ring
 have jp:0≤kind.lowAllowance:=by cases kind<;>decide
 have ne:0≤kind.isNode:=by cases kind<;>decide
 unfold Meter
 intro a w i v O lim
 have nn:0≤O:=by have z:=lim.1;omega
 have sp:Limits n kind.isNode (O.toNat:ℤ):=by rw [Int.toNat_of_nonneg nn];exact lim
 have h:=valid data bn qn p2 q2 atSite pr sp
 let due:=25+20*(Ndom.map jK).rootMultiplicity x+31*kind.lowAllowance.toNat
 have dueEq:(due:ℤ)=25+20*kind.isNode+31*kind.lowAllowance:=by
  unfold due
  push_cast
  rw [me,Int.toNat_of_nonneg jp]
 have rs:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*kind.isNode+v:=rr
 change v≤24+9*kind.isNode+31*kind.lowAllowance∨5*v+15*kind.isNode-62*kind.lowAllowance-31-15*n.leading-20*O≤_
 by_cases ok:due≤(D.ResY.map jK).rootMultiplicity x
 ·right
  have l:=cash_bound h ok
  rw [av,dueEq,rs,Int.toNat_of_nonneg nn] at l
  apply le_trans _ (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (show cash D x
   ((D.ResY.map jK).rootMultiplicity x) due≤refund49 D cut pole x from by
    unfold refund49
    rw [c,t,al,ite_eq_left (show (0:ℕ)=0∧(0:ℕ)=0 from ⟨rfl,rfl⟩)]
    exact le_trans (le_max_right _ _) (le_max_right _ _))) (show 0≤(2:ℤ) by decide))
  linarith only [l]
 left
 clear * - rs dueEq ok
 omega
def Cost (k r w a e i ρ N O:ℤ):Prop:=
 let R:=8*k-4*w+a+e
 R≤24+9*N+31*i∨5*R+15*N-62*i-31-15*a-20*O≤2*ρ
def ZeroLimit (a w r:ℤ):ℤ:=
 max (max 4 (a+4-4*w)) (max (3*r-2*a+3) (max (4*a-6*w-2*r+2) (3*a-5*w-2*r+1)))
def HighLimit (a w r e:ℤ):ℤ:=max (2*r-w+1+e-a) (1+3*e)
theorem use_cost {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ N O:ℤ}
 (pay:Meter kind n ρ) (ne:kind.isNode≤N) (lim:Limits n kind.isNode (O-N+kind.isNode)):
 Cost n.determinantRoot (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection)
 n.leading n.finalSource kind.lowAllowance ρ N O:=by
 have e:=pay _ lim
 dsimp only [Cost]
 clear * - e ne
 omega
theorem zero {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
 (pr:TerminalPointRows kind n) (pay:Meter kind n ρ)
 (hz:n.secondNumerator=0):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 n.determinantRoot≤n.leading-2*w ∨
 Cost n.determinantRoot r w n.leading n.finalSource kind.lowAllowance ρ 1 (ZeroLimit n.leading w r):=by
 intro w r
 by_cases k:n.determinantRoot≤n.leading-2*w
 ·exact .inl k
 right
 have wh:n.wronskianOrder=2*n.leading-2*w-r:=by
  have p:=pr.polar_eq
  have u:=pr.polar_triangle
  have v:=pr.shift_triangle
  have a:=pr.phi_eq
  have b:=pr.w_eq
  have d:=pr.D_eq
  have f:=pr.second_factor
  have e:=pr.wronskian
  dsimp [w,r] at *
  clear * - k hz p u v a b d f e
  omega
 have ne:kind.isNode≤1:=by cases kind<;>decide
 have l0:0≤kind.isNode:=by cases kind<;>decide
 have jp:kind.lowAllowance≤kind.isNode:=by cases kind<;>decide
 have h:=pr.middle_lower
 have l:=pr.leading_nonneg
 have z:=pr.second_source_simple
 apply use_cost pay ne
 let O:=ZeroLimit n.leading w r
 have lo:4≤O∧n.leading+4-4*w≤O∧3*r-2*n.leading+3≤O ∧
  4*n.leading-6*w-2*r+2≤O∧3*n.leading-5*w-2*r+1≤O:=by
  unfold O ZeroLimit
  omega
 change Limits n kind.isNode (O-1+kind.isNode)
 unfold Limits
 rw [wh]
 clear * - lo l0 ne jp h l z hz
 dsimp only [w,r] at *
 constructor<;>omega
theorem high {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
 (pr:TerminalPointRows kind n) (pay:Meter kind n ρ)
 (pos:0<n.secondNumerator):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 r<w → w=2*n.secondNumerator+n.leading-r →
 Cost n.determinantRoot r w n.leading n.finalSource kind.lowAllowance ρ n.finalSource
  (HighLimit n.leading w r n.finalSource):=by
 intro w r hw he
 have sh:=plainShape52 pr
 have qr:n.wronskianOrder=r:=by
  have cp:n.crossPolynomial<n.secondNumerator:=lt_of_not_ge fun h=>not_le.mpr hw (sh.atFar pos h).2
  rw [pr.wronskian,(sh.cross pos).1 cp]
  exact sh.pay.symm
 have ne:kind.isNode≤n.finalSource:=by
  have t:=pr.originY1
  rw [ite_eq_left pos] at t
  have z:=pr.second_source_simple
  have o:kind.isNode=0∨kind.isNode=1:=by cases kind<;>decide
  rcases o with o|o
  ·omega
  rw [t o,o]
 have l0:0≤kind.isNode:=by cases kind<;>decide
 have jp:kind.lowAllowance≤kind.isNode:=by cases kind<;>decide
 have h:=pr.middle_lower
 have l:=pr.leading_nonneg
 have z:=pr.second_source_simple
 have rn:0≤r:=(sh.basic pos.le).1
 apply use_cost pay ne
 let O:=HighLimit n.leading w r n.finalSource
 have lo:2*r-w+1+n.finalSource-n.leading≤O∧1+3*n.finalSource≤O:=by
  unfold O HighLimit
  omega
 change Limits n kind.isNode (O-n.finalSource+kind.isNode)
 unfold Limits
 rw [qr]
 clear * - lo l0 ne jp h l z hw he rn pos
 dsimp only [w,r] at *
 constructor<;>omega
