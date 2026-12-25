import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalResultantOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSourceOrders6407
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.v 1) (.sub (.v 2) (.v 3))) (.v 0)
private noncomputable def fr1:FQ.R:=.eq (.v 0) (.sub (.add (.v 1) (.v 2)) (.v 3))
private noncomputable def fr2:FQ.R:=.lt (.v 0) (.add (.v 1) (.sub (.v 2) (.v 3)))
private noncomputable def fr3:FQ.R:=.lt (.add (.v 3) (.mul 4 (.sub (.v 0) (.v 1)))) (.v 2)
private noncomputable def fr4:FQ.R:=.eq (.v 4) (.add (.add (.add (.v 5) (.mul 3 (.v 6))) (.v 3)) (.mul 4 (.sub (.v 0) (.v 1))))
private noncomputable def fr5:FQ.R:=.eq (.v 4) (.add (.add (.v 5) (.mul 3 (.v 6))) (.v 2))
private noncomputable def fr6:FQ.R:=.lt (.v 2) (.add (.v 3) (.mul 4 (.sub (.v 0) (.v 1))))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr2,fr1],[1,(-1)]⟩]
private theorem frk0:FQ.allOk 4 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr3,fr4,fr5],[1,1,(-1)]⟩,⟨[fr6,fr4,fr5],[1,(-1),1]⟩]
private theorem frk1:FQ.allOk 7 frc1=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false

set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
section
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
inductive TerminalSiteKind
 | exterior | high | exception | three | one | zero
def TerminalSiteKind.isNode:TerminalSiteKind→ℤ
 | .exterior=> 0
 | _=> 1
def TerminalSiteKind.lowAllowance:TerminalSiteKind→ℤ
 | .one | .zero=> 1
 | _=> 0
def TerminalSiteKind.threeCredit:TerminalSiteKind→ℤ
 | .three=> 1
 | _=> 0
inductive TerminalSiteAt (D:KerD45Data) (x:L):TerminalSiteKind→Prop
 | exterior (away: ¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):TerminalSiteAt D x .exterior
 | high (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (two:D.k i=2)
   (regular: ¬terminalExceptional D i):TerminalSiteAt D x .high
 | exception (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (exc:terminalExceptional D i):
   TerminalSiteAt D x .exception
 | three (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (three:D.k i=3):TerminalSiteAt D x .three
 | one (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (one:D.k i=1):TerminalSiteAt D x .one
 | zero (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (zero:D.k i=0):TerminalSiteAt D x .zero
theorem exists_terminalSiteAt (D:KerD45Data) (cap: ∀ j,D.k j≤3) (site:L):
  ∃ kind,TerminalSiteAt D site kind:=by
 by_cases n: ∃ j:I,site=jK (BinaryIRSProfile.domain j)
 ·obtain ⟨j,jx⟩:=n
  have a:=cap j
  have kinds:D.k j=0∨D.k j=1∨D.k j=2∨D.k j=3:=by omega
  rcases kinds with k|k|k|k
  ·exact ⟨.zero,.zero j jx k⟩
  ·exact ⟨.one,.one j jx k⟩
  ·by_cases ex:terminalExceptional D j
   ·exact ⟨.exception,.exception j jx ex⟩
   ·exact ⟨.high,.high j jx k ex⟩
  ·exact ⟨.three,.three j jx k⟩
 ·exact ⟨.exterior,.exterior n⟩
theorem terminal_allowance_at {D:KerD45Data} {j:I} {x:L}
  (jx:x=jK (BinaryIRSProfile.domain j)):
  squarePolarAllowance D x=(if D.k j<2 then 1 else 0):=by
 unfold squarePolarAllowance
 have e:x∈squarePolarLowNodes D↔D.k j<2:=by
  constructor
  ·intro hit
   obtain ⟨i,im,ix⟩:=Finset.mem_map.mp hit
   have ix':jK (BinaryIRSProfile.domain i)=x:=ix
   rw[jx] at ix'
   have ij:=BinaryIRSProfile.domain.injective ((jK).injective ix')
   subst i
   exact (Finset.mem_filter.mp im).2
  ·intro l
   exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩,jx.symm⟩
 simp only[e]
theorem TerminalSiteAt.site_values {D:KerD45Data} {x:L} {kind:TerminalSiteKind}
  (site:TerminalSiteAt D x kind):
  ord x (ext (planeMap Ndom))=kind.isNode ∧
  squarePolarAllowance D x=kind.lowAllowance∧alphaThreeCredit D x=kind.threeCredit:=by
 cases site with
 | exterior n=>
  have i0:squarePolarAllowance D x=0:=by
   unfold squarePolarAllowance
   apply if_neg
   intro h
   obtain ⟨j,_,hj⟩:=Finset.mem_map.mp h
   exact n ⟨j,hj.symm⟩
  exact ⟨square_polar_order_locator_exterior x n,i0,alphaThreeCredit_exterior D x n⟩
 | high j jx n h=>
  exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw[terminal_allowance_at jx,n];decide,
   by rw[alphaThreeCredit_at D j x jx,n];decide⟩
 | exception j jx h=>
  exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw[terminal_allowance_at jx,h.1];decide,
   by rw[alphaThreeCredit_at D j x jx,h.1];decide⟩
 | three j jx n=>
  exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw[terminal_allowance_at jx,n];decide,
   by rw[alphaThreeCredit_at D j x jx,n];decide⟩
 | one j jx n=>
  exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw[terminal_allowance_at jx,n];decide,
   by rw[alphaThreeCredit_at D j x jx,n];decide⟩
 | zero j jx n=>
  exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw[terminal_allowance_at jx,n];decide,
   by rw[alphaThreeCredit_at D j x jx,n];decide⟩
structure TerminalPointNumbers where
 leading:ℤ
 middle:ℤ
 firstCoefficient:ℤ
 firstNumerator:ℤ
 secondNumerator:ℤ
 initialSource:ℤ
 finalSource:ℤ
 effectivePole:ℤ
 determinant:ℤ
 crossOrder:ℤ
 shiftedLoss:ℤ
 firstDirection:ℤ
 wronskianOrder:ℤ
 secondCoefficient:ℤ
 crossPolynomial:ℤ
 secondDenominator:ℤ
 firstDenominator:ℤ
 determinantRoot:ℤ
 polarOrder:ℤ
 shiftedRoot:ℤ
 firstCompanion:ℤ
 terminalDenominator:ℤ
 terminalVOrder:ℤ
 resultantDirection:ℤ
namespace TerminalPointNumbers
def halfPole (n:TerminalPointNumbers):ℤ:=(n.effectivePole+1)/2
def middlePayment (n:TerminalPointNumbers) (allowance:ℤ):ℤ:=
 (max 0 (n.wronskianOrder-n.halfPole-n.middle-allowance)+1)/2
def signedCost (n:TerminalPointNumbers):ℤ:=n.shiftedLoss-n.determinant
end TerminalPointNumbers
namespace TerminalPointNumbers
def logSecond (n:TerminalPointNumbers):ℤ:=n.secondNumerator+n.firstDenominator-n.crossPolynomial
end TerminalPointNumbers
structure TerminalPointRows (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop where
 leading_nonneg:0≤ n.leading
 middle_lower: -kind.lowAllowance≤ n.middle
 source_lower: -kind.lowAllowance≤ n.firstCoefficient
 first_numerator_nonneg:0≤ n.firstNumerator
 second_numerator_nonneg:0≤ n.secondNumerator
 first_denominator_nonneg:0≤ n.firstDenominator
 second_denominator_nonneg:0≤ n.secondDenominator
 cross_nonneg:0≤ n.crossOrder
 cross_polynomial_nonneg:0≤ n.crossPolynomial
 effective_pole_nonneg:0≤ n.effectivePole
 effective_pole_cap:n.effectivePole≤2*n.wronskianOrder
 first_source_simple:n.initialSource=0∨n.initialSource=1
 second_source_simple:n.finalSource=0∨n.finalSource=1
 first_factor:n.leading+n.middle=2*n.firstCoefficient+n.initialSource
 second_factor:n.firstCoefficient=2*n.secondCoefficient+n.finalSource
 wronskian:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator
 determinant_lower:2*n.halfPole-2*kind.lowAllowance≤ n.determinant
 shift_cap:n.shiftedLoss≤ max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance
 polar_exact:n.halfPole> n.wronskianOrder-n.effectivePole →
  n.wronskianOrder-n.effectivePole-kind.lowAllowance-n.leading=2*n.firstDirection
 middle_plane:n.firstNumerator-kind.lowAllowance-n.firstDirection-
  n.middlePayment kind.lowAllowance≤ n.crossOrder
 cross_formula:n.crossOrder=n.secondCoefficient+2*n.crossPolynomial
 cross_low:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)≤ n.crossPolynomial
 cross_upper_first:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)≤ n.firstNumerator+n.secondDenominator
 cross_upper_second:min n.crossPolynomial (n.firstNumerator+n.secondDenominator)≤ n.secondNumerator+n.firstDenominator
 w_eq:n.firstCompanion=n.shiftedRoot-n.firstCoefficient-n.firstNumerator
 phi_eq:n.firstCompanion=n.crossPolynomial+(n.firstDirection-n.secondNumerator)
 det_eq:n.determinant=2*n.determinantRoot
 polar_eq:n.polarOrder=n.leading+2*n.firstDirection
 polar_triangle:min n.determinantRoot n.shiftedRoot≤ n.polarOrder
 root_triangle:min n.polarOrder n.shiftedRoot≤ n.determinantRoot
 shift_triangle:min n.determinantRoot n.polarOrder≤ n.shiftedRoot
 loss:n.shiftedLoss=-(n.firstCoefficient+2*n.firstCompanion)
 D_eq:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial
 V_eq:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator
 S_eq:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator
 coprime_second:n.secondNumerator=0∨n.secondDenominator=0
 originY:kind.isNode=1→n.initialSource=(if 0< n.firstNumerator then 1 else 0)
 originY1:kind.isNode=1→n.finalSource=(if 0< n.secondNumerator then 1 else 0)
 exteriorY1:kind.isNode=0→0< n.secondNumerator→n.finalSource=0
 quartic_limit: -(max (n.leading+3*kind.lowAllowance)
  (max (4*n.effectivePole+4*kind.lowAllowance-kind.isNode)
   (2*n.effectivePole+n.leading+2*kind.lowAllowance-n.middle)))≤
   n.finalSource+4*(n.firstDirection-n.secondNumerator)
 quartic_first:0< n.effectivePole →
  min (3*(kind.isNode-kind.lowAllowance))
   (min (n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.effectivePole)
    (n.leading+3*kind.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)))≤
   n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.effectivePole
 R_lower_node:kind.isNode=1 →
  -(max (n.leading+3*kind.lowAllowance)
   (max (4*n.effectivePole+4*kind.lowAllowance-kind.isNode)
    (2*n.effectivePole+n.leading+2*kind.lowAllowance-n.middle)))≤4*n.firstDirection
 polar_lower:min n.halfPole (n.wronskianOrder-n.effectivePole)-kind.lowAllowance≤
  n.leading+2*n.firstDirection
 high_leading:kind=.high→n.leading=0
 exception_leading:kind=.exception→1≤ n.leading
 three_leading:kind=.three→n.leading=1
 three_middle:kind=.three→2≤ n.middle
 high_resultant:kind.isNode=1 →
  (kind=.high∨kind=.exception∨kind=.three)→11≤11+n.leading+n.finalSource+4*n.resultantDirection
 zero_resultant:kind=.zero→0≤11+n.leading+n.finalSource+4*n.resultantDirection
 three_resultant:kind=.three→29≤11+n.leading+n.finalSource+4*n.resultantDirection
 one_resultant:kind=.one→1≤11+n.leading+n.finalSource+4*n.resultantDirection
 three_effective_pole_cap:kind=.three→n.effectivePole+4≤2*n.wronskianOrder
noncomputable def NativeAlphaData.TerminalData.pointNumbers
  {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r) (x:L) (m:ℤ):TerminalPointNumbers where
 leading:=ord x (ext (planeMap (D.gj 2)))
 middle:=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
 firstCoefficient:=ord x (ext A.layer.next)
 firstNumerator:=ord x (ext (planeMap A.G))
 secondNumerator:=ord x (ext (planeMap (A.secondG B)))
 initialSource:=ord x (ext (planeMap A.Y))
 finalSource:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
 effectivePole:=m
 determinant:=ord x (ext (nativeDeterminantValue p q r))
 crossOrder:=ord x (ext A.P)
 shiftedLoss:= -ord x (ext (nativeShiftedQuotient s q r))
 firstDirection:=ord x (ext R)
 wronskianOrder:=ord x (ext (planeMap q))
 secondCoefficient:=ord x (ext B.next)
 crossPolynomial:=ord x (ext (A.terminalCross B))
 secondDenominator:=ord x (ext (planeMap B.den))
 firstDenominator:=ord x (ext (planeMap A.layer.den))
 determinantRoot:=ord x (ext A.terminalK)
 polarOrder:=ord x (ext A.terminalPolar)
 shiftedRoot:=ord x (ext (A.terminalK+A.terminalPolar))
 firstCompanion:=ord x (ext A.phi)
 terminalDenominator:=ord x (ext (A.terminalD B))
 terminalVOrder:=ord x (ext (A.terminalV B))
 resultantDirection:=ord x (ext data.S)
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (h:p≠0):planeMap p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
private theorem le_drop_credit (m i c k:ℤ) (c0:0≤ c)
  (h:2*m-2*i+4*c≤ k):2*m-2*i≤ k:=by omega
theorem NativeAlphaData.TerminalData.point_rows {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind):
  ∃ m,TerminalPointRows kind (data.pointNumbers x m):=by
 obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  native_alpha_terminal_plane_orders_credit A B p0 bn qn r p2 q2 r2 data.R_ne Tn data norm width cap primitive x
 let n:=data.pointNumbers x m
 obtain ⟨me',allow,three⟩:=atSite.site_values
 have en:e=kind.isNode:=me.symm.trans me'
 subst e
 obtain ⟨xxEq,vEq,kEq,scEq,jEq,fwEq,fwEq',qEq,lossEq,tri,wpC,_,_⟩:=data.order_rows qn p0 q2 r2 x
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let M:=ext (planeMap Ndom)
 let Gpol:=ext (planeMap (A.cross B))
 let R₀:=ext R
 let T₀:=ext T
 let W:=R₀^4+M*T₀^4
 have pol (u:K[X]):0≤ ord x (ext (planeMap u)):=by rw[extended_polynomial_order];positivity
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Rn':R₀≠0:=(_root_.map_ne_zero ext).mpr data.R_ne
 have Tn':T₀≠0:=(_root_.map_ne_zero ext).mpr Tn
 have MN:Ndom≠0:=fun z=> by
  have h:=locator_degree
  rw[z,natDegree_zero] at h
  omega
 have mn:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ MN)
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.cross_ne)) eq.symm
 have cross0:0≤ n.crossPolynomial:=by
  change 0≤ ord x (ext (A.terminalCross B))
  unfold NativeAlphaData.terminalCross
  rw[map_mul,ord_mul x ((_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne)))
   ((_root_.map_ne_zero ext).mpr (nz _ data.cross_ne)),extended_constant_order,zero_add]
  exact pol _
 have third0:0≤ alphaThreeCredit D x:=by unfold alphaThreeCredit;split<;>decide
 have kLower:2*n.halfPole-2*kind.lowAllowance≤ n.determinant:=by
  have hh:=le_drop_credit _ _ _ _ third0 kC
  rw[allow] at hh
  exact hh
 have sourceU:=(data.source_orders x)
 have phiC:n.firstCompanion=n.crossPolynomial+(n.firstDirection-n.secondNumerator):=by
  change n.firstCompanion=n.crossPolynomial+n.firstDirection-n.secondNumerator at fwEq'
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 ProximityPrize.SubmissionBinaryLower.frk0 0 ⟨ζ,fwEq',trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 ProximityPrize.SubmissionBinaryLower.frk0 1 ⟨ζ,fwEq',trivial⟩)
 have rBound:=data.resultant_order p2 q2 r2 x
 have ordRes:ord x (ext (planeMap D.ResY))=11*kind.isNode+n.leading+n.finalSource+
   4*n.resultantDirection:=by
  rw[me'] at rBound
  exact rBound
 obtain ⟨Hn,hSlope⟩:=data.slope_order x
 change H≠0 at Hn
 change ord x H=n.leading+3*ord x M+n.finalSource+4*(n.firstDirection-n.secondNumerator) at hSlope
 have hSlope':ord x H=n.leading+3*kind.isNode+n.finalSource+
   4*(n.firstDirection-n.secondNumerator):=by rwa [me'] at hSlope
 have Wform:H=(a*M^3)*W:=by
  have eq:H/a=M^3*R₀^4+M^4*T₀^4:=by
   simpa only [H,a,M,R₀,T₀,map_mul,map_pow,map_add,map_div₀] using congrArg ext norm
  have hh:=(div_eq_iff an).mp eq
  unfold W
  rw[hh]
  ring
 have Wn:W≠0:=fun h=> Hn (by rw[Wform,h,mul_zero])
 have W_eq:ord x W=n.finalSource+4*(n.firstDirection-n.secondNumerator):=by
  have wh:=congrArg (ord x) Wform
  rw[ord_mul x (mul_ne_zero an (pow_ne_zero 3 mn)) Wn,ord_mul x an (pow_ne_zero 3 mn),
   ord_pow x mn,me'] at wh
  change ord x H=n.leading+3*kind.isNode+ord x W at wh
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f7 ProximityPrize.SubmissionBinaryLower.frk1 0 ⟨ζ,hSlope',wh,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f7 ProximityPrize.SubmissionBinaryLower.frk1 1 ⟨ζ,hSlope',wh,trivial⟩)
 let piLimit:=max (n.leading+3*kind.lowAllowance)
  (max (4*n.effectivePole+4*kind.lowAllowance-kind.isNode)
   (2*n.effectivePole+n.leading+2*kind.lowAllowance-n.middle))
 have Wlower: -piLimit≤ ord x W:=by
  rw[allow] at wL
  unfold piLimit
  dsimp only[n,NativeAlphaData.TerminalData.pointNumbers]
  simpa only [me'] using wL
 have quartic (hm:0< n.effectivePole):
   min (3*(kind.isNode-kind.lowAllowance))
    (min (n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.effectivePole)
     (n.leading+3*kind.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)))≤
    n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.effectivePole:=by
  let V:=ext (planeValue s+planeMap (C y))
  let c:=ext (planeMap (D.f1.eval (C y)))
  obtain ⟨vn,vo⟩:=pos hm
  change V≠0 at vn
  change ord x V=ord x M-squarePolarAllowance D x-n.effectivePole at vo
  rw[me',allow] at vo
  have eq:H=a*V^4+b*V^2+c:=by
   simpa only [H,a,b,V,c,map_add,map_mul,map_pow] using
    congrArg ext (native_alpha_terminal_shifted_slope_eq s y)
  rw[me',allow] at cO
  have hh:=terminal_quartic_first_bound x an bn' vn Hn eq (3*(kind.isNode-kind.lowAllowance)) cO
  rw[vo,hSlope'] at hh
  have ag:ord x a+4*(kind.isNode-kind.lowAllowance-n.effectivePole)=
    n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.effectivePole:=by
   change n.leading+4*(kind.isNode-kind.lowAllowance-n.effectivePole)=_
   ring
  have bg:ord x b+2*(kind.isNode-kind.lowAllowance-n.effectivePole)=
    n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.effectivePole:=by
   dsimp only[n,NativeAlphaData.TerminalData.pointNumbers]
   rw[←me']
   change ord x b+_=_
   ring
  rwa [ag,bg] at hh
 refine ⟨m,{
  leading_nonneg:=aReg
  middle_lower:= ?_
  source_lower:= ?_
  first_numerator_nonneg:=pol _
  second_numerator_nonneg:=pol _
  first_denominator_nonneg:=pol _
  second_denominator_nonneg:=pol _
  cross_nonneg:=A.cross_order_nonnegative bn x Pn
  cross_polynomial_nonneg:=cross0
  effective_pole_nonneg:=m0
  effective_pole_cap:=by
   change n.effectivePole+4*alphaThreeCredit D x≤2*n.wronskianOrder at mθ
   linarith only[mθ,third0]
  first_source_simple:=yB
  second_source_simple:=zB
  first_factor:= ?_
  second_factor:=oB
  wronskian:=qOrd
  determinant_lower:=kLower
  shift_cap:= ?_
  polar_exact:= ?_
  middle_plane:= ?_
  cross_formula:=data.cross_order x
  cross_low:=wpC.1
  cross_upper_first:= ?_
  cross_upper_second:= ?_
  w_eq:=fwEq
  phi_eq:=phiC
  det_eq:=kEq
  polar_eq:=jEq
  polar_triangle:=tri.2.1
  root_triangle:=tri.2.2
  shift_triangle:=tri.1
  loss:=lossEq
  D_eq:=xxEq
  V_eq:=vEq
  S_eq:=scEq
  coprime_second:=sourceU.1
  originY:=fun h=> (nodes (me'.trans h)).1
  originY1:=fun h=> (nodes (me'.trans h)).2
  exteriorY1:= ?_
  quartic_limit:= ?_
  quartic_first:=quartic
  R_lower_node:= ?_
  polar_lower:= ?_
  high_leading:= ?_
  exception_leading:= ?_
  three_leading:= ?_
  three_middle:= ?_
  high_resultant:= ?_
  zero_resultant:= ?_
  three_resultant:= ?_
  one_resultant:= ?_
  three_effective_pole_cap:= ?_
 }⟩
 ·rw[allow] at bh
  simpa only [n,NativeAlphaData.TerminalData.pointNumbers,me'] using bh
 ·rw[allow] at ol
  exact ol
 ·simpa only [n,NativeAlphaData.TerminalData.pointNumbers,me'] using factor
 ·rw[allow] at uC
  exact uC
 ·rw[allow] at polar
  exact polar
 ·rw[allow] at payer
  simpa only [TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole,n,
   NativeAlphaData.TerminalData.pointNumbers,me'] using payer
 ·rw[min_comm]
  exact wpC.2.2
 ·rw[min_comm]
  exact wpC.2.1
 ·intro e
  exact sourceU.2.2 (me'.trans e)
 ·rw[←W_eq]
  exact Wlower
 ·intro h
  exact terminal_node_quartic_R_bound x Rn' Tn' mn (me'.trans h) _ Wlower
 ·rw[allow] at polarLower
  exact polarLower
 ·intro h
  subst kind
  cases atSite with
  | high j jx two reg=>
   have h:=terminal_middle_charge_at_two j two x jx
   rw[if_neg reg] at h
   exact h
 ·intro h
  subst kind
  cases atSite with
  | exception j jx ex=>
   have h:=terminal_middle_charge_at_two j ex.1 x jx
   rw[if_pos ex] at h
   exact h
 ·intro h
  subst kind
  cases atSite with
  | three j jx th=> exact terminal_leading_at_three j th (primitive j) x jx
 ·intro h
  subst kind
  cases atSite with
  | three j jx th=>
   change 2≤ ord x b-ord x M
   rw[me']
   exact terminal_middle_at_three j th bn x jx
 ·intro h knd
  rw[h,mul_one] at ordRes
  rw[←ordRes]
  rcases knd with hh|hh|hh<;>subst kind
  ·cases atSite with
   | high j jx two reg=>
    have t:=terminal_resultant_lower (D:=D) j x jx
    rwa [two] at t
  ·cases atSite with
   | exception j jx ex=>
    have t:=terminal_resultant_lower (D:=D) j x jx
    rwa [ex.1] at t
  ·cases atSite with
   | three j jx th=>
    have t:=terminal_resultant_lower (D:=D) j x jx
    rw[th] at t
    exact le_trans (by decide:(11:ℤ)≤29) t
 ·intro h
  subst kind
  change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
  rw[←ordRes]
  exact pol _
 ·intro h
  subst kind
  change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
  rw[←ordRes]
  cases atSite with
  | three j jx th=>
   have u:=terminal_resultant_lower (D:=D) j x jx
   rwa [th] at u
 ·intro h
  subst kind
  change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
  rw[←ordRes]
  cases atSite with
  | one j jx th=>
   have u:=terminal_resultant_lower (D:=D) j x jx
   rwa [th] at u
 ·intro h
  subst kind
  cases atSite with
  | three j jx th=>
   have tc:alphaThreeCredit D x=1:=by
    rw[alphaThreeCredit_at D j x jx,if_pos th]
   change n.effectivePole+4*alphaThreeCredit D x≤2*n.wronskianOrder at mθ
   rw[tc] at mθ
   linarith only[mθ]
end
section
set_option maxHeartbeats 2000000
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
section
def form (p:K[X][X]) (P:EL):EL:=((p.map planeMap).map ext).eval P
def quad (D:KerD45Data) (P:EL):EL:=
 ext (planeMap (D.f0.coeff 2))+rationalDerivative (ext (planeMap (D.gj 1))*P)
def minimum60 (D:KerD45Data) (x:L):ℕ:=
 (3*(((Ndom.map jK).rootMultiplicity x):ℤ)+alphaThreeCredit D x-2*squarePolarAllowance D x).toNat
def Valid (D:KerD45Data) (x:L) (O:ℕ):Prop:=
 minimum60 D x≤max 1 O∧D.gj 1≠0 ∧
 ∀P:EL,form D.f1 P≠0→form D.f0 P=form D.f1 P*rationalDerivative P→
 ord x (form D.f1 P)≤O ∨
 ord x (form D.f1 P)+ord x (ext (planeMap (D.gj 1)))≤2*O ∨
 (quad D P≠0∧ord x (quad D P)<O)
def light (D:KerD45Data) (x:L) (R:ℕ):ℕ:=
 if h:∃O,Valid D x O then (3*R+20+(if 1<((D.gj 2).map jK).rootMultiplicity x then 10 else 0)-(20*Nat.find h+15*((D.gj 2).map jK).rootMultiplicity x))/2 else 0
def amount (D:KerD45Data) (x:L) (R:ℕ):ℕ:=
 if Valid D x 0 then 4*R else light D x R
def cash (D:KerD45Data) (x:L) (R due:ℕ):ℕ:=
 R+amount D x R-due
theorem cash_le (D:KerD45Data) (x:L) {R due:ℕ} (h:25≤due):cash D x R due≤5*R:=by
 unfold cash amount light
 split_ifs<;>omega
theorem cash_bound {D:KerD45Data} {x:L} {O R due:ℕ} (h:Valid D x O) (hd:25≤due):
 5*(R:ℤ)+19+(if 1<((D.gj 2).map jK).rootMultiplicity x then 10 else 0)-2*due-20*O-15*(((D.gj 2).map jK).rootMultiplicity x:ℤ)≤2*(cash D x R due:ℤ):=by
 have z:∃u,Valid D x u:=⟨O,h⟩
 have lo:=Nat.find_min' z h
 rw[cash,amount,light,dif_pos z]
 split_ifs<;>omega
theorem cash_zero {D:KerD45Data} {x:L} {R due:ℕ} (h:Valid D x 0):
 5*(R:ℤ)-due≤(cash D x R due:ℤ):=by
 rw[cash,amount,ite_eq_left h]
 omega
theorem amount_spec (D:KerD45Data) (x:L) (R:ℕ):
 amount D x R=0∨(Valid D x 0∧amount D x R≤4*R)∨∃O,0<O∧Valid D x O ∧
 2*amount D x R+20*O+15*((D.gj 2).map jK).rootMultiplicity x≤3*R+20+(if 1<((D.gj 2).map jK).rootMultiplicity x then 10 else 0):=by
 by_cases zero:amount D x R=0
 ·exact .inl zero
 right
 by_cases v:Valid D x 0
 ·left;exact ⟨v,by simp[amount,v]⟩
 right
 by_cases ex:∃u,Valid D x u
 ·have n:Nat.find ex≠0:=by
   intro e
   exact v (e ▸ Nat.find_spec ex)
  refine ⟨_,by exact Nat.pos_of_ne_zero n,Nat.find_spec ex,?_⟩
  rw[amount,ite_eq_right v,light,dif_pos ex] at zero ⊢
  split_ifs at *<;>omega
 simp[amount,light,ex,v] at zero
end
section
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "W" => FractionRing F[X]
local notation "∂" => rationalDerivative
theorem zw (a b c p q P U:W) (qn:q≠0)
 (ab:∂ (a*b)=q^2) (ac:∂ (a*c)=p^2)
 (eq:U*∂ (a*P^4+b*P^2+c)=(a*P^4+b*P^2+c)*∂ U):
 (b*(P+p/q))^2*(q^2*U)=(a*P^4+b*P^2+c)*b*(q^2*U+a*∂ (b*U)):=by
 let h:=a*P^4+b*P^2+c
 have z:(b*(P+p/q))^2*(q^2*U)=b^2*((q*P+p)^2*U):=by
  field_simp
 have d:∂ (a*h)=(q*P+p)^2:=by
  rw[show a*h=(a*P^2)^2+(a*b)*P^2+a*c by dsimp[h];ring,
   rationalDerivative_add,rationalDerivative_add,rationalDerivative_square,rationalDerivative_mul,
   ab,ac,rationalDerivative_square,mul_zero,add_zero,zero_add,add_pow_char _ _ 2,mul_pow]
 have e:(q*P+p)^2*U=h*∂ (a*U):=by
  rw[←d,rationalDerivative_mul,rationalDerivative_mul]
  change U*∂ h=h*∂ U at eq
  linear_combination a*eq
 have f:q^2*U+a*∂ (b*U)=b*∂ (a*U):=by
  rw[←ab,rationalDerivative_mul,rationalDerivative_mul,rationalDerivative_mul]
  linear_combination (norm:=ring) a*U*(CharTwo.add_self_eq_zero (∂ b))
 rw[z,e,f]
 dsimp[h]
 ring
theorem hplus (a b c P V:W):
 a*V^4+b*V^2+c=(a*P^4+b*P^2+c)+b*(V+P)^2+a*(V+P)^4:=by
 rw[show (V+P)^4=((V+P)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination -(a*P^4+b*P^2)*(CharTwo.add_self_eq_zero (1:W))
theorem qsum (b V P p q:W):
 ∂ (b*(V+p/q))=∂ (b*(V+P))+∂ (b*(P+p/q)):=by
 rw[←rationalDerivative_add,←mul_add,add_assoc,←add_assoc P P,CharTwo.add_self_eq_zero,zero_add]
theorem capU (x:F) {a b h v U:W} (an:a≠0) (bn:b≠0) (hn:h≠0) (vn:v≠0)
 (ev:v=h+b*U^2+a*U^4) (hh:ord x v<ord x h) :
 U≠0∧(ord x b+2*ord x U≤ord x v∨ord x a+4*ord x U≤ord x v):=by
 have un:U≠0:=by
  intro z
  simp[z] at ev
  rw[ev] at hh
  exact lt_irrefl _ hh
 refine ⟨un,?_⟩
 have bu:=mul_ne_zero bn (pow_ne_zero 2 un)
 have au:=mul_ne_zero an (pow_ne_zero 4 un)
 have t:h+b*U^2+a*U^4≠0:=ev▸vn
 have mid:h+b*U^2=0∨min (ord x h) (ord x (b*U^2))≤ord x (h+b*U^2):=by
  by_cases z:h+b*U^2=0
  ·exact .inl z
  exact .inr (general_ord_add_lower x z (.inr le_rfl) (.inr le_rfl))
 have l:=general_ord_add_lower x t mid (.inr le_rfl)
 rw[←ev,ord_mul x bn (pow_ne_zero 2 un),ord_mul x an (pow_ne_zero 4 un),
  ord_pow x un,ord_pow x un] at l
 norm_num only [Nat.cast_ofNat] at l
 omega
theorem bound (x:F) {a b c V P p q:W} (an:a≠0) (bn:b≠0) (qn:q≠0)
 (ab:∂ (a*b)=q^2) (ac:∂ (a*c)=p^2)
 (eq:(V+P)*∂ (a*P^4+b*P^2+c)=(a*P^4+b*P^2+c)*∂ (V+P))
 (hn:a*P^4+b*P^2+c≠0) (vn:a*V^4+b*V^2+c≠0)
 (dn:∂ (b*(V+p/q))≠0) (O:ℤ)
 (hv:ord x (a*V^4+b*V^2+c)≤O∨ord x (a*V^4+b*V^2+c)+ord x b≤2*O) (ds:ord x (∂ (b*(V+p/q)))<O)
 (rb:4*ord x q-2*ord x a+ord x (a*V^4+b*V^2+c)-ord x b+4*ord x (∂ (b*(V+p/q)))+3≤6*O)
 (ra:8*ord x q-5*ord x a+ord x (a*V^4+b*V^2+c)+8*ord x (∂ (b*(V+p/q)))+5≤12*O):
 ord x (a*P^4+b*P^2+c)≤O∨ord x (a*P^4+b*P^2+c)+ord x b≤2*O ∨
 (∂ (b*(V+P))≠0∧ord x (∂ (b*(V+P)))<O):=by
 by_cases low:ord x (a*P^4+b*P^2+c)≤O
 ·exact .inl low
 by_cases med:ord x (a*P^4+b*P^2+c)+ord x b≤2*O
 ·exact .inr (.inl med)
 right;right
 by_contra bad
 let h:=a*P^4+b*P^2+c
 let U:=V+P
 let phiZ:=b*(P+p/q)
 have dl:∂ (b*U)=0∨O≤ord x (∂ (b*U)):=by
  by_cases z:∂ (b*U)=0
  ·exact .inl z
  exact .inr (le_of_not_gt fun t=>bad ⟨z,t⟩)
 obtain ⟨un,up⟩:=capU x an bn hn vn (hplus a b c P V) (by clear * - hv low med;omega)
 have qu:=mul_ne_zero (pow_ne_zero 2 qn) un
 let d:ℤ:=ord x (∂ (b*(V+p/q)))
 have ds' : d<O:=ds
 have la:a*∂ (b*U)=0∨ord x a+O≤ord x (a*∂ (b*U)):=by
  by_cases z:∂ (b*U)=0
  ·exact .inl (by rw[z,mul_zero])
  right
  rw[ord_mul x an z]
  have lo:=dl.resolve_left z
  clear * - lo
  omega
 have uq:2*(d+1)+ord x (q^2*U)≤3*O+ord x a:=by
  rw[ord_mul x (pow_ne_zero 2 qn) un,ord_pow x qn]
  norm_num only [Nat.cast_ofNat]
  unfold d
  clear * - up rb ra
  omega
 have nz:∂ phiZ≠0:=by
  intro t
  rw[qsum b V P,show ∂ (b*(P+p/q))=0 from t,add_zero] at ds dn
  exact not_le.mpr ds (dl.resolve_left dn)
 have zn:phiZ≠0:=fun z=>nz (by rw[z,general_derivative_zero])
 have id:phiZ^2*(q^2*U)=h*b*(q^2*U+a*∂ (b*U)):=zw a b c p q P U qn ab ac eq
 have rn:q^2*U+a*∂ (b*U)≠0:=by
  intro z
  rw[z,mul_zero] at id
  exact mul_ne_zero (pow_ne_zero 2 zn) qu id
 have add:=general_ord_add_lower x rn (.inr le_rfl) la
 have r:=congrArg (ord x) id
 rw[ord_mul x (pow_ne_zero 2 zn) qu,ord_pow x zn,ord_mul x (mul_ne_zero hn bn) rn,ord_mul x hn bn] at r
 norm_num only [Nat.cast_ofNat] at r
 have lg:d+2≤ord x phiZ:=by
  change ¬ord x h+ord x b≤2*O at med
  simp only [h,U,d,min_def] at med uq r add ds' ⊢
  clear * - med uq r add ds'
  split_ifs at add <;> omega
 have zlo:=rational_derivative_lower_of_bound x zn nz (d+2) lg
 have hi:d+1≤ord x (∂ phiZ):=by omega
 have du:∂ (b*U)=0∨d+1≤ord x (∂ (b*U)):=by
  exact dl.imp_right fun hh=>by omega
 have deq:ord x (∂ (b*(V+p/q)))=d:=rfl
 rw[qsum b V P] at dn deq
 have l:=general_ord_add_lower x dn du (.inr hi)
 rw[deq,min_self] at l
 omega
