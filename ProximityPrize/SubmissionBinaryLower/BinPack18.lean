import ProximityPrize.SubmissionBinaryLower.BinPack17
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSourceOrders6407
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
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
inductive TerminalSiteAt (D:ubN) (x:L):TerminalSiteKind→Prop
 | exterior (away: ¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):TerminalSiteAt D x .exterior
 | high (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (two:D.k i=2)
   (regular: ¬terminalExceptional D i):TerminalSiteAt D x .high
 | exception (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (exc:terminalExceptional D i):
   TerminalSiteAt D x .exception
 | three (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (three:D.k i=3):TerminalSiteAt D x .three
 | one (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (one:D.k i=1):TerminalSiteAt D x .one
 | zero (i:I) (atNode:x=jK (BinaryIRSProfile.domain i)) (zero:D.k i=0):TerminalSiteAt D x .zero
theorem ujT (D:ubN) (cap: ∀ j,D.k j≤3) (site:L):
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
theorem u3I {D:ubN} {j:I} {x:L}
  (jx:x=jK (BinaryIRSProfile.domain j)):
  ucY D x=(if D.k j<2 then 1 else 0):=by
 unfold ucY
 have e:x∈uxJ D↔D.k j<2:=by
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
theorem TerminalSiteAt.site_values {D:ubN} {x:L} {kind:TerminalSiteKind}
  (site:TerminalSiteAt D x kind):
  ord x (ext (planeMap Ndom))=kind.isNode ∧
  ucY D x=kind.lowAllowance∧udQ D x=kind.threeCredit:=by
 cases site with
 | exterior n=>
  have i0:ucY D x=0:=by
   unfold ucY
   apply if_neg
   intro h
   obtain ⟨j,_,hj⟩:=Finset.mem_map.mp h
   exact n ⟨j,hj.symm⟩
  exact ⟨usX x n,i0,u6F D x n⟩
 | high j jx n h=>
  exact ⟨ulo x ⟨j,jx⟩,by rw[u3I jx,n];decide,
   by rw[upg D j x jx,n];decide⟩
 | exception j jx h=>
  exact ⟨ulo x ⟨j,jx⟩,by rw[u3I jx,h.1];decide,
   by rw[upg D j x jx,h.1];decide⟩
 | three j jx n=>
  exact ⟨ulo x ⟨j,jx⟩,by rw[u3I jx,n];decide,
   by rw[upg D j x jx,n];decide⟩
 | one j jx n=>
  exact ⟨ulo x ⟨j,jx⟩,by rw[u3I jx,n];decide,
   by rw[upg D j x jx,n];decide⟩
 | zero j jx n=>
  exact ⟨ulo x ⟨j,jx⟩,by rw[u3I jx,n];decide,
   by rw[upg D j x jx,n];decide⟩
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
 uiX: -kind.lowAllowance≤ n.firstCoefficient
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
 umD:n.crossOrder=n.secondCoefficient+2*n.crossPolynomial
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
  {D:ubN} {s:ubh D}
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
 determinant:=ord x (ext (udG p q r))
 crossOrder:=ord x (ext A.P)
 shiftedLoss:= -ord x (ext (ud5 s q r))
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
private theorem uCSB (m i c k:ℤ) (c0:0≤ c)
  (h:2*m-2*i+4*c≤ k):2*m-2*i≤ k:=by omega
theorem NativeAlphaData.TerminalData.point_rows {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<522963)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind):
  ∃ m,TerminalPointRows kind (data.pointNumbers x m):=by
 obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  uAil A B p0 bn qn r p2 q2 r2 data.R_ne Tn data norm width cap primitive x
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
 have pol (u:K[X]):0≤ ord x (ext (planeMap u)):=by rw[ucj];positivity
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Rn':R₀≠0:=(_root_.map_ne_zero ext).mpr data.R_ne
 have Tn':T₀≠0:=(_root_.map_ne_zero ext).mpr Tn
 have MN:Ndom≠0:=fun z=> by
  have h:=udu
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
   ((_root_.map_ne_zero ext).mpr (nz _ data.cross_ne)),uiZ,zero_add]
  exact pol _
 have third0:0≤ udQ D x:=by unfold udQ;split<;>decide
 have kLower:2*n.halfPole-2*kind.lowAllowance≤ n.determinant:=by
  have hh:=uCSB _ _ _ _ third0 kC
  rw[allow] at hh
  exact hh
 have sourceU:=(data.source_orders x)
 have phiC:n.firstCompanion=n.crossPolynomial+(n.firstDirection-n.secondNumerator):=by
  change n.firstCompanion=n.crossPolynomial+n.firstDirection-n.secondNumerator at fwEq'
  linarith only[fwEq']
 have rBound:=data.resultant_order p2 q2 r2 x
 have ordRes:ord x (ext (planeMap D.ResY))=11*kind.isNode+n.leading+n.finalSource+
   4*n.resultantDirection:=by
  rw[me'] at rBound
  exact rBound
 obtain ⟨Hn,hSlope⟩:=data.uAB7 x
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
  linarith only[hSlope',wh]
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
  change ord x V=ord x M-ucY D x-n.effectivePole at vo
  rw[me',allow] at vo
  have eq:H=a*V^4+b*V^2+c:=by
   simpa only [H,a,b,V,c,map_add,map_mul,map_pow] using
    congrArg ext (uA9d s y)
  rw[me',allow] at cO
  have hh:=uDiJ x an bn' vn Hn eq (3*(kind.isNode-kind.lowAllowance)) cO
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
  uiX:= ?_
  first_numerator_nonneg:=pol _
  second_numerator_nonneg:=pol _
  first_denominator_nonneg:=pol _
  second_denominator_nonneg:=pol _
  cross_nonneg:=A.uAEa bn x Pn
  cross_polynomial_nonneg:=cross0
  effective_pole_nonneg:=m0
  effective_pole_cap:=by
   change n.effectivePole+4*udQ D x≤2*n.wronskianOrder at mθ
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
  umD:=data.cross_order x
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
  exact uDiE x Rn' Tn' mn (me'.trans h) _ Wlower
 ·rw[allow] at polarLower
  exact polarLower
 ·intro h
  subst kind
  cases atSite with
  | high j jx two reg=>
   have h:=uBO9 j two x jx
   rw[if_neg reg] at h
   exact h
 ·intro h
  subst kind
  cases atSite with
  | exception j jx ex=>
   have h:=uBO9 j ex.1 x jx
   rw[if_pos ex] at h
   exact h
 ·intro h
  subst kind
  cases atSite with
  | three j jx th=> exact uDiB j th (primitive j) x jx
 ·intro h
  subst kind
  cases atSite with
  | three j jx th=>
   change 2≤ ord x b-ord x M
   rw[me']
   exact uDiD j th bn x jx
 ·intro h knd
  rw[h,mul_one] at ordRes
  rw[←ordRes]
  rcases knd with hh|hh|hh<;>subst kind
  ·cases atSite with
   | high j jx two reg=>
    have t:=uAPz (D:=D) j x jx
    rwa [two] at t
  ·cases atSite with
   | exception j jx ex=>
    have t:=uAPz (D:=D) j x jx
    rwa [ex.1] at t
  ·cases atSite with
   | three j jx th=>
    have t:=uAPz (D:=D) j x jx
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
   have u:=uAPz (D:=D) j x jx
   rwa [th] at u
 ·intro h
  subst kind
  change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
  rw[←ordRes]
  cases atSite with
  | one j jx th=>
   have u:=uAPz (D:=D) j x jx
   rwa [th] at u
 ·intro h
  subst kind
  cases atSite with
  | three j jx th=>
   have tc:udQ D x=1:=by
    rw[upg D j x jx,if_pos th]
   change n.effectivePole+4*udQ D x≤2*n.wronskianOrder at mθ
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
namespace uct
section
def form (p:K[X][X]) (P:EL):EL:=((p.map planeMap).map ext).eval P
def quad (D:ubN) (P:EL):EL:=
 ext (planeMap (D.f0.coeff 2))+rationalDerivative (ext (planeMap (D.gj 1))*P)
def uw5 (D:ubN) (x:L):ℕ:=
 (3*(((Ndom.map jK).rootMultiplicity x):ℤ)+udQ D x-2*ucY D x).toNat
def Valid (D:ubN) (x:L) (O:ℕ):Prop:=
 uw5 D x≤max 1 O∧D.gj 1≠0 ∧
 ∀P:EL,form D.f1 P≠0→form D.f0 P=form D.f1 P*rationalDerivative P→
 ord x (form D.f1 P)≤O ∨
 ord x (form D.f1 P)+ord x (ext (planeMap (D.gj 1)))≤2*O ∨
 (quad D P≠0∧ord x (quad D P)<O)
def light (D:ubN) (x:L) (R:ℕ):ℕ:=
 if h:∃O,Valid D x O then (3*R+20+(if ((D.gj 2).map jK).rootMultiplicity x≠1 then 10 else 0)-(20*Nat.find h+15*min (((D.gj 2).map jK).rootMultiplicity x) (max 1 (((D.gj 1).map jK).rootMultiplicity x))))/2 else 0
def amount (D:ubN) (x:L) (R:ℕ):ℕ:=
 if Valid D x 0 then 4*R else light D x R
def cash (D:ubN) (x:L) (R due:ℕ):ℕ:=
 R+amount D x R-due
theorem cash_le (D:ubN) (x:L) {R due:ℕ} (h:25≤due):cash D x R due≤5*R:=by
 unfold cash amount light
 split_ifs<;>omega
theorem uBX9 {D:ubN} {x:L} {O R due:ℕ} (h:Valid D x O) (hd:25≤due) (ok:0<O∨R≠5∨0<((D.gj 2).map jK).rootMultiplicity x∨27≤due):
 5*(R:ℤ)+19+(if ((D.gj 2).map jK).rootMultiplicity x≠1 then 10 else 0)-2*due-20*O-15*min (((D.gj 2).map jK).rootMultiplicity x:ℤ) (max 1 (((D.gj 1).map jK).rootMultiplicity x:ℤ))≤2*(cash D x R due:ℤ):=by
 have z:∃u,Valid D x u:=⟨O,h⟩
 have lo:=Nat.find_min' z h
 rw[cash,amount,light,dif_pos z]
 split_ifs<;>omega
theorem cash_zero {D:ubN} {x:L} {R due:ℕ} (h:Valid D x 0):
 5*(R:ℤ)-due≤(cash D x R due:ℤ):=by
 rw[cash,amount,ite_eq_left h]
 omega
theorem uBTk (D:ubN) (x:L) (R:ℕ):
 amount D x R=0∨(Valid D x 0∧amount D x R≤4*R)∨∃O,0<O∧Valid D x O ∧
 2*amount D x R+20*O+15*min (((D.gj 2).map jK).rootMultiplicity x) (max 1 (((D.gj 1).map jK).rootMultiplicity x))≤3*R+20+(if ((D.gj 2).map jK).rootMultiplicity x≠1 then 10 else 0):=by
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
   ufR,ufR,uhJ,ugO,
   ab,ac,uhJ,mul_zero,add_zero,zero_add,add_pow_char _ _ 2,mul_pow]
 have e:(q*P+p)^2*U=h*∂ (a*U):=by
  rw[←d,ugO,ugO]
  change U*∂ h=h*∂ U at eq
  linear_combination a*eq
 have f:q^2*U+a*∂ (b*U)=b*∂ (a*U):=by
  rw[←ab,ugO,ugO,ugO]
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
 rw[←ufR,←mul_add,add_assoc,←add_assoc P P,CharTwo.add_self_eq_zero,zero_add]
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
  exact .inr (uhn x z (.inr le_rfl) (.inr le_rfl))
 have l:=uhn x t mid (.inr le_rfl)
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
 have zn:phiZ≠0:=fun z=>nz (by rw[z,umm])
 have id:phiZ^2*(q^2*U)=h*b*(q^2*U+a*∂ (b*U)):=zw a b c p q P U qn ab ac eq
 have rn:q^2*U+a*∂ (b*U)≠0:=by
  intro z
  rw[z,mul_zero] at id
  exact mul_ne_zero (pow_ne_zero 2 zn) qu id
 have add:=uhn x rn (.inr le_rfl) la
 have r:=congrArg (ord x) id
 rw[ord_mul x (pow_ne_zero 2 zn) qu,ord_pow x zn,ord_mul x (mul_ne_zero hn bn) rn,ord_mul x hn bn] at r
 norm_num only [Nat.cast_ofNat] at r
 have lg:d+2≤ord x phiZ:=by
  change ¬ord x h+ord x b≤2*O at med
  simp only [h,U,d,min_def] at med uq r add ds' ⊢
  clear * - med uq r add ds'
  split_ifs at add <;> omega
 have zlo:=usS x zn nz (d+2) lg
 have hi:d+1≤ord x (∂ phiZ):=by omega
 have du:∂ (b*U)=0∨d+1≤ord x (∂ (b*U)):=by
  exact dl.imp_right fun hh=>by omega
 have deq:ord x (∂ (b*(V+p/q)))=d:=rfl
 rw[qsum b V P] at dn deq
 have l:=uhn x dn du (.inr hi)
 rw[deq,min_self] at l
 omega
end
end uct
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAQY
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem ue9 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((3600:ℤ)+3*i+1))=3601:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 1,((3600:ℤ)+3*i+1)*(2*(i:ℤ)+20087+5*i+1))=72336888:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 3600 20087 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 3600 20087 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(7202*((T:ℤ)+1)+72336888*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 3600 20087 T H i.val).card:ℤ)-(auxBox 3600 20087 T H 2 i.val).card)) ≤
    7202*((T:ℤ)+1)+72336888*H:=by
  have hsum:(∑ i∈Finset.range 1,((3600:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(20087+5*(i:ℤ)+1)*H)) =
    7202*((T:ℤ)+1)+72336888*H:=by
   have hsplit:(∑ i∈Finset.range 1,((3600:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(20087+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((3600:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((3600:ℤ)+3*i+1)*(2*(i:ℤ)+20087+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤20087+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3600:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 3600 20087 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 3600 20087 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 3600 20087 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 3600 20087 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(5600*A+1620*(regular f).card+1400*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 5600+(if i∈regular f then 1620 else 0)+(if i∈three f then 1400 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1620 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (23336948479:ℤ)-3240*(n₀+n₁)-440*n₃-3238*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3600:ℤ)*(T+1)-q*(localMoment m 3600) -
  ((rankKerD (m-k) 3599:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3599))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=520788374*q
 (W+1)*((T+1)*59365044-q*596217976092-h*7779239400) -
  (T+1)*625179157438428900+q*7756291686018979542600+h*149171196874342859700 -
  tau*((T+1)*7779239400-q*142260894907200-h*14004574919400)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=520788374*q
 (W-WF+2)*((T-H+1)*59334158-q*595759444878-h*7772759400) -
  (T-H+1)*624698353155963008+q*7748411291605411139778+h*149010262868732489700 -
  tau*((T-H+1)*7772759400-q*142107416110800-h*13989022920600)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=520788374*q
 n₀*localCost q T H 5600 0 +
 n₁*localCost q T H 5600 1 +
 nₑ*localCost q T H 5601 2 +
 nᵣ*localCost q T H 7220 2 +
 n₃*localCost q T H 7000 3 +
 nᵣ*(feeRows 7220 3600 1620 16487)*((T:ℤ)+3600*H+1) +
 nₑ*(7202*((T:ℤ)+1)+72336888*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(16487+3600)+3600*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(16487+3600-5)+3599*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤522962) (ec:E+3*n₃≤275570)
  (tight42:1000*t+1317*(n₀+n₁)≤319855000+1145*n₃) (upper:t≤421126) (ht:tau≤t)
  (row:282976*1000000≤1000000*t+2280921*n₀+1140374*n₁-1126357*n₃-109203*tau+126*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA5k.1,uA5k.2,
    uA5j.1,uA5j.2,
    uA5l.1,uA5l.2,
    uA5i.1,uA5i.2,
    uA7Z.1,uA7Z.2,
    uA7Y.1,uA7Y.2,
    uA7J.1,uA7J.2,
    uA7I.1,uA7I.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(5600*1476980+1620*nr+1400*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(5600*1476980+1620*nr+1400*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*5600 else 0) +
    (if i∈regular f then 2*1620 else 0) +
    (if i∈three f then 2*1400 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476980:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476980≤a)=>
  (by omega:2*(5600*1476980+1620*r+1400*t+1*e)-1 <
   a*(2*5600)+r*(2*1620)+t*(2*1400)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (5600+r+t+e) k 3600≤l+2*r):
  (2*5600:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3600*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5664000) (h2:ne+3*nt≤275570)
  (h3:w+2*1620*nr≤2*(5600*1476980+1620*nr+1400*nt+1*ne)-1+3600*(wf-1048574)):
  w≤33414906403:=by
 omega
private theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5664000) (charge:(excTwo f).card+3*(three f).card≤275570)
  (wt:ubm Q wY+2*1620*(regular f).card≤weight f+3600*(f.WF-(wY-1))):
  ubm Q wY≤33414906403:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476980:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤275570)
  (wt:ubm Q wY+2*1620*(regular f).card≤weight f+3600*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3600≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 3240 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5600:ℤ)*((Az.card:ℤ)-(A:ℤ))≤290351140:=by
 classical
 have site (i:I):
   (11200:ℤ)+(if i∈three f then (2800:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+3600*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1620 else 0) (if i∈three f then 1400 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+3240*((regular f).card:ℤ) ≤
   2*(5600*1476980+1620*((regular f).card:ℤ)+1400*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+3600*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(5600*1476980+1620*(regular f).card+1400*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(5600*1476980+1620*r+1400*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5600*1476980+1620*((regular f).card:ℤ)+1400*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476980:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤275570:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(5600:ℤ)*((Az.card:ℤ)-(1476980:ℕ))≤(290351140:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 5600 0 +
   (count f.k 1:ℤ)*localCost q T H 5600 1 +
   (exceptionalCount f:ℤ)*localCost q T H 5601 2 +
   ((regular f).card:ℤ)*localCost q T H 7220 2 +
   (count f.k 3:ℤ)*localCost q T H 7000 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 5600 0 else 0) +
   (if i∈s1 then localCost q T H 5600 1 else 0) +
   (if i∈s2e then localCost q T H 5601 2 else 0) +
   (if i∈s2r then localCost q T H 7220 2 else 0) +
   (if i∈s3 then localCost q T H 7000 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=7220∧missDepth f i=1620:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤8621:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤520788374*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(5600*1476980+1620*r+1400*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(16487+3600)+h*3600≤520788374*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(16487+3600-5)+h*3599≤520788374*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤8621):
  q*(3600+2*pd)≤520788374*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤8621):
  q*(3599+2*(pd-k))≤520788374*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤520788374*q+3600*H):d≤520939574*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤91857)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=520788374*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤275570:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476980:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(16487+3600)+3600*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476980:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(16487+3600-5)+3599*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(16487+3600)+h*3600≤T+1:=ugw hq height hseed
 have cr:q*(16487+3600-5)+h*3599≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3600 q T 16487 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 3600 q T 16487 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3600 q T 16487 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3599 q (T-H) 16483 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 3599 q (T-H) 16483 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 3599 q (T-H) 16483 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3600 q T 16487 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3599 q (T-H) 16483 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 3600 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 3599 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3600+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(3599+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 3600 q T r1
  have b:=udb (primaryDepth f i-f.k i) 3599 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3599 q (T-H) 16483 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 7220 3600 1620 16487)*((T:ℤ)+3600*H+1) +
    (exceptionalCount f:ℤ)*(7202*((T:ℤ)+1)+72336888*H)) <
   rectangleDimension 1048575 (weight f) 3600 q T 16487 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 7220 3600 1620 16487 (T+3600*H)):ℤ) =
   (feeRows 7220 3600 1620 16487:ℤ)*((T:ℤ)+3600*H+1):=by
  rw[ubo.card_tests 7220 3600 1620 16487 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3600 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 7220 3600 1620 16487 (T+3600*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3600 20087 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 3599 q (T-H) 16483 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3600 q T 16487 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3599 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3600 20087 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3600 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 3600 1620 16487 (T+3600*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3600 20087 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3599 q (T-mixed q f.F) 16483 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3600 q T 16487 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3599 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3600 20087 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 3600 1620 16487 (T+3600*H))) =
    (regular f).card*Fintype.card (ubo.Tests 7220 3600 1620 16487 (T+3600*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3599 q (T-mixed q f.F) 16483 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 3599 q (T-H) 16483 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1620:ℕ)=1620:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1620=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=16487) (JB:=20087) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1620 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1620) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤520939574*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤275570:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY≤33414906403:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5600:ℤ)*((Az z).card-(A:ℤ))≤290351140:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5600 30887 (520939574*q) 33414906403 290351140
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.uAQY
end
