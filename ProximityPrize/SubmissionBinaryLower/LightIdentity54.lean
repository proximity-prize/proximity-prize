import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalResultantOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSourceOrders6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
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
inductive oY
 | exterior | high | exception | three | one | zero
def oY.isNode:oY->ℤ
 | .exterior=> 0
 | _=> 1
def oY.qW:oY->ℤ
 | .one | .zero=> 1
 | _=> 0
def oY.RO:oY->ℤ
 | .three=> 1
 | _=> 0
inductive ax8 (D:kA) (x:L):oY->Prop
 | exterior (away: ¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):ax8 D x .exterior
 | high (i:I) (aGj:x=jK (BinaryIRSProfile.domain i)) (two:D.k i=2)
  (regular: ¬bE6 D i):ax8 D x .high
 | exception (i:I) (aGj:x=jK (BinaryIRSProfile.domain i)) (exc:bE6 D i):
  ax8 D x .exception
 | three (i:I) (aGj:x=jK (BinaryIRSProfile.domain i)) (three:D.k i=3):ax8 D x .three
 | one (i:I) (aGj:x=jK (BinaryIRSProfile.domain i)) (one:D.k i=1):ax8 D x .one
 | zero (i:I) (aGj:x=jK (BinaryIRSProfile.domain i)) (zero:D.k i=0):ax8 D x .zero
lemma ujT (D:kA) (cap: ∀ j,D.k j<=3) (b:L):
  ∃ kind,ax8 D b kind:=by
 by_cases n: ∃ j:I,b=jK (BinaryIRSProfile.domain j)
 ·obtain⟨j,d⟩:=n
  have a:=cap j
  have c:D.k j=0\/D.k j=1\/D.k j=2\/D.k j=3:=by omega
  rcases c with k|k|k|k
  ·exact⟨.zero,.zero j d k⟩
  ·exact⟨.one,.one j d k⟩
  ·by_cases e:bE6 D j
   ·exact⟨.exception,.exception j d e⟩
   ·exact⟨.high,.high j d k e⟩
  ·exact⟨.three,.three j d k⟩
 ·exact⟨.exterior,.exterior n⟩
lemma u3I {D:kA} {j:I} {x:L}
  (c:x=jK (BinaryIRSProfile.domain j)):
  Fb D x=(if D.k j<2 then 1 else 0):=by
 unfold Fb
 have e:x∈uxJ D↔D.k j<2:=by
  constructor
  ·intro b
   obtain⟨i,d,f⟩:=Finset.mem_map.mp b
   have a:jK (BinaryIRSProfile.domain i)=x:=f
   rw[c] at a
   have g:=BinaryIRSProfile.domain.injective ((jK).injective a)
   subst i
   exact(Finset.mem_filter.mp d).2
  ·intro l
   exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩,c.symm⟩
 simp only[e]
lemma ax8.aiF {D:kA} {x:L} {a:oY}
  (b:ax8 D x a):
  ord x (ext (ji jF))=a.isNode /\
  Fb D x=a.qW/\PA D x=a.RO:=by
 cases b with
 | exterior n=>
  have d:Fb D x=0:=by
   unfold Fb
   apply if_neg
   intro h
   obtain⟨j,_,c⟩:=Finset.mem_map.mp h
   exact n ⟨j,c.symm⟩
  exact⟨usX x n,d,u6F D x n⟩
 | high j jx n h=>
  exact⟨ulo x ⟨j,jx⟩,by rw[u3I jx,n];decide,
   by rw[upg D j x jx,n];decide⟩
 | exception j jx h=>
  exact⟨ulo x ⟨j,jx⟩,by rw[u3I jx,h.1];decide,
   by rw[upg D j x jx,h.1];decide⟩
 | three j jx n=>
  exact⟨ulo x ⟨j,jx⟩,by rw[u3I jx,n];decide,
   by rw[upg D j x jx,n];decide⟩
 | one j jx n=>
  exact⟨ulo x ⟨j,jx⟩,by rw[u3I jx,n];decide,
   by rw[upg D j x jx,n];decide⟩
 | zero j jx n=>
  exact⟨ulo x ⟨j,jx⟩,by rw[u3I jx,n];decide,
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
def GP (n:TerminalPointNumbers):ℤ:=(n.effectivePole+1)/2
def HG (n:TerminalPointNumbers) (a:ℤ):ℤ:=
 (max 0 (n.wronskianOrder-n.GP-n.middle-a)+1)/2
def ctR (n:TerminalPointNumbers):ℤ:=n.shiftedLoss-n.determinant
end TerminalPointNumbers
namespace TerminalPointNumbers
def ayf (n:TerminalPointNumbers):ℤ:=n.secondNumerator+n.firstDenominator-n.crossPolynomial
end TerminalPointNumbers
structure aaH (kind:oY) (n:TerminalPointNumbers):Prop where
 leading_nonneg:0<=n.leading
 middle_lower: -kind.qW<=n.middle
 uiX: -kind.qW<=n.firstCoefficient
 first_numerator_nonneg:0<=n.firstNumerator
 second_numerator_nonneg:0<=n.secondNumerator
 first_denominator_nonneg:0<=n.firstDenominator
 second_denominator_nonneg:0<=n.secondDenominator
 cross_nonneg:0<=n.crossOrder
 cross_polynomial_nonneg:0<=n.crossPolynomial
 effective_pole_nonneg:0<=n.effectivePole
 effective_pole_cap:n.effectivePole<=2*n.wronskianOrder
 first_source_simple:n.initialSource=0\/n.initialSource=1
 second_source_simple:n.finalSource=0\/n.finalSource=1
 first_factor:n.leading+n.middle=2*n.firstCoefficient+n.initialSource
 second_factor:n.firstCoefficient=2*n.secondCoefficient+n.finalSource
 wronskian:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator
 determinant_lower:2*n.GP-2*kind.qW<=n.determinant
 aJQ:n.shiftedLoss<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.qW
 polar_exact:n.GP> n.wronskianOrder-n.effectivePole ->
  n.wronskianOrder-n.effectivePole-kind.qW-n.leading=2*n.firstDirection
 middle_plane:n.firstNumerator-kind.qW-n.firstDirection-
  n.HG kind.qW<=n.crossOrder
 umD:n.crossOrder=n.secondCoefficient+2*n.crossPolynomial
 cross_low:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)<=n.crossPolynomial
 cross_upper_first:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)<=n.firstNumerator+n.secondDenominator
 cross_upper_second:min n.crossPolynomial (n.firstNumerator+n.secondDenominator)<=n.secondNumerator+n.firstDenominator
 w_eq:n.firstCompanion=n.shiftedRoot-n.firstCoefficient-n.firstNumerator
 amv:n.firstCompanion=n.crossPolynomial+(n.firstDirection-n.secondNumerator)
 det_eq:n.determinant=2*n.determinantRoot
 polar_eq:n.polarOrder=n.leading+2*n.firstDirection
 polar_triangle:min n.determinantRoot n.shiftedRoot<=n.polarOrder
 root_triangle:min n.polarOrder n.shiftedRoot<=n.determinantRoot
 shift_triangle:min n.determinantRoot n.polarOrder<=n.shiftedRoot
 Di:n.shiftedLoss=-(n.firstCoefficient+2*n.firstCompanion)
 D_eq:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial
 V_eq:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator
 S_eq:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator
 coprime_second:n.secondNumerator=0\/n.secondDenominator=0
 originY:kind.isNode=1->n.initialSource=(if 0< n.firstNumerator then 1 else 0)
 originY1:kind.isNode=1->n.finalSource=(if 0< n.secondNumerator then 1 else 0)
 exteriorY1:kind.isNode=0->0< n.secondNumerator->n.finalSource=0
 quartic_limit: -(max (n.leading+3*kind.qW)
  (max (4*n.effectivePole+4*kind.qW-kind.isNode)
   (2*n.effectivePole+n.leading+2*kind.qW-n.middle)))<=
   n.finalSource+4*(n.firstDirection-n.secondNumerator)
 quartic_first:0< n.effectivePole ->
  min (3*(kind.isNode-kind.qW))
   (min (n.middle+kind.isNode+2*(kind.isNode-kind.qW)-2*n.effectivePole)
    (n.leading+3*kind.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)))<=
   n.leading+4*(kind.isNode-kind.qW)-4*n.effectivePole
 R_lower_node:kind.isNode=1 ->
  -(max (n.leading+3*kind.qW)
   (max (4*n.effectivePole+4*kind.qW-kind.isNode)
    (2*n.effectivePole+n.leading+2*kind.qW-n.middle)))<=4*n.firstDirection
 polar_lower:min n.GP (n.wronskianOrder-n.effectivePole)-kind.qW<=
  n.leading+2*n.firstDirection
 high_leading:kind=.high->n.leading=0
 exception_leading:kind=.exception->1<=n.leading
 three_leading:kind=.three->n.leading=1
 three_middle:kind=.three->2<=n.middle
 high_resultant:kind.isNode=1 ->
  (kind=.high\/kind=.exception\/kind=.three)->11<=11+n.leading+n.finalSource+4*n.resultantDirection
 zero_resultant:kind=.zero->0<=11+n.leading+n.finalSource+4*n.resultantDirection
 three_resultant:kind=.three->29<=11+n.leading+n.finalSource+4*n.resultantDirection
 one_resultant:kind=.one->1<=11+n.leading+n.finalSource+4*n.resultantDirection
 three_effective_pole_cap:kind=.three->n.effectivePole+4<=2*n.wronskianOrder
noncomputable def CQ.OR.Em
  {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} {A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q} {r:K[X]}
  (data:A.OR B r) (x:L) (m:ℤ):TerminalPointNumbers where
 leading:=ord x (ext (ji (D.gj 2)))
 middle:=ord x (ext (ji (D.gj 1)))-ord x (ext (ji jF))
 firstCoefficient:=ord x (ext A.lU.next)
 firstNumerator:=ord x (ext (ji A.G))
 secondNumerator:=ord x (ext (ji (A.tA B)))
 initialSource:=ord x (ext (ji A.Y))
 finalSource:=ord x (ext (ji (Kr (C A.eta) B.num B.den)))
 effectivePole:=m
 determinant:=ord x (ext (PE p q r))
 crossOrder:=ord x (ext A.P)
 shiftedLoss:= -ord x (ext (Uy s q r))
 firstDirection:=ord x (ext R)
 wronskianOrder:=ord x (ext (ji q))
 secondCoefficient:=ord x (ext B.next)
 crossPolynomial:=ord x (ext (A.arz B))
 secondDenominator:=ord x (ext (ji B.den))
 firstDenominator:=ord x (ext (ji A.lU.den))
 determinantRoot:=ord x (ext A.adO)
 polarOrder:=ord x (ext A.terminalPolar)
 shiftedRoot:=ord x (ext (A.adO+A.terminalPolar))
 firstCompanion:=ord x (ext A.phi)
 terminalDenominator:=ord x (ext (A.aeo B))
 terminalVOrder:=ord x (ext (A.apl B))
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
private lemma nz (p:K[X]) (h:p≠0):ji p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
private lemma lZW (m i c k:ℤ) (a:0<=c)
 (h:2*m-2*i+4*c<=k):2*m-2*i<=k:=by omega
lemma CQ.OR.alx {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} {A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q} {r:K[X]}
  (data:A.OR B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (v: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  {d:oY} (f:ax8 D x d):
  ∃ m,aaH d (data.Em x m):=by
 obtain⟨y,e,m,wE,me,wp,bh,ol,wj,ws,m0,wf,kC,uC,vO,wB,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  ft7 A B p0 bn qn r p2 q2 r2 data.am0 Tn data norm width cap v x
 let n:=data.Em x m
 obtain⟨o,l,three⟩:=f.aiF
 have en:e=d.isNode:=me.symm.trans o
 subst e
 obtain⟨wu,wC,wz,wt,wy,wq,we,wF,wl,wm,wn,_,_⟩:=data.iAc qn p0 q2 r2 x
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let H:=ext ((D.f1.map ji).eval (Ec s))
 let M:=ext (ji jF)
 let wD:=ext (ji (A.ab7 B))
 let O:=ext R
 let S:=ext T
 let W:=O^4+M*S^4
 have wc (u:K[X]):0<=ord x (ext (ji u)):=by rw[LD];positivity
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have wx:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have wv:O≠0:=(_root_.map_ne_zero ext).mpr data.am0
 have ww:S≠0:=(_root_.map_ne_zero ext).mpr Tn
 have MN:jF≠0:=fun z=> by
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega
 have mn:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ MN)
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.aIC B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.a2g)) eq.symm
 have wi:0<=n.crossPolynomial:=by
  change 0<=ord x (ext (A.arz B))
  unfold CQ.arz
  rw[map_mul,sC x ((_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne)))
   ((_root_.map_ne_zero ext).mpr (nz _ data.a2g)),uiZ,zero_add]
  exact wc _
 have wb:0<=PA D x:=by unfold PA;split<;>decide
 have wk:2*n.GP-2*d.qW<=n.determinant:=by
  have hh:=lZW _ _ _ _ wb kC
  rw[l] at hh
  exact hh
 have N:=(data.imP x)
 have wr:n.firstCompanion=n.crossPolynomial+(n.firstDirection-n.secondNumerator):=by
  change n.firstCompanion=n.crossPolynomial+n.firstDirection-n.secondNumerator at we
  linarith only[we]
 have wa:=data.bXl p2 q2 r2 x
 have g:ord x (ext (ji D.ResY))=11*d.isNode+n.leading+n.finalSource+
   4*n.resultantDirection:=by
  rw[o] at wa
  exact wa
 obtain⟨Hn,F⟩:=data.cLB x
 change H≠0 at Hn
 change ord x H=n.leading+3*ord x M+n.finalSource+4*(n.firstDirection-n.secondNumerator) at F
 have w:ord x H=n.leading+3*d.isNode+n.finalSource+
   4*(n.firstDirection-n.secondNumerator):=by rwa [o] at F
 have wd:H=(a*M^3)*W:=by
  have eq:H/a=M^3*O^4+M^4*S^4:=by
   simpa only[H,a,M,O,S,map_mul,map_pow,map_add,map_div₀] using congrArg ext norm
  have hh:=(div_eq_iff an).mp eq
  unfold W
  rw[hh]
  ring
 have Wn:W≠0:=fun h=> Hn (by rw[wd,h,mul_zero])
 have wo:ord x W=n.finalSource+4*(n.firstDirection-n.secondNumerator):=by
  have wh:=congrArg (ord x) wd
  rw[sC x (mul_ne_zero an (pow_ne_zero 3 mn)) Wn,sC x an (pow_ne_zero 3 mn),
   tI x mn,o] at wh
  change ord x H=n.leading+3*d.isNode+ord x W at wh
  linarith only[w,wh]
 let J:=max (n.leading+3*d.qW)
  (max (4*n.effectivePole+4*d.qW-d.isNode)
   (2*n.effectivePole+n.leading+2*d.qW-n.middle))
 have U: -J<=ord x W:=by
  rw[l] at wL
  unfold J
  dsimp only[n,CQ.OR.Em]
  simpa only[o] using wL
 have wg (hm:0< n.effectivePole):
   min (3*(d.isNode-d.qW))
    (min (n.middle+d.isNode+2*(d.isNode-d.qW)-2*n.effectivePole)
     (n.leading+3*d.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)))<=
    n.leading+4*(d.isNode-d.qW)-4*n.effectivePole:=by
  let V:=ext (Ec s+ji (C y))
  let c:=ext (ji (D.f1.eval (C y)))
  obtain⟨vn,vo⟩:=wB hm
  change V≠0 at vn
  change ord x V=ord x M-Fb D x-n.effectivePole at vo
  rw[o,l] at vo
  have eq:H=a*V^4+b*V^2+c:=by
   simpa only[H,a,b,V,c,map_add,map_mul,map_pow] using
    congrArg ext (hBW s y)
  rw[o,l] at cO
  have hh:=mLu x an wx vn Hn eq (3*(d.isNode-d.qW)) cO
  rw[vo,w] at hh
  have ag:ord x a+4*(d.isNode-d.qW-n.effectivePole)=
    n.leading+4*(d.isNode-d.qW)-4*n.effectivePole:=by
   change n.leading+4*(d.isNode-d.qW-n.effectivePole)=_
   ring
  have bg:ord x b+2*(d.isNode-d.qW-n.effectivePole)=
    n.middle+d.isNode+2*(d.isNode-d.qW)-2*n.effectivePole:=by
   dsimp only[n,CQ.OR.Em]
   rw[<-o]
   change ord x b+_=_
   ring
  rwa [ag,bg] at hh
 refine⟨m,{
  leading_nonneg:=wp
  middle_lower:= ?_
  uiX:= ?_
  first_numerator_nonneg:=wc _
  second_numerator_nonneg:=wc _
  first_denominator_nonneg:=wc _
  second_denominator_nonneg:=wc _
  cross_nonneg:=A.dhO bn x Pn
  cross_polynomial_nonneg:=wi
  effective_pole_nonneg:=m0
  effective_pole_cap:=by
   change n.effectivePole+4*PA D x<=2*n.wronskianOrder at wf
   linarith only[wf,wb]
  first_source_simple:=yB
  second_source_simple:=zB
  first_factor:= ?_
  second_factor:=oB
  wronskian:=ws
  determinant_lower:=wk
  aJQ:= ?_
  polar_exact:= ?_
  middle_plane:= ?_
  umD:=data.irH x
  cross_low:=wn.1
  cross_upper_first:= ?_
  cross_upper_second:= ?_
  w_eq:=wq
  amv:=wr
  det_eq:=wz
  polar_eq:=wy
  polar_triangle:=wm.2.1
  root_triangle:=wm.2.2
  shift_triangle:=wm.1
  Di:=wl
  D_eq:=wu
  V_eq:=wC
  S_eq:=wt
  coprime_second:=N.1
  originY:=fun h=> (nodes (o.trans h)).1
  originY1:=fun h=> (nodes (o.trans h)).2
  exteriorY1:= ?_
  quartic_limit:= ?_
  quartic_first:=wg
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
 ·rw[l] at bh
  simpa only[n,CQ.OR.Em,o] using bh
 ·rw[l] at ol
  exact ol
 ·simpa only[n,CQ.OR.Em,o] using wj
 ·rw[l] at uC
  exact uC
 ·rw[l] at polar
  exact polar
 ·rw[l] at payer
  simpa only[TerminalPointNumbers.HG,TerminalPointNumbers.GP,n,
   CQ.OR.Em,o] using payer
 ·rw[min_comm]
  exact wn.2.2
 ·rw[min_comm]
  exact wn.2.1
 ·intro e
  exact N.2.2 (o.trans e)
 ·rw[<-wo]
  exact U
 ·intro h
  exact mLp x wv ww mn (o.trans h) _ U
 ·rw[l] at polarLower
  exact polarLower
 ·intro h
  subst d
  cases f with
  | high j jx two reg=>
   have h:=hSS j two x jx
   rw[if_neg reg] at h
   exact h
 ·intro h
  subst d
  cases f with
  | exception j jx ex=>
   have h:=hSS j ex.1 x jx
   rw[if_pos ex] at h
   exact h
 ·intro h
  subst d
  cases f with
  | three j jx th=> exact mLm j th (v j) x jx
 ·intro h
  subst d
  cases f with
  | three j jx th=>
   change 2<=ord x b-ord x M
   rw[o]
   exact mLo j th bn x jx
 ·intro h wA
  rw[h,mul_one] at g
  rw[<-g]
  rcases wA with hh|hh|hh<;>subst d
  ·cases f with
   | high j jx two reg=>
    have t:=drD (D:=D) j x jx
    rwa [two] at t
  ·cases f with
   | exception j jx ex=>
    have t:=drD (D:=D) j x jx
    rwa [ex.1] at t
  ·cases f with
   | three j jx th=>
    have t:=drD (D:=D) j x jx
    rw[th] at t
    exact le_trans (by decide:(11:ℤ)<=29) t
 ·intro h
  subst d
  change ord x (ext (ji D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at g
  rw[<-g]
  exact wc _
 ·intro h
  subst d
  change ord x (ext (ji D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at g
  rw[<-g]
  cases f with
  | three j jx th=>
   have u:=drD (D:=D) j x jx
   rwa [th] at u
 ·intro h
  subst d
  change ord x (ext (ji D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at g
  rw[<-g]
  cases f with
  | one j jx th=>
   have u:=drD (D:=D) j x jx
   rwa [th] at u
 ·intro h
  subst d
  cases f with
  | three j jx th=>
   have tc:PA D x=1:=by
    rw[upg D j x jx,if_pos th]
   change n.effectivePole+4*PA D x<=2*n.wronskianOrder at wf
   rw[tc] at wf
   linarith only[wf]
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
attribute [local irreducible] jF
noncomputable section
namespace uct
section
def form (p:K[X][X]) (P:EL):EL:=((p.map ji).map ext).eval P
def aG3 (D:kA) (P:EL):EL:=
 ext (ji (D.f0.coeff 2))+rationalDerivative (ext (ji (D.gj 1))*P)
def uw5 (D:kA) (x:L):ℕ:=
 (3*(((jF.map jK).rootMultiplicity x):ℤ)+PA D x-2*Fb D x).toNat
def Valid (D:kA) (x:L) (O:ℕ):Prop:=
 uw5 D x<=max 1 O/\D.gj 1≠0 /\
 ∀P:EL,form D.f1 P≠0->form D.f0 P=form D.f1 P*rationalDerivative P->
 ord x (form D.f1 P)<=O \/
 ord x (form D.f1 P)+ord x (ext (ji (D.gj 1)))<=2*O \/
 (aG3 D P≠0/\ord x (aG3 D P)<O)
def light (D:kA) (x:L) (R:ℕ):ℕ:=
 if h:∃O,Valid D x O then (3*R+20+(if ((D.gj 2).map jK).rootMultiplicity x≠1 then 10 else 0)-(20*Nat.find h+15*min (((D.gj 2).map jK).rootMultiplicity x) (max 1 (((D.gj 1).map jK).rootMultiplicity x))))/2 else 0
def aA0 (D:kA) (x:L) (R:ℕ):ℕ:=
 if Valid D x 0 then 4*R else light D x R
def bGn (D:kA) (x:L) (GO:ℕ):ℕ:=
 if ((D.gj 1).map jK).rootMultiplicity x=1/\GO<=45 then min 10 (GO-25) else 0
lemma cNO (D:kA) (x:L) (GO:ℕ):bGn D x GO<=10:=by
 unfold bGn;split_ifs <;> omega
def cash (D:kA) (x:L) (R GO:ℕ):ℕ:=
 R+aA0 D x R+bGn D x GO-GO
lemma f0t (D:kA) (x:L) {R GO:ℕ} (h:25<=GO):cash D x R GO<=5*R:=by
 have:=cNO D x GO
 unfold cash aA0 light
 split_ifs<;>omega
lemma lki {D:kA} {x:L} {O R GO:ℕ} (h:Valid D x O) (a:25<=GO) (c:0<O\/R≠5\/0<((D.gj 2).map jK).rootMultiplicity x\/27<=GO):
 5*(R:ℤ)+19+(if ((D.gj 2).map jK).rootMultiplicity x≠1 then 10 else 0)-2*GO-20*O-15*min (((D.gj 2).map jK).rootMultiplicity x:ℤ) (max 1 (((D.gj 1).map jK).rootMultiplicity x:ℤ))<=2*(cash D x R GO:ℤ):=by
 have z:∃u,Valid D x u:=⟨O,h⟩
 have b:=Nat.find_min' z h
 rw[cash,aA0,light,dif_pos z]
 split_ifs<;>omega
lemma iEB {D:kA} {x:L} {R GO:ℕ} (h:Valid D x 0):
 5*(R:ℤ)-GO<=(cash D x R GO:ℤ):=by
 rw[cash,aA0,ite_eq_left h]
 omega
lemma lhE (D:kA) (x:L) (R:ℕ):
 aA0 D x R=0\/(Valid D x 0/\aA0 D x R<=4*R)\/∃O,0<O/\Valid D x O /\
 2*aA0 D x R+20*O+15*min (((D.gj 2).map jK).rootMultiplicity x) (max 1 (((D.gj 1).map jK).rootMultiplicity x))<=3*R+20+(if ((D.gj 2).map jK).rootMultiplicity x≠1 then 10 else 0):=by
 by_cases zero:aA0 D x R=0
 ·exact .inl zero
 right
 by_cases v:Valid D x 0
 ·left;exact⟨v,by simp[aA0,v]⟩
 right
 by_cases a:∃u,Valid D x u
 ·have n:Nat.find a≠0:=by
   intro e
   exact v (e ▸ Nat.find_spec a)
  refine⟨_,by exact Nat.pos_of_ne_zero n,Nat.find_spec a,?_⟩
  rw[aA0,ite_eq_right v,light,dif_pos a] at zero ⊢
  split_ifs at *<;>omega
 simp[aA0,light,a,v] at zero
end
section
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "W" => FractionRing F[X]
local notation "∂" => rationalDerivative
lemma zw (a b c p q P U:W) (l:q≠0)
 (g:∂ (a*b)=q^2) (k:∂ (a*c)=p^2)
 (j:U*∂ (a*P^4+b*P^2+c)=(a*P^4+b*P^2+c)*∂ U):
 (b*(P+p/q))^2*(q^2*U)=(a*P^4+b*P^2+c)*b*(q^2*U+a*∂ (b*U)):=by
 let h:=a*P^4+b*P^2+c
 have z:(b*(P+p/q))^2*(q^2*U)=b^2*((q*P+p)^2*U):=by
  field_simp
 have d:∂ (a*h)=(q*P+p)^2:=by
  rw[show a*h=(a*P^2)^2+(a*b)*P^2+a*c by dsimp[h];ring,
   ufR,ufR,uhJ,TA,
   g,k,uhJ,mul_zero,add_zero,zero_add,add_pow_char _ _ 2,mul_pow]
 have e:(q*P+p)^2*U=h*∂ (a*U):=by
  rw[<-d,TA,TA]
  change U*∂ h=h*∂ U at j
  linear_combination a*j
 have f:q^2*U+a*∂ (b*U)=b*∂ (a*U):=by
  rw[<-g,TA,TA,TA]
  linear_combination (norm:=ring) a*U*(CharTwo.add_self_eq_zero (∂ b))
 rw[z,e,f]
 dsimp[h]
 ring
lemma eKU (a b c P V:W):
 a*V^4+b*V^2+c=(a*P^4+b*P^2+c)+b*(V+P)^2+a*(V+P)^4:=by
 rw[show (V+P)^4=((V+P)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination -(a*P^4+b*P^2)*(CharTwo.add_self_eq_zero (1:W))
lemma hyu (b V P p q:W):
 ∂ (b*(V+p/q))=∂ (b*(V+P))+∂ (b*(P+p/q)):=by
 rw[<-ufR,<-mul_add,add_assoc,<-add_assoc P P,CharTwo.add_self_eq_zero,zero_add]
lemma kjD (x:F) {a b h v U:W} (f:a≠0) (g:b≠0) (o:h≠0) (k:v≠0)
 (d:v=h+b*U^2+a*U^4) (j:ord x v<ord x h):
 U≠0/\(ord x b+2*ord x U<=ord x v\/ord x a+4*ord x U<=ord x v):=by
 have c:U≠0:=by
  intro z
  simp[z] at d
  rw[d] at j
  exact lt_irrefl _ j
 refine⟨c,?_⟩
 have n:=mul_ne_zero g (pow_ne_zero 2 c)
 have m:=mul_ne_zero f (pow_ne_zero 4 c)
 have t:h+b*U^2+a*U^4≠0:=d▸k
 have e:h+b*U^2=0\/min (ord x h) (ord x (b*U^2))<=ord x (h+b*U^2):=by
  by_cases z:h+b*U^2=0
  ·exact .inl z
  exact .inr (uhn x z (.inr le_rfl) (.inr le_rfl))
 have l:=uhn x t e (.inr le_rfl)
 rw[<-d,sC x g (pow_ne_zero 2 c),sC x f (pow_ne_zero 4 c),
  tI x c,tI x c] at l
 norm_num only[Nat.cast_ofNat] at l
 omega
lemma bound (x:F) {a b c V P p q:W} (B:a≠0) (v:b≠0) (o:q≠0)
 (N:∂ (a*b)=q^2) (Q:∂ (a*c)=p^2)
 (S:(V+P)*∂ (a*P^4+b*P^2+c)=(a*P^4+b*P^2+c)*∂ (V+P))
 (y:a*P^4+b*P^2+c≠0) (vn:a*V^4+b*V^2+c≠0)
 (n:∂ (b*(V+p/q))≠0) (O:ℤ)
 (i:ord x (a*V^4+b*V^2+c)<=O\/ord x (a*V^4+b*V^2+c)+ord x b<=2*O) (ds:ord x (∂ (b*(V+p/q)))<O)
 (rb:4*ord x q-2*ord x a+ord x (a*V^4+b*V^2+c)-ord x b+4*ord x (∂ (b*(V+p/q)))+3<=6*O)
 (ra:8*ord x q-5*ord x a+ord x (a*V^4+b*V^2+c)+8*ord x (∂ (b*(V+p/q)))+5<=12*O):
 ord x (a*P^4+b*P^2+c)<=O\/ord x (a*P^4+b*P^2+c)+ord x b<=2*O \/
 (∂ (b*(V+P))≠0/\ord x (∂ (b*(V+P)))<O):=by
 by_cases m:ord x (a*P^4+b*P^2+c)<=O
 ·exact .inl m
 by_cases f:ord x (a*P^4+b*P^2+c)+ord x b<=2*O
 ·exact .inr (.inl f)
 right;right
 by_contra u
 let h:=a*P^4+b*P^2+c
 let U:=V+P
 let e:=b*(P+p/q)
 have w:∂ (b*U)=0\/O<=ord x (∂ (b*U)):=by
  by_cases z:∂ (b*U)=0
  ·exact .inl z
  exact .inr (le_of_not_gt fun t=>u ⟨z,t⟩)
 obtain⟨J,up⟩:=kjD x B v y vn (eKU a b c P V) (by clear*-i m f;omega)
 have D:=mul_ne_zero (pow_ne_zero 2 o) J
 let d:ℤ:=ord x (∂ (b*(V+p/q)))
 have k:d<O:=ds
 have la:a*∂ (b*U)=0\/ord x a+O<=ord x (a*∂ (b*U)):=by
  by_cases z:∂ (b*U)=0
  ·exact .inl (by rw[z,mul_zero])
  right
  rw[sC x B z]
  have lo:=w.resolve_left z
  clear*-lo
  omega
 have M:2*(d+1)+ord x (q^2*U)<=3*O+ord x a:=by
  rw[sC x (pow_ne_zero 2 o) J,tI x o]
  norm_num only[Nat.cast_ofNat]
  unfold d
  clear*-up rb ra
  omega
 have C:∂ e≠0:=by
  intro t
  rw[hyu b V P,show ∂ (b*(P+p/q))=0 from t,add_zero] at ds n
  exact not_le.mpr ds (w.resolve_left n)
 have s:e≠0:=fun z=>C (by rw[z,umm])
 have A:e^2*(q^2*U)=h*b*(q^2*U+a*∂ (b*U)):=zw a b c p q P U o N Q S
 have H:q^2*U+a*∂ (b*U)≠0:=by
  intro z
  rw[z,mul_zero] at A
  exact mul_ne_zero (pow_ne_zero 2 s) D A
 have g:=uhn x H (.inr le_rfl) la
 have r:=congrArg (ord x) A
 rw[sC x (pow_ne_zero 2 s) D,tI x s,sC x (mul_ne_zero y v) H,sC x y v] at r
 norm_num only[Nat.cast_ofNat] at r
 have lg:d+2<=ord x e:=by
  change ¬ord x h+ord x b<=2*O at f
  simp only[h,U,d,min_def] at f M r g k ⊢
  clear*-f M r g k
  split_ifs at g <;> omega
 have wa:=usS x s C (d+2) lg
 have T:d+1<=ord x (∂ e):=by omega
 have R:∂ (b*U)=0\/d+1<=ord x (∂ (b*U)):=by
  exact w.imp_right fun hh=>by omega
 have j:ord x (∂ (b*(V+p/q)))=d:=rfl
 rw[hyu b V P] at n j
 have l:=uhn x n R (.inr T)
 rw[j,min_self] at l
 omega
