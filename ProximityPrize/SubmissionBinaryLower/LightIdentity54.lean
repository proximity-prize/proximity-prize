import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalResultantOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSourceOrders6407
set_option Elab.async false
set_option linter.all false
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
inductive ZR
 | Apr | high | exception | three | one | zero
def ZR.isNode:ZR->ℤ
 | .Apr=>0
 | _=>1
def ZR.lowAllowance:ZR->ℤ
 | .one | .zero=>1
 | _=>0
def ZR.threeCredit:ZR->ℤ
 | .three=>1
 | _=>0
inductive BYj (D:Mt) (x:L):ZR->Prop
 | Apr (away:¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):BYj D x .Apr
 | high (i:I) (BTm:x=jK (BinaryIRSProfile.domain i)) (two:D.k i=2)
   (regular:¬EGB D i):BYj D x .high
 | exception (i:I) (BTm:x=jK (BinaryIRSProfile.domain i)) (ZJ:EGB D i):
   BYj D x .exception
 | three (i:I) (BTm:x=jK (BinaryIRSProfile.domain i)) (three:D.k i=3):BYj D x .three
 | one (i:I) (BTm:x=jK (BinaryIRSProfile.domain i)) (one:D.k i=1):BYj D x .one
 | zero (i:I) (BTm:x=jK (BinaryIRSProfile.domain i)) (zero:D.k i=0):BYj D x .zero
theorem ujT (D:Mt) (Kw:∀ j,D.k j<=3) (site:L):
  ∃ kind,BYj D site kind:=by
 by_cases n:∃ j:I,site=jK (BinaryIRSProfile.domain j)
 .obtain ⟨j,jx⟩:=n
  have a:=Kw j
  have kinds:D.k j=0\/D.k j=1\/D.k j=2\/D.k j=3:=by omega
  rcases kinds with k|k|k|k
  .exact ⟨.zero,.zero j jx k⟩
  .exact ⟨.one,.one j jx k⟩
  .by_cases ex:EGB D j
   .exact ⟨.exception,.exception j jx ex⟩
   .exact ⟨.high,.high j jx k ex⟩
  .exact ⟨.three,.three j jx k⟩
 .exact ⟨.Apr,.Apr n⟩
theorem u3I {D:Mt} {j:I} {x:L}
  (jx:x=jK (BinaryIRSProfile.domain j)):
  oM D x=(if D.k j<2 then 1 else 0):=by
 unfold oM
 have e:x∈uxJ D↔D.k j<2:=by
  constructor
  .intro UZ
   obtain ⟨i,im,ix⟩:=Finset.mem_map.mp UZ
   have ix':jK (BinaryIRSProfile.domain i)=x:=ix
   rw[jx] at ix'
   have ij:=BinaryIRSProfile.domain.injective ((jK).injective ix')
   subst i
   exact (Finset.mem_filter.mp im).2
  .intro l
   exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩,jx.symm⟩
 simp only[e]
theorem BYj.site_values {D:Mt} {x:L} {kind:ZR}
  (site:BYj D x kind):
  ord x (ext (KT LY))=kind.isNode/\
  oM D x=kind.lowAllowance/\udQ D x=kind.threeCredit:=by
 cases site with
 | Apr n=>
  have i0:oM D x=0:=by
   unfold oM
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
structure lI where
 leading:ℤ
 middle:ℤ
 AVK:ℤ
 Ajb:ℤ
 Np:ℤ
 AUI:ℤ
 RE:ℤ
 AGU:ℤ
 oA:ℤ
 BW7:ℤ
 Bra:ℤ
 W4:ℤ
 AI5:ℤ
 Aiw:ℤ
 ABa:ℤ
 kU:ℤ
 AOs:ℤ
 tE:ℤ
 BMB:ℤ
 BQf:ℤ
 BYk:ℤ
 Xq:ℤ
 BmC:ℤ
 Akp:ℤ
namespace lI
def ATJ (n:lI):ℤ:=(n.AGU+1)/2
def AXk (n:lI) (A1e:ℤ):ℤ:=
 (max 0 (n.AI5-n.ATJ-n.middle-A1e)+1)/2
def FlJ (n:lI):ℤ:=n.Bra-n.oA
end lI
namespace lI
def BQj (n:lI):ℤ:=n.Np+n.AOs-n.ABa
end lI
structure AIk (kind:ZR) (n:lI):Prop where
 BL8:0<=n.leading
 Avg: -kind.lowAllowance<=n.middle
 uiX: -kind.lowAllowance<=n.AVK
 BmB:0<=n.Ajb
 Awx:0<=n.Np
 AmB:0<=n.AOs
 BFv:0<=n.kU
 EVr:0<=n.BW7
 A1b:0<=n.ABa
 Bxn:0<=n.AGU
 CQ7:n.AGU<=2*n.AI5
 A1c:n.AUI=0\/n.AUI=1
 A7M:n.RE=0\/n.RE=1
 A0I:n.leading+n.middle=2*n.AVK+n.AUI
 Zd:n.AVK=2*n.Aiw+n.RE
 tX:n.AI5=n.AVK+2*n.Ajb
 CcU:2*n.ATJ-2*kind.lowAllowance<=n.oA
 CLx:n.Bra<=max 0 (2*n.AGU-n.AI5)+2*kind.lowAllowance
 EGZ:n.ATJ>n.AI5-n.AGU ->
  n.AI5-n.AGU-kind.lowAllowance-n.leading=2*n.W4
 B84:n.Ajb-kind.lowAllowance-n.W4-
  n.AXk kind.lowAllowance<=n.BW7
 umD:n.BW7=n.Aiw+2*n.ABa
 DZf:min (n.Ajb+n.kU) (n.Np+n.AOs)<=n.ABa
 DO0:min n.ABa (n.Np+n.AOs)<=n.Ajb+n.kU
 LEB:min n.ABa (n.Ajb+n.kU)<=n.Np+n.AOs
 Cfw:n.BYk=n.BQf-n.AVK-n.Ajb
 BJv:n.BYk=n.ABa+(n.W4-n.Np)
 det_eq:n.oA=2*n.tE
 CCq:n.BMB=n.leading+2*n.W4
 Cwn:min n.tE n.BQf<=n.BMB
 Epa:min n.BMB n.BQf<=n.tE
 DO5:min n.tE n.BMB<=n.BQf
 XC:n.Bra=-(n.AVK+2*n.BYk)
 AmH:n.Xq=n.Aiw+n.ABa
 CNO:n.BmC=n.tE-2*n.Xq
 BTx:n.Akp=n.oA+n.W4-n.Np
 A3N:n.Np=0\/n.kU=0
 D1V:kind.isNode=1→n.AUI=(if 0<n.Ajb then 1 else 0)
 BO2:kind.isNode=1→n.RE=(if 0<n.Np then 1 else 0)
 EV3:kind.isNode=0->0<n.Np→n.RE=0
 HR9: -(max (n.leading+3*kind.lowAllowance)
  (max (4*n.AGU+4*kind.lowAllowance-kind.isNode)
   (2*n.AGU+n.leading+2*kind.lowAllowance-n.middle)))<=
   n.RE+4*(n.W4-n.Np)
 HR8:0<n.AGU ->
  min (3*(kind.isNode-kind.lowAllowance))
   (min (n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.AGU)
    (n.leading+3*kind.isNode+n.RE+4*(n.W4-n.Np)))<=
   n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.AGU
 OSm:kind.isNode=1 ->
  -(max (n.leading+3*kind.lowAllowance)
   (max (4*n.AGU+4*kind.lowAllowance-kind.isNode)
    (2*n.AGU+n.leading+2*kind.lowAllowance-n.middle)))<=4*n.W4
 AEc:min n.ATJ (n.AI5-n.AGU)-kind.lowAllowance<=
  n.leading+2*n.W4
 FkX:kind=.high→n.leading=0
 GRP:kind=.exception->1<=n.leading
 CWL:kind=.three→n.leading=1
 DPA:kind=.three->2<=n.middle
 IaA:kind.isNode=1 ->
  (kind=.high\/kind=.exception\/kind=.three)->11<=11+n.leading+n.RE+4*n.Akp
 FkH:kind=.zero->0<=11+n.leading+n.RE+4*n.Akp
 GRj:kind=.three->29<=11+n.leading+n.RE+4*n.Akp
 GR4:kind=.one->1<=11+n.leading+n.RE+4*n.Akp
 GRK:kind=.three→n.AGU+4<=2*n.AI5
noncomputable def Ym.AFC.pointNumbers
  {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:A.AFC B r) (x:L) (m:ℤ):lI where
 leading:=ord x (ext (KT (D.gj 2)))
 middle:=ord x (ext (KT (D.gj 1)))-ord x (ext (KT LY))
 AVK:=ord x (ext A.Ow.next)
 Ajb:=ord x (ext (KT A.G))
 Np:=ord x (ext (KT (A.WT B)))
 AUI:=ord x (ext (KT A.Y))
 RE:=ord x (ext (KT (ACN (C A.eta) B.num B.den)))
 AGU:=m
 oA:=ord x (ext (udG p q r))
 BW7:=ord x (ext A.P)
 Bra:= -ord x (ext (ud5 s q r))
 W4:=ord x (ext R)
 AI5:=ord x (ext (KT q))
 Aiw:=ord x (ext B.next)
 ABa:=ord x (ext (A.BGx B))
 kU:=ord x (ext (KT B.den))
 AOs:=ord x (ext (KT A.Ow.den))
 tE:=ord x (ext A.AY2)
 BMB:=ord x (ext A.DzI)
 BQf:=ord x (ext (A.AY2+A.DzI))
 BYk:=ord x (ext A.phi)
 Xq:=ord x (ext (A.AZE B))
 BmC:=ord x (ext (A.BAv B))
 Akp:=ord x (ext data.S)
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
private theorem nz (p:K[X]) (h:p≠0):KT p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
private theorem L5 (m i c k:ℤ) (c0:0<=c)
  (h:2*m-2*i+4*c<=k):2*m-2*i<=k:=by omega
theorem Ym.AFC.point_rows {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:A.AFC B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  {kind:ZR} (AGx:BYj D x kind):
  ∃ m,AIk kind (data.pointNumbers x m):=by
 obtain ⟨y,e,m,site,me,FyA,bh,ol,factor,CE7,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  IEa A B p0 bn qn r p2 q2 r2 data.A3X Tn data norm width Kw ADn x
 let n:=data.pointNumbers x m
 obtain ⟨me',allow,three⟩:=AGx.site_values
 have en:e=kind.isNode:=me.symm.trans me'
 subst e
 obtain ⟨xxEq,vEq,kEq,scEq,jEq,fwEq,fwEq',qEq,lossEq,tri,wpC,_,_⟩:=data.order_rows qn p0 q2 r2 x
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let H:=ext ((D.f1.map KT).eval (iV s))
 let M:=ext (KT LY)
 let L8:=ext (KT (A.AFX B))
 let AIv:=ext R
 let tP:=ext T
 let W:=AIv^4+M*tP^4
 have OJ (u:K[X]):0<=ord x (ext (KT u)):=by rw[ucj];positivity
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have L6:AIv≠0:=(_root_.map_ne_zero ext).mpr data.A3X
 have L7:tP≠0:=(_root_.map_ne_zero ext).mpr Tn
 have MN:LY≠0:=fun z=>by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega
 have mn:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ MN)
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.B07 B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.Cpz)) eq.symm
 have K8:0<=n.ABa:=by
  change 0<=ord x (ext (A.BGx B))
  unfold Ym.BGx
  rw[map_mul,Tp x ((_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.AoP)))
   ((_root_.map_ne_zero ext).mpr (nz _ data.Cpz)),uiZ,zero_add]
  exact OJ _
 have K7:0<=udQ D x:=by unfold udQ;split<;>decide
 have K9:2*n.ATJ-2*kind.lowAllowance<=n.oA:=by
  have hh:=L5 _ _ _ _ K7 kC
  rw[allow] at hh
  exact hh
 have K4:=(data.source_orders x)
 have Kj:n.BYk=n.ABa+(n.W4-n.Np):=by
  change n.BYk=n.ABa+n.W4-n.Np at fwEq'
  linarith only[fwEq']
 have K6:=data.resultant_order p2 q2 r2 x
 have K2:ord x (ext (KT D.APd))=11*kind.isNode+n.leading+n.RE+
   4*n.Akp:=by
  rw[me'] at K6
  exact K6
 obtain ⟨Hn,hSlope⟩:=data.F9v x
 change H≠0 at Hn
 change ord x H=n.leading+3*ord x M+n.RE+4*(n.W4-n.Np) at hSlope
 have HXA:ord x H=n.leading+3*kind.isNode+n.RE+
   4*(n.W4-n.Np):=by rwa [me'] at hSlope
 have Gbf:H=(a*M^3)*W:=by
  have eq:H/a=M^3*AIv^4+M^4*tP^4:=by
   simpa only [H,a,M,AIv,tP,map_mul,map_pow,map_add,map_div₀] using congrArg ext norm
  have hh:=(div_eq_iff an).mp eq
  unfold W
  rw[hh]
  ring
 have Wn:W≠0:=fun h=>Hn (by rw[Gbf,h,mul_zero])
 have D4E:ord x W=n.RE+4*(n.W4-n.Np):=by
  have wh:=congrArg (ord x) Gbf
  rw[Tp x (mul_ne_zero an (pow_ne_zero 3 mn)) Wn,Tp x an (pow_ne_zero 3 mn),
   Vj x mn,me'] at wh
  change ord x H=n.leading+3*kind.isNode+ord x W at wh
  linarith only[HXA,wh]
 let GWx:=max (n.leading+3*kind.lowAllowance)
  (max (4*n.AGU+4*kind.lowAllowance-kind.isNode)
   (2*n.AGU+n.leading+2*kind.lowAllowance-n.middle))
 have K5: -GWx<=ord x W:=by
  rw[allow] at wL
  unfold GWx
  dsimp only[n,Ym.AFC.pointNumbers]
  simpa only [me'] using wL
 have Uu (hm:0<n.AGU):
   min (3*(kind.isNode-kind.lowAllowance))
    (min (n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.AGU)
     (n.leading+3*kind.isNode+n.RE+4*(n.W4-n.Np)))<=
    n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.AGU:=by
  let V:=ext (iV s+KT (C y))
  let c:=ext (KT (D.f1.eval (C y)))
  obtain ⟨vn,vo⟩:=pos hm
  change V≠0 at vn
  change ord x V=ord x M-oM D x-n.AGU at vo
  rw[me',allow] at vo
  have eq:H=a*V^4+b*V^2+c:=by
   simpa only [H,a,b,V,c,map_add,map_mul,map_pow] using
    congrArg ext (Mr4 s y)
  rw[me',allow] at cO
  have hh:=S2S x an bn' vn Hn eq (3*(kind.isNode-kind.lowAllowance)) cO
  rw[vo,HXA] at hh
  have ag:ord x a+4*(kind.isNode-kind.lowAllowance-n.AGU)=
    n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.AGU:=by
   change n.leading+4*(kind.isNode-kind.lowAllowance-n.AGU)=_
   ring
  have bg:ord x b+2*(kind.isNode-kind.lowAllowance-n.AGU)=
    n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.AGU:=by
   dsimp only[n,Ym.AFC.pointNumbers]
   rw[<-me']
   change ord x b+_=_
   ring
  rwa [ag,bg] at hh
 refine ⟨m,{
  BL8:=FyA
  Avg:=?_
  uiX:=?_
  BmB:=OJ _
  Awx:=OJ _
  AmB:=OJ _
  BFv:=OJ _
  EVr:=A.G1w bn x Pn
  A1b:=K8
  Bxn:=m0
  CQ7:=by
   change n.AGU+4*udQ D x<=2*n.AI5 at mθ
   linarith only[mθ,K7]
  A1c:=yB
  A7M:=zB
  A0I:=?_
  Zd:=oB
  tX:=CE7
  CcU:=K9
  CLx:=?_
  EGZ:=?_
  B84:=?_
  umD:=data.cross_order x
  DZf:=wpC.1
  DO0:=?_
  LEB:=?_
  Cfw:=fwEq
  BJv:=Kj
  det_eq:=kEq
  CCq:=jEq
  Cwn:=tri.2.1
  Epa:=tri.2.2
  DO5:=tri.1
  XC:=lossEq
  AmH:=xxEq
  CNO:=vEq
  BTx:=scEq
  A3N:=K4.1
  D1V:=fun h=>(nodes (me'.trans h)).1
  BO2:=fun h=>(nodes (me'.trans h)).2
  EV3:=?_
  HR9:=?_
  HR8:=Uu
  OSm:=?_
  AEc:=?_
  FkX:=?_
  GRP:=?_
  CWL:=?_
  DPA:=?_
  IaA:=?_
  FkH:=?_
  GRj:=?_
  GR4:=?_
  GRK:=?_
 }⟩
 .rw[allow] at bh
  simpa only [n,Ym.AFC.pointNumbers,me'] using bh
 .rw[allow] at ol
  exact ol
 .simpa only [n,Ym.AFC.pointNumbers,me'] using factor
 .rw[allow] at uC
  exact uC
 .rw[allow] at polar
  exact polar
 .rw[allow] at payer
  simpa only [lI.AXk,lI.ATJ,n,
   Ym.AFC.pointNumbers,me'] using payer
 .rw[min_comm]
  exact wpC.2.2
 .rw[min_comm]
  exact wpC.2.1
 .intro e
  exact K4.2.2 (me'.trans e)
 .rw[<-D4E]
  exact K5
 .intro h
  exact S2P x L6 L7 mn (me'.trans h) _ K5
 .rw[allow] at polarLower
  exact polarLower
 .intro h
  subst kind
  cases AGx with
  | high j jx two reg=>
   have h:=M5g j two x jx
   rw[if_neg reg] at h
   exact h
 .intro h
  subst kind
  cases AGx with
  | exception j jx ex=>
   have h:=M5g j ex.1 x jx
   rw[if_pos ex] at h
   exact h
 .intro h
  subst kind
  cases AGx with
  | three j jx th=>exact S2M j th (ADn j) x jx
 .intro h
  subst kind
  cases AGx with
  | three j jx th=>
   change 2<=ord x b-ord x M
   rw[me']
   exact S2O j th bn x jx
 .intro h knd
  rw[h,mul_one] at K2
  rw[<-K2]
  rcases knd with hh|hh|hh<;>subst kind
  .cases AGx with
   | high j jx two reg=>
    have t:=HCk (D:=D) j x jx
    rwa [two] at t
  .cases AGx with
   | exception j jx ex=>
    have t:=HCk (D:=D) j x jx
    rwa [ex.1] at t
  .cases AGx with
   | three j jx th=>
    have t:=HCk (D:=D) j x jx
    rw[th] at t
    exact le_trans (by decide:(11:ℤ)<=29) t
 .intro h
  subst kind
  change ord x (ext (KT D.APd))=11+n.leading+n.RE+4*n.Akp at K2
  rw[<-K2]
  exact OJ _
 .intro h
  subst kind
  change ord x (ext (KT D.APd))=11+n.leading+n.RE+4*n.Akp at K2
  rw[<-K2]
  cases AGx with
  | three j jx th=>
   have u:=HCk (D:=D) j x jx
   rwa [th] at u
 .intro h
  subst kind
  change ord x (ext (KT D.APd))=11+n.leading+n.RE+4*n.Akp at K2
  rw[<-K2]
  cases AGx with
  | one j jx th=>
   have u:=HCk (D:=D) j x jx
   rwa [th] at u
 .intro h
  subst kind
  cases AGx with
  | three j jx th=>
   have tc:udQ D x=1:=by
    rw[upg D j x jx,if_pos th]
   change n.AGU+4*udQ D x<=2*n.AI5 at mθ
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
attribute [local irreducible] LY
noncomputable section
namespace uct
section
def form (p:K[X][X]) (P:EL):EL:=((p.map KT).map ext).eval P
def Bit (D:Mt) (P:EL):EL:=
 ext (KT (D.f0.coeff 2))+Ou (ext (KT (D.gj 1))*P)
def uw5 (D:Mt) (x:L):ℕ:=
 (3*(((LY.map jK).rootMultiplicity x):ℤ)+udQ D x-2*oM D x).toNat
def Valid (D:Mt) (x:L) (O:ℕ):Prop:=
 uw5 D x<=max 1 O/\D.gj 1≠0/\
 ∀P:EL,form D.f1 P≠0->form D.f0 P=form D.f1 P*Ou P->
 ord x (form D.f1 P)<=O \/
 ord x (form D.f1 P)+ord x (ext (KT (D.gj 1)))<=2*O \/
 (Bit D P≠0/\ord x (Bit D P)<O)
def At3 (D:Mt) (x:L) (R:ℕ):ℕ:=
 if h:∃O,Valid D x O then (3*R+20+(if ((D.gj 2).map jK).rootMultiplicity x≠1 then 10 else 0)-(20*Nat.find h+15*min (((D.gj 2).map jK).rootMultiplicity x) (max 1 (((D.gj 1).map jK).rootMultiplicity x))))/2 else 0
def Ba7 (D:Mt) (x:L) (R:ℕ):ℕ:=
 if Valid D x 0 then 4*R else At3 D x R
def EGx (D:Mt) (x:L) (vZ:ℕ):ℕ:=
 if ((D.gj 1).map jK).rootMultiplicity x=1/\ vZ<=45 then min 8 (vZ-25) else 0
theorem A0N (D:Mt) (x:L) (vZ:ℕ):EGx D x vZ<=8:=by
 unfold EGx;split_ifs<;>omega
def O7 (D:Mt) (x:L) (R vZ:ℕ):ℕ:=
 R+Ba7 D x R+EGx D x vZ-vZ
theorem LP9 (D:Mt) (x:L) {R vZ:ℕ} (h:25<=vZ):O7 D x R vZ<=5*R:=by
 have:=A0N D x vZ
 unfold O7 Ba7 At3
 split_ifs<;>omega
theorem Rkq {D:Mt} {x:L} {O R vZ:ℕ} (h:Valid D x O) (hd:25<=vZ) (ok:0<O\/R≠5\/0<((D.gj 2).map jK).rootMultiplicity x\/27<=vZ):
 5*(R:ℤ)+19+(if ((D.gj 2).map jK).rootMultiplicity x≠1 then 10 else 0)-2*vZ-20*O-15*min (((D.gj 2).map jK).rootMultiplicity x:ℤ) (max 1 (((D.gj 1).map jK).rootMultiplicity x:ℤ))<=2*(O7 D x R vZ:ℤ):=by
 have z:∃u,Valid D x u:=⟨O,h⟩
 have lo:=Nat.find_min' z h
 rw[O7,Ba7,At3,dif_pos z]
 split_ifs<;>omega
theorem OhT {D:Mt} {x:L} {R vZ:ℕ} (h:Valid D x 0):
 5*(R:ℤ)-vZ<=(O7 D x R vZ:ℤ):=by
 rw[O7,Ba7,ite_eq_left h]
 omega
theorem RiP (D:Mt) (x:L) (R:ℕ):
 Ba7 D x R=0\/(Valid D x 0/\Ba7 D x R<=4*R)\/∃O,0<O/\Valid D x O/\
 2*Ba7 D x R+20*O+15*min (((D.gj 2).map jK).rootMultiplicity x) (max 1 (((D.gj 1).map jK).rootMultiplicity x))<=3*R+20+(if ((D.gj 2).map jK).rootMultiplicity x≠1 then 10 else 0):=by
 by_cases zero:Ba7 D x R=0
 .exact .inl zero
 right
 by_cases v:Valid D x 0
 .left;exact ⟨v,by simp[Ba7,v]⟩
 right
 by_cases ex:∃u,Valid D x u
 .have n:Nat.find ex≠0:=by
   intro e
   exact v (e ▸ Nat.find_spec ex)
  refine ⟨_,by exact Nat.pos_of_ne_zero n,Nat.find_spec ex,?_⟩
  rw[Ba7,ite_eq_right v,At3,dif_pos ex] at zero ⊢
  split_ifs at*<;>omega
 simp[Ba7,At3,ex,v] at zero
end
section
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "W" => FractionRing F[X]
local notation "∂" => Ou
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
  rw[<-d,ugO,ugO]
  change U*∂ h=h*∂ U at eq
  linear_combination a*eq
 have f:q^2*U+a*∂ (b*U)=b*∂ (a*U):=by
  rw[<-ab,ugO,ugO,ugO]
  linear_combination (norm:=ring) a*U*(CharTwo.add_self_eq_zero (∂ b))
 rw[z,e,f]
 dsimp[h]
 ring
theorem Iub (a b c P V:W):
 a*V^4+b*V^2+c=(a*P^4+b*P^2+c)+b*(V+P)^2+a*(V+P)^4:=by
 rw[show (V+P)^4=((V+P)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination -(a*P^4+b*P^2)*(CharTwo.add_self_eq_zero (1:W))
theorem MpA (b V P p q:W):
 ∂ (b*(V+p/q))=∂ (b*(V+P))+∂ (b*(P+p/q)):=by
 rw[<-ufR,<-mul_add,add_assoc,<-add_assoc P P,CharTwo.add_self_eq_zero,zero_add]
theorem Ex6 (x:F) {a b h v U:W} (an:a≠0) (bn:b≠0) (hn:h≠0) (vn:v≠0)
 (ev:v=h+b*U^2+a*U^4) (hh:ord x v<ord x h):
 U≠0/\(ord x b+2*ord x U<=ord x v\/ord x a+4*ord x U<=ord x v):=by
 have un:U≠0:=by
  intro z
  simp[z] at ev
  rw[ev] at hh
  exact lt_irrefl _ hh
 refine ⟨un,?_⟩
 have bu:=mul_ne_zero bn (pow_ne_zero 2 un)
 have au:=mul_ne_zero an (pow_ne_zero 4 un)
 have t:h+b*U^2+a*U^4≠0:=ev▸vn
 have mid:h+b*U^2=0\/min (ord x h) (ord x (b*U^2))<=ord x (h+b*U^2):=by
  by_cases z:h+b*U^2=0
  .exact .inl z
  exact .inr (uhn x z (.inr le_rfl) (.inr le_rfl))
 have l:=uhn x t mid (.inr le_rfl)
 rw[<-ev,Tp x bn (pow_ne_zero 2 un),Tp x an (pow_ne_zero 4 un),
  Vj x un,Vj x un] at l
 norm_num only [Nat.cast_ofNat] at l
 omega
theorem bound (x:F) {a b c V P p q:W} (an:a≠0) (bn:b≠0) (qn:q≠0)
 (ab:∂ (a*b)=q^2) (ac:∂ (a*c)=p^2)
 (eq:(V+P)*∂ (a*P^4+b*P^2+c)=(a*P^4+b*P^2+c)*∂ (V+P))
 (hn:a*P^4+b*P^2+c≠0) (vn:a*V^4+b*V^2+c≠0)
 (dn:∂ (b*(V+p/q))≠0) (O:ℤ)
 (hv:ord x (a*V^4+b*V^2+c)<=O\/ord x (a*V^4+b*V^2+c)+ord x b<=2*O) (ds:ord x (∂ (b*(V+p/q)))<O)
 (rb:4*ord x q-2*ord x a+ord x (a*V^4+b*V^2+c)-ord x b+4*ord x (∂ (b*(V+p/q)))+3<=6*O)
 (ra:8*ord x q-5*ord x a+ord x (a*V^4+b*V^2+c)+8*ord x (∂ (b*(V+p/q)))+5<=12*O):
 ord x (a*P^4+b*P^2+c)<=O\/ord x (a*P^4+b*P^2+c)+ord x b<=2*O \/
 (∂ (b*(V+P))≠0/\ord x (∂ (b*(V+P)))<O):=by
 by_cases low:ord x (a*P^4+b*P^2+c)<=O
 .exact .inl low
 by_cases med:ord x (a*P^4+b*P^2+c)+ord x b<=2*O
 .exact .inr (.inl med)
 right;right
 by_contra KG
 let h:=a*P^4+b*P^2+c
 let U:=V+P
 let K3:=b*(P+p/q)
 have dl:∂ (b*U)=0\/O<=ord x (∂ (b*U)):=by
  by_cases z:∂ (b*U)=0
  .exact .inl z
  exact .inr (le_of_not_gt fun t=>KG ⟨z,t⟩)
 obtain ⟨un,up⟩:=Ex6 x an bn hn vn (Iub a b c P V) (by clear * - hv low med;omega)
 have qu:=mul_ne_zero (pow_ne_zero 2 qn) un
 let d:ℤ:=ord x (∂ (b*(V+p/q)))
 have ds':d<O:=ds
 have la:a*∂ (b*U)=0\/ord x a+O<=ord x (a*∂ (b*U)):=by
  by_cases z:∂ (b*U)=0
  .exact .inl (by rw[z,mul_zero])
  right
  rw[Tp x an z]
  have lo:=dl.resolve_left z
  clear * - lo
  omega
 have uq:2*(d+1)+ord x (q^2*U)<=3*O+ord x a:=by
  rw[Tp x (pow_ne_zero 2 qn) un,Vj x qn]
  norm_num only [Nat.cast_ofNat]
  unfold d
  clear * - up rb ra
  omega
 have nz:∂ K3≠0:=by
  intro t
  rw[MpA b V P,show ∂ (b*(P+p/q))=0 from t,add_zero] at ds dn
  exact not_le.mpr ds (dl.resolve_left dn)
 have zn:K3≠0:=fun z=>nz (by rw[z,umm])
 have id:K3^2*(q^2*U)=h*b*(q^2*U+a*∂ (b*U)):=zw a b c p q P U qn ab ac eq
 have rn:q^2*U+a*∂ (b*U)≠0:=by
  intro z
  rw[z,mul_zero] at id
  exact mul_ne_zero (pow_ne_zero 2 zn) qu id
 have add:=uhn x rn (.inr le_rfl) la
 have r:=congrArg (ord x) id
 rw[Tp x (pow_ne_zero 2 zn) qu,Vj x zn,Tp x (mul_ne_zero hn bn) rn,Tp x hn bn] at r
 norm_num only [Nat.cast_ofNat] at r
 have lg:d+2<=ord x K3:=by
  change ¬ord x h+ord x b<=2*O at med
  simp only [h,U,d,min_def] at med uq r add ds' ⊢
  clear * - med uq r add ds'
  split_ifs at add<;>omega
 have zlo:=usS x zn nz (d+2) lg
 have hi:d+1<=ord x (∂ K3):=by omega
 have du:∂ (b*U)=0\/d+1<=ord x (∂ (b*U)):=by
  exact dl.imp_right fun hh=>by omega
 have deq:ord x (∂ (b*(V+p/q)))=d:=rfl
 rw[MpA b V P] at dn deq
 have l:=uhn x dn du (.inr hi)
 rw[deq,min_self] at l
 omega
