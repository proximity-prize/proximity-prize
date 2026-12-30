import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
set_option Elab.async false
set_option linter.all false
section UnitFourthJetChargeValue49
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
section
open ucD.Jet49
def u02 (R c p i:ℕ):ℕ:=
 if p=0 then 0 else 5*R-(100*c+44*p+min (14*p) 28+7*i)
def uhB (D:Mt) (r Qw:K[X]) (v:L):=
 max (uqw v ((D.gj 2).map jK) ((D.gj 1).map jK) (rootMultiplicity v (D.APd.map jK))
  (34+11*rootMultiplicity v (LY.map jK)+31*(oM D v).toNat+
   20*rootMultiplicity v (r.map jK)+8*rootMultiplicity v (Qw.map jK))
  (9*rootMultiplicity v (Qw.map jK)))
  (max (if rootMultiplicity v (r.map jK)=0/\rootMultiplicity v (Qw.map jK)=0/\
     rootMultiplicity v (LY.map jK)=0 then
   uoT v (rootMultiplicity v (D.APd.map jK)) ((D.gj 2).map jK)
    ((D.gj 1).map jK) ((D.f0.coeff 2).map jK)
  else u02 (rootMultiplicity v (D.APd.map jK)) (rootMultiplicity v (r.map jK))
   (rootMultiplicity v (Qw.map jK)) (oM D v).toNat)
   (if rootMultiplicity v (r.map jK)=0/\rootMultiplicity v (Qw.map jK)=0 then
    uct.O7 D v (rootMultiplicity v (D.APd.map jK))
     (25+20*rootMultiplicity v (LY.map jK)+21*(oM D v).toNat)
    else 0))
theorem RV4 {d u ADK src mode det dir r0 r1 ds:ℤ} {p h a o:ℕ}
  (dm:det=2*d) (dr:dir=det+u-r0) (ln:0<=ADK) (sn:0<=src) (b0:0<=mode)
  (ro:(p:ℤ)=11*(h:ℤ)+ADK+src+4*dir)
  (rr:r1=0\/r1=ADK) (sel:ds=r0-u):
  8*(d-2*(a:ℤ)-(o:ℤ))-4*(ds+(a:ℤ))+r1-34-31*mode<=
  ((p-(34+11*h+31*mode.toNat+20*a+8*o):ℕ):ℤ):=by
 omega
def ujD (D:Mt) (r Qw:K[X]):=
 ∑v∈(D.APd.map jK).roots.toFinset,uhB D r Qw v
theorem usT (D:Mt) (r Qw:K[X]) (S:Finset L):
  (∑v∈S,uhB D r Qw v)<=ujD D r Qw:=by
 let V:=(D.APd.map jK).roots.toFinset
 have eq:(∑v∈V∪S,uhB D r Qw v)=ujD D r Qw:=by
  symm
  apply Finset.sum_subset (show V⊆V∪S from Finset.subset_union_left)
  intro z _ h
  have e:rootMultiplicity z (D.APd.map jK)=0:=by
   rw[<-count_roots]
   exact Multiset.count_eq_zero.mpr fun m=>h (Multiset.mem_toFinset.mpr m)
  unfold uhB
  rw[e]
  have zz (u v w:ℕ):u02 0 u v w=0:=by unfold u02;split<;>omega
  have zc (a b f:L[X]):uoT z 0 a b f=0:=by simp[uoT]
  have cl (u i:ℕ):uct.O7 D z 0 (25+20*u+21*i)=0:=by
   have h:=uct.LP9 D z (R:=0) (vZ:=25+20*u+21*i) (by omega)
   omega
  rw[zz,zc,ite_self,cl,ite_self,max_self,max_eq_left (Nat.zero_le _)]
  rw[uqw,(G09).2 (by omega)]
  omega
 exact (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans_eq eq
def B9K (D:Mt) (r t u:K[X]):=
 ujD D r (t^2*u)-(u.natDegree+9*t.natDegree)
end
section
open ucP
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
section
end
section
theorem Ym.AFC.u7y {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:A.AFC B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (MG Qw:K[X]) (x:L) {kind:ZR} (AGx:BYj D x kind)
  {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  8*(n.tE-2*ord x (ext (KT MG))-ord x (ext (KT Qw)))-
   4*(n.Np-n.W4+ord x (ext (KT MG)))-34-31*kind.lowAllowance<=
   (uhB D MG Qw x:ℤ):=by
 let n:=data.pointNumbers x m
 have det:n.oA=2*n.tE:=pr.det_eq
 have sr:n.Akp=n.oA+n.W4-n.Np:=pr.BTx
 have ln:0<=n.leading:=pr.BL8
 have sn:0<=n.RE:=by
  rcases pr.A7M with h|h<;>change n.RE=_ at h<;>omega
 have (k:ZR):0<=k.lowAllowance:=by cases k<;>decide
 have b0:=this kind
 obtain ⟨node,low,_⟩:=AGx.site_values
 have ro:ord x (ext (KT D.APd))=11*ord x (ext (KT LY))+n.leading+n.RE+
   4*n.Akp:=data.resultant_order p2 q2 r2 x
 rw[ucj,ucj] at ro
 unfold uhB
 apply le_trans _ (Int.ofNat_le.mpr (le_max_left _ _))
 apply le_trans _ (Int.ofNat_le.mpr ucD.Jet49.RWQ)
 rw[ucj,ucj,low]
 simpa only [add_zero] using RV4 (a:=rootMultiplicity x (MG.map jK)) (o:=rootMultiplicity x (Qw.map jK)) det sr ln sn b0 ro (Or.inl rfl) rfl
end
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitFourthJetChargeValue49
section UnitPayD53
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open ucP
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open ube ucD.Jet49
def urP (s p:ℤ):ℤ:=if 0<s+2*p then 66 else 0
private theorem K3 {a b R c Qw node:ℕ} {n r s:ℤ}
  (hc:c=0) (hn:0<=n)
  (hp:2*(Qw:ℤ)<=a) (hr:(Qw:ℤ)<=4*r)
  (hb:(a:ℤ)+b<=2*r+2*Qw+node+1)
  (hh:s+34+31*n+11*node+a+8*Qw<=(R:ℤ)):
  5*s-40*r+urP s Qw<=3*((min ((R-(34+11*node+31*n.toNat+20*c+8*Qw))+
   (if 34+11*node+31*n.toNat+20*c+8*Qw<=R then uiW R a b else 0))
   ((R-(34+11*node+31*n.toNat+20*c+8*Qw))+4*(R-(34+11*node+31*n.toNat+20*c+8*Qw)+34-9*Qw)):ℕ):ℤ):=by
 unfold uiW urP
 split_ifs<;>omega
private theorem K7 {n:lI} {kind:ZR}
  (pr:AIk kind n):
  0<=2*n.Xq+n.RE/\n.AVK<=2*n.Xq+n.RE:=by
 have h:=pr.Zd
 have u:=pr.AmH
 have k:=pr.A1b
 have w:=pr.umD
 have z:=pr.EVr
 have s:=pr.A7M
 have l:=pr.uiX
 have a:kind.lowAllowance<=1:=by cases kind<;>decide
 omega
private theorem K8 {n:lI} {kind:ZR}
  {x:L} {A0 B0:Polynomial L} {R c Qw node:ℕ}
  (bn:B0≠0)
  (pr:AIk kind n)
  (YU:uwW (c:ℤ) (Qw:ℤ) kind n)
  (aa:(A0.rootMultiplicity x:ℤ)=n.leading)
  (bb:(B0.rootMultiplicity x:ℤ)=n.middle+node)
  (ro:(R:ℤ)=11*(node:ℤ)+n.leading+n.RE+4*n.Akp):
  5*(8*(n.tE-2*(c:ℤ)-(Qw:ℤ))-
   4*(n.Np-n.W4+(c:ℤ))-34-31*kind.lowAllowance)-
  40*(2*n.Xq+n.RE-c-Qw)+
  urP (8*(n.tE-2*(c:ℤ)-(Qw:ℤ))-
   4*(n.Np-n.W4+(c:ℤ))-34-31*kind.lowAllowance) Qw<=
   3*(uqw x A0 B0 R (34+11*node+31*kind.lowAllowance.toNat+20*c+8*Qw) (9*Qw):ℤ):=by
 have lm:0<=kind.lowAllowance/\kind.lowAllowance<=1:=by cases kind<;>decide
 have det:=pr.det_eq
 have sr:=pr.BTx
 have sn:=pr.A7M
 have fst:=pr.A0I
 have src:=pr.A1c
 obtain ⟨r0,r1⟩:=K7 pr
 rcases YU with ⟨cc,pp⟩|⟨pp,raw⟩|⟨cc,d,B,m,pp,raw⟩
 .simp only[uqw,CRb,upW,ite_eq_right bn]
  apply K3 (by omega) lm.1<;>omega
 .obtain ⟨u,v,w,z⟩:=raw.RA pr
  unfold urP;split_ifs<;>omega
 .have l:=raw.a
  have u:=raw.b
  have k:=raw.pos
  simp only[uqw,CRb,upW,ite_eq_right bn]
  apply K3 (by omega) lm.1<;>omega
theorem Ym.AFC.uAV5 {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:A.AFC B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (MG Qw:K[X]) (x:L) {kind:ZR} (AGx:BYj D x kind)
  {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
  (bn:D.gj 1≠0)
  (YU:uwW (ord x (ext (KT MG))) (ord x (ext (KT Qw))) kind (data.pointNumbers x m))
  :let n:=data.pointNumbers x m
  5*(8*(n.tE-2*ord x (ext (KT MG))-ord x (ext (KT Qw)))-
   4*(n.Np-n.W4+ord x (ext (KT MG)))-34-31*kind.lowAllowance)-
  40*(2*n.Xq+n.RE-ord x (ext (KT MG))-ord x (ext (KT Qw)))+
  urP (8*(n.tE-2*ord x (ext (KT MG))-ord x (ext (KT Qw)))-
   4*(n.Np-n.W4+ord x (ext (KT MG)))-34-31*kind.lowAllowance) (ord x (ext (KT Qw)))<=
   3*(uhB D MG Qw x:ℤ):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (KT D.APd))=11*ord x (ext (KT LY))+n.leading+n.RE+
   4*n.Akp:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (KT (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (KT (D.gj 1)))=n.middle+ord x (ext (KT LY)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨_,low,_⟩:=AGx.site_values
 rw[ucj] at aa
 rw[ucj,ucj] at bb ro YU
 unfold uhB
 rw[ucj,ucj,low]
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 exact (K8 nb pr YU aa bb ro).trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le_max_left _ _)) (by decide))
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open ucP
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open ube ucD.Jet49
section
theorem GAN {kind:ZR} {n:lI} (pr:AIk kind n):
  uuC kind.lowAllowance n.leading n.middle n.AVK n.AUI
  n.Ajb n.Np n.RE n.ABa n.AGU
  n.tE (n.Np-n.W4) (2*n.Xq+n.RE):=by
 obtain ⟨_,_,_,_,_,_,hi,_,_,src⟩:=uod pr
 have pe:=pr.Zd
 have ow:=pr.tX
 have de:=pr.AmH
 have node:kind.lowAllowance=1 ->kind.isNode=1:=by
  cases kind<;>decide
 refine ⟨hi,pr.BL8,pr.Avg,pr.uiX,pr.A1c,
  pr.A7M,pr.BmB,pr.A1b,pr.Bxn,
  pr.A0I,by omega,by omega,?_,?_,?_,?_,fun i=>pr.D1V (node i),?_,src,?_,?_,?_,?_⟩
 .rw[<-ow];exact pr.CQ7
 .have ht:=pr.CcU
  unfold lI.ATJ at ht
  have du:=pr.det_eq
  omega
 .have x:=pr.CLx
  have y:=pr.XC
  have z:=pr.BJv
  omega
 .have x:=pr.B84
  have y:=pr.umD
  unfold lI.AXk lI.ATJ at x
  clear * - x y ow pe
  omega
 .intro z i
  have o:=pr.BO2 (node i)
  simp[z] at o
  exact o
 .intro pos
  exact ⟨fun h=>(ukb pr pos h).1,fun h=>(unb pr pos h).1⟩
 all_goals
  have x:=pr.Cfw
  have y:=pr.BJv
  have z:=pr.CCq
  first
  | have t:=pr.Cwn; clear * - x y z t; omega
  | have t:=pr.Epa; clear * - x y z t; omega
  | have t:=pr.DO5; clear * - x y z t; omega
theorem RV3 {i a h u y g G e p m k w r:ℤ} (s:uuC i a h u y g G e p m k w r)
  (pos:0<G) (up:r+i<w) (AAO:r-e<2*(w-G-i)):2*h+w<=2*r/\w<=2*r+i:=by
 have i0:=s.low
 have rn:=(s.basic pos.le).1
 have pg:p<G:=by
  by_contra! ge
  have lo:=(s.DFc pos ge).2
  omega
 have gg:=(s.AFX pos).1 pg
 have ur:=s.KX
 have sh:=s.shift
 have mp:=s.GYw
 have mw:w-i<=m:=by omega
 have mm:=s.wr
 clear * - mp mw gg ur AAO i0 mm
 omega
end
section
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
private theorem K5 {x:L} {a b v u:L[X]} {o:ℤ}
  (nz:a*v+b*u≠0) (le:((a*v+b*u).rootMultiplicity x:ℤ)<=o)
  (high:o+2<=b.rootMultiplicity x):v≠0/\(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x<=o:=by
 let n:ℕ:=(o+1).toNat
 have small:¬ (X-C x)^n∣a*v+b*u:=by
  intro h
  have h':=(le_rootMultiplicity_iff nz).mpr h
  unfold n at h'
  omega
 have h:¬ (X-C x)^n∣a*v:=fun d=>small (dvd_add d (dvd_mul_of_dvd_left
  ((pow_dvd_pow _ (show n<=b.rootMultiplicity x by unfold n;omega)).trans (pow_rootMultiplicity_dvd b x)) _))
 have av:a*v≠0:=fun z=>h (by rw[z];exact dvd_zero _)
 have hv:v≠0:=right_ne_zero_of_mul av
 have bound:=mt (le_rootMultiplicity_iff av).mp h
 rw[rootMultiplicity_mul av] at bound
 unfold n at bound
 exact ⟨hv,by omega⟩
private theorem L5 {s:FractionRing L[X]} {x:L} {c:K} {w:ℤ}
  (pos:0<w) (nz:s+ext (KT (C c))≠0)
  (le:ord x (s+ext (KT (C c)))<= -w):s≠0/\ord x s<= -w:=by
 by_cases h:ext (KT (C c))=0
 .rw[h,add_zero] at nz le
  exact ⟨nz,le⟩
 have t:=uiJ x nz (neg_ne_zero.mpr h)
  (by rw[FG0 x h,uiZ];omega)
 rw[add_neg_cancel_right] at t
 exact ⟨t.1,t.2.le.trans le⟩
private theorem Kj {D:Mt} {s:Ra D} {q:K[X]}
  (qn:q≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  {x:L} {w r:ℤ} (K4:ord x (ext (KT q))=r)
  (low:ext (iV s)≠0/\ord x (ext (iV s))<= -w)
  (high:2*r-w+2<=(((D.gj 1).map jK).rootMultiplicity x:ℤ)):
  (D.f0.coeff 2).map jK≠0/\(((D.gj 2).map jK).rootMultiplicity x:ℤ)+
  ((D.f0.coeff 2).map jK).rootMultiplicity x<=2*r-w:=by
 have qq:ext (KT q)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr qn)
 have hh:=uy7 s 2 1
 have eq1:D.f0.coeff 2=(D.Pj 1).comp (X^2):=D.uvp 1
 have eq2:D.f0.coeff 4=(D.Pj 2).comp (X^2):=D.uvp 2
 rw[<-q2,<-eq1,<-eq2] at hh
 let U:=D.gj 2*D.f0.coeff 2+D.gj 1*D.f0.coeff 4
 have eq:ext (KT U)=(ext (KT q))^2*ext (iV s):=by
  unfold U
  rw[<-hh,map_mul,map_pow,map_pow]
 have rn:U≠0:=by
  intro z
  have zz:=mul_ne_zero (pow_ne_zero 2 qq) low.1
  rw[<-eq,z,map_zero,map_zero] at zz
  exact zz rfl
 have nz:U.map jK≠0:=fun z=>rn ((Polynomial.map_injective jK (jK).injective) (by simpa using z))
 have le:((U.map jK).rootMultiplicity x:ℤ)<=2*r-w:=by
  rw[<-ucj,eq,Tp x (pow_ne_zero 2 qq) low.1,Vj x qq,K4]
  have vl:=low.2
  omega
 unfold U at nz le
 rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at nz le
 exact K5 nz le high
private theorem K9 {kind:ZR} {n:lI}
  (pr:AIk kind n) (gp:0<n.Np)
  (up:2*n.Xq+n.RE+kind.lowAllowance<n.Np-n.W4)
  (fe:n.RE=0) {m:ℤ}
  (uC:n.Bra<=max 0 (2*m-n.AI5)+2*kind.lowAllowance):
  kind.isNode=0/\kind.lowAllowance=0/\n.AI5=2*n.Xq+n.RE/\
  0<n.Np-n.W4/\n.Np-n.W4<=m:=by
 have shape:=GAN pr
 have nn:kind.isNode=0/\kind.lowAllowance=0:=by
  have o:=pr.BO2
  rw[ite_eq_left gp] at o
  cases kind<;>simp[ZR.isNode,ZR.lowAllowance,fe] at o ⊢
 have pg:n.ABa<n.Np:=by
  by_contra! ge
  have lo:=(shape.DFc gp ge).2
  omega
 have gg:=(shape.AFX gp).1 pg
 have r0:=(shape.basic gp.le).1
 have ur:=shape.KX
 have eq:=pr.tX
 have XC:=pr.XC
 have phi:=pr.BJv
 clear * - nn gg r0 ur eq XC phi uC up
 omega
private theorem K6 {x:L} {R:ℕ} {a b v:L[X]} {o:ℤ}
  (bn:b≠0) (Qm:34<=R)
  (KX:o+2<=(b.rootMultiplicity x:ℤ)->v≠0/\(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x<=o):
  5*(R:ℤ)-104-20*o-10*a.rootMultiplicity x<=
   3*(max (uqw x a b R 34 0) (uoT x R a b v):ℕ):=by
 by_cases hi:o+2<=(b.rootMultiplicity x:ℤ)
 .obtain ⟨vn,lo⟩:=KX hi
  have ok:25<=R/\v≠0/\v.rootMultiplicity x+2<=b.rootMultiplicity x:=⟨by omega,vn,by omega⟩
  rw[uoT,ite_eq_left ok]
  omega
 simp only[uqw,CRb,upW,ite_eq_left Qm,ite_eq_right bn,uiW]
 omega
def JiM (kind:ZR) (n:lI) (c p ρ:ℤ):Prop:=
  c=0 ->p=0 ->0<n.Np ->
  2*n.Xq+n.RE+kind.lowAllowance<n.Np-n.W4 ->
  n.RE=0 ->
  let xR:=8*n.tE-4*(n.Np-n.W4)+n.leading+n.RE
  34<=xR ->5*xR-104-20*(2*(2*n.Xq+n.RE)-
   (n.Np-n.W4))-10*n.leading<=3*ρ
theorem Ym.AFC.uso {D:Mt} {s:Ra D}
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
  {kind:ZR} (AGx:BYj D x kind)
  (MG Qw:K[X]) {K2:ℤ} (pr:AIk kind (data.pointNumbers x K2)):
  JiM kind (data.pointNumbers x K2) (ord x (ext (KT MG))) (ord x (ext (KT Qw)))
   (uhB D MG Qw x):=by
 obtain ⟨y,e,m,site,me,FyA,bh,ol,factor,CE7,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  IEa A B p0 bn qn r p2 q2 r2 data.A3X Tn data norm width Kw ADn x
 let n:=data.pointNumbers x K2
 obtain ⟨me',allow,three⟩:=AGx.site_values
 intro hc hp gp up fe xR Qm
 rw[allow] at uC
 obtain ⟨nn,ii,wr,w0,wle⟩:=K9 pr gp up fe uC
 have en:e=0:=me.symm.trans (me'.trans nn)
 obtain ⟨vn,vl⟩:=pos (by clear * - w0 wle;omega)
 rw[map_add] at vn vl
 rw[en,allow,ii] at vl
 have low:=L5 w0 vn (vl.le.trans (by clear * - wle;omega))
 have KX:=Kj qn q2 (s:=s) (x:=x) wr low
 have ro:ord x (ext (KT D.APd))=11*ord x (ext (KT LY))+n.leading+n.RE+
   4*n.Akp:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (KT (D.gj 2)))=n.leading:=rfl
 rw[nn,ucj] at me'
 rw[ucj,ucj] at ro
 rw[ucj] at aa hc hp
 have rn:((D.APd.map jK).rootMultiplicity x:ℤ)=xR:=by
  have det:=pr.det_eq
  have ss:=pr.BTx
  clear * - det ss ro me'
  change _=8*n.tE-4*(n.Np-n.W4)+n.leading+n.RE
  change _=11*_+n.leading+n.RE+4*n.Akp at ro
  change n.oA=2*n.tE at det
  change n.Akp=n.oA+n.W4-n.Np at ss
  omega
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 have rs:=K6 (R:=(D.APd.map jK).rootMultiplicity x) nb
  (by clear * - rn Qm;omega) KX
 rw[aa,rn] at rs
 have mn0:=Int.ofNat_eq_zero.mp me'
 have cn0:=Int.ofNat_eq_zero.mp hc
 have L6:=Int.ofNat_eq_zero.mp hp
 simp only[uhB,allow,ii,mn0,cn0,L6,Int.toNat_zero,mul_zero,add_zero,and_self,ite_true]
 exact rs.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
   (max_le_max le_rfl (le_max_left _ _))) (by decide))
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitPayD53
