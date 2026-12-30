import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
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
attribute [local irreducible] LY
noncomputable section
namespace uct
section
open udk ubY.Ra
local notation "∂" => Ou
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E} {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem nz {u:K[X]} (un:u≠0):KT u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr un
theorem nzL {u:K[X]} (un:u≠0):ext (KT u)≠0:=(_root_.map_ne_zero ext).mpr (nz un)
theorem wr (i j:Fin 3) {z:K[X]} (e:z^2=(D.gj i*D.gj j).derivative):
 ∂ (ext (KT (D.gj i))*ext (KT (D.gj j)))=ext (KT z)^2:=by
 rw[<-map_mul,<-map_mul,uh8,ufU,
  <-e,map_pow,map_pow]
theorem Oy5 (s:Ra D):∂ (iV s)=HRt s:=by
 let δ:=s.p.comp (Polynomial.X^2)
 have dn:δ≠0:=fun z=>s.hp ((uhb _).mp z)
 have non:=nz dn
 change ∂ (KT s.R/KT δ)=KT s.R.derivative/KT δ
 rw[uv7 _ _ non,ufU,
  ufU,show δ.derivative=0 from uif s.p,
  map_zero,mul_zero,add_zero]
 field_simp
theorem CdD (s:Ra D) (P:EL):
 form D.f1 P=ext (KT (D.gj 2))*P^4+ext (KT (D.gj 1))*P^2+ext (KT (D.gj 0)):=by
 rw[form,(unF s).1]
 simp only[Uu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
theorem hfV (s:Ra D):form D.f1 (ext (iV s))=
  ext ((D.f1.map KT).eval (iV s)):=by
 rw[CdD s,(unF s).1]
 simp only[Uu,eval_add,eval_mul,eval_C,eval_pow,eval_X,map_add,map_mul,map_pow]
theorem O9E (s:Ra D) (P:EL):
 form D.f0 P=(P+ext (iV s))*∂ (form D.f1 P)+∂ (ext (iV s))*form D.f1 P:=by
 have t:∂ (P^4)=0:=by rw[show P^4=(P^2)^2 by ring,uhJ]
 rw[form,(unF s).2,CdD s]
 simp only[Uu,(unF s).1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_pow,Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 simp only[ufR,ugO,t,uhJ,
  uh8,ufU,Oy5,mul_zero,add_zero]
theorem O8p (s:Ra D) (P:EL):
 Bit D P=∂ (ext (KT (D.gj 1))*(ext (iV s)+P)):=by
 have ph:D.f0.coeff 2=(D.Pj 1).comp (Polynomial.X^2):=D.uvp 1
 rw[Bit,mul_add,ufR,<-map_mul,uh8,
  us8 s,ph]
theorem O2c (s:Ra D) {P:EL} (e:form D.f0 P=form D.f1 P*∂ P):
 (ext (iV s)+P)*∂ (form D.f1 P)=form D.f1 P*∂ (ext (iV s)+P):=by
 rw[O9E s P,add_comm P] at e
 rw[ufR]
 linear_combination e-form D.f1 P*(CharTwo.add_self_eq_zero (∂ (ext (iV s))))
theorem O0b (data:A.AFC B r) (qn:q≠0) (x:L):
 let v:=∂ (ext (KT (D.gj 1))*(ext (iV s)+ext (KT p)/ext (KT q)))
 v≠0/\ord x v=2*(ord x (ext (KT LY))+ord x (ext R)-
  ord x (ext (KT A.G))+ord x (ext A.P)):=by
 have ge:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 have gn:KT A.G≠0:=fun z=>nz qn (by rw[ge,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have g:=en _ gn
 have sn:=nzL (C_ne_zero.mpr A.AoP)
 have mn:=nzL (show LY≠0 by
  intro z
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 have pn:ext A.P≠0:=by
  apply en
  intro z
  have e:=A.B07 B
  rw[z] at e
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.Cpz)) e.symm
 have rn:=en _ data.A3X
 have d:∂ (KT (D.gj 1)*(iV s+KT p/KT q))=
   (KT (C A.gamma)*KT LY*R/KT A.G*A.P)^2:=by
  rw[mul_add,ufR,Ou,Ou,(A.G3e qn).1,
   add_pow_char _ _ 2,add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have z:=congrArg ext d
 rw[<-uh8,map_mul,map_add,map_div₀ ext (KT p) (KT q),map_pow,
  map_mul ext _ A.P,map_div₀ ext _ (KT A.G),map_mul ext _ R,map_mul ext _ (KT LY)] at z
 dsimp only
 rw[z]
 have u:=mul_ne_zero sn mn
 have w:=mul_ne_zero u rn
 have i:=div_ne_zero w g
 have l:=mul_ne_zero i pn
 refine ⟨pow_ne_zero 2 l,?_⟩
 rw[Vj x l,Tp x i pn,AOi x w g,Tp x u rn,Tp x sn mn,uiZ]
 simp only[zero_add,Nat.cast_ofNat]
def Limits (n:lI) (N O:ℤ):Prop:=
 let a:=n.leading
 let w:=n.Np-n.W4
 let e:=n.RE
 let r:=2*n.Xq+e
 let q:=n.AI5
 let h:=a+3*N+e-4*w
 let d:=2*(N+n.Np-w+r)-e-q
 0<=O/\(h<=O\/h+(n.middle+N)<=2*O)/\d<O/\
 4*q-2*a+h-(n.middle+N)+4*d+3<=6*O/\8*q-5*a+h+8*d+5<=12*O
theorem valid (data:A.AFC B r) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 {x:L} {kind:ZR} (AGx:BYj D x kind)
 {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
 {O:ℕ} (DUK:3*kind.isNode+kind.threeCredit-2*kind.lowAllowance<=max 1 (O:ℤ))
 (h:Limits (data.pointNumbers x m) kind.isNode O):Valid D x O:=by
 let n:=data.pointNumbers x m
 obtain ⟨me,ai,av'⟩:=AGx.site_values
 have av:ord x (ext (KT (D.gj 2)))=n.leading:=rfl
 have bv:ord x (ext (KT (D.gj 1)))=n.middle+kind.isNode:=by
  rw[<-me];exact (sub_add_cancel _ _).symm
 have qv:ord x (ext (KT q))=n.AI5:=rfl
 have sv:=data.F9v x
 dsimp only at sv
 rw[<-hfV s,me] at sv
 let hv:=n.leading+3*kind.isNode+n.RE-4*(n.Np-n.W4)
 have hvv:ord x (form D.f1 (ext (iV s)))=hv:=by
  rw[sv.2]
  change n.leading+3*kind.isNode+n.RE+4*(n.W4-n.Np)=_
  dsimp[hv];ring
 obtain ⟨dn,de⟩:=O0b data qn x
 rw[me] at de
 have K6:2*(kind.isNode+n.W4-n.Ajb+n.BW7)=
   2*(kind.isNode+n.Np-(n.Np-n.W4)+
   (2*n.Xq+n.RE))-n.RE-n.AI5:=by
  have w:n.AI5=n.AVK+2*n.Ajb:=pr.tX
  have z:n.AVK=2*n.Aiw+n.RE:=pr.Zd
  have t:n.Xq=n.Aiw+n.ABa:=pr.AmH
  have c:n.BW7=n.Aiw+2*n.ABa:=pr.umD
  clear * - w z t c
  omega
 have val:=de.trans K6
 obtain ⟨oc,hc,dc,rb,ra⟩:=h
 constructor
 .rw[ucj] at me
  unfold uw5
  rw[me,av',ai];omega
 refine ⟨bn,?_⟩
 intro P hn e
 have eq:=O2c s e
 have vn:=sv.1
 rw[CdD s] at eq hn vn hvv ⊢
 rw[O8p s]
 apply bound x (nzL D.ucc) (nzL bn) (nzL qn) (wr 2 1 q2) (wr 2 0 p2) eq hn vn dn
 .rw[hvv,bv];exact hc
 .rw[val];exact dc
 .rw[hvv,av,bv,qv,val];exact rb
 .rw[hvv,av,qv,val];exact ra
end
section
open ube
def DQE (kind:ZR) (n:lI) (ρ:ℤ):Prop:=
 let a:=n.leading
 let w:=n.Np-n.W4
 let j:=kind.lowAllowance
 let R:=8*n.tE-4*w+a+n.RE
 ∀ O:ℤ,Limits n kind.isNode O ->
 3*kind.isNode+kind.threeCredit-2*j<=max 1 O ->
 5*R+15*kind.isNode-42*j-31-15*min a (max 1 (n.middle+kind.isNode))-20*O+(if a≠1/\ (0<O \/kind.isNode=n.RE \/1<a) then 10 else 0)<=2*ρ/\
 (O=0 ->5*R+35*kind.isNode-25-21*j<=ρ)
theorem Fo8 {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E} {A:Ym s p q R T}
 {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
 (data:A.AFC B r) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (MG Qw:K[X]) {x:L} {kind:ZR} (AGx:BYj D x kind)
 {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
 (c:rootMultiplicity x (MG.map jK)=0) (t:rootMultiplicity x (Qw.map jK)=0):
 DQE kind (data.pointNumbers x m) (uhB D MG Qw x):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (KT D.APd))=11*ord x (ext (KT LY))+n.leading+n.RE+
   4*n.Akp:=data.resultant_order p2 q2 r2 x
 have av:ord x (ext (KT (D.gj 2)))=n.leading:=rfl
 obtain ⟨me,al,_⟩:=AGx.site_values
 rw[me,ucj] at ro
 rw[ucj] at me av
 have rr:((D.APd.map jK).rootMultiplicity x:ℤ)=11*kind.isNode+
  (8*n.tE-4*(n.Np-n.W4)+n.leading+n.RE):=by
  have det:n.oA=2*n.tE:=pr.det_eq
  have sv:n.Akp=n.oA+n.W4-n.Np:=pr.BTx
  rw[ro,sv,det]
  ring
 have jp:0<=kind.lowAllowance:=by cases kind<;>decide
 have ne:0<=kind.isNode:=by cases kind<;>decide
 unfold DQE
 intro a w i v O lim DUK
 have nn:0<=O:=by have z:=lim.1;omega
 have sp:Limits n kind.isNode (O.toNat:ℤ):=by rw[Int.toNat_of_nonneg nn];exact lim
 have h:=valid data bn qn p2 q2 AGx pr (by rw[Int.toNat_of_nonneg nn];exact DUK) sp
 let vZ:=25+20*(LY.map jK).rootMultiplicity x+21*kind.lowAllowance.toNat
 have K3:(vZ:ℤ)=25+20*kind.isNode+21*kind.lowAllowance:=by
  unfold vZ
  push_cast
  rw[me,Int.toNat_of_nonneg jp]
 have rs:((D.APd.map jK).rootMultiplicity x:ℤ)=11*kind.isNode+v:=rr
 have le:((O7 D x ((D.APd.map jK).rootMultiplicity x) vZ):ℤ)<=(uhB D MG Qw x:ℤ):=by
  apply Int.ofNat_le.mpr
  unfold uhB
  rw[c,t,al,ite_eq_left (show (0:ℕ)=0/\(0:ℕ)=0 from ⟨rfl,rfl⟩)]
  exact le_trans (le_max_right _ _) (le_max_right _ _)
 constructor
 .by_cases ok:0<O.toNat\/((D.APd.map jK).rootMultiplicity x)≠5\/0<((D.gj 2).map jK).rootMultiplicity x\/27<=vZ
  case neg=>
   have ne:0<=kind.isNode:=by cases kind<;>decide
   have z:O=0:=by omega
   have ez:kind.isNode≠n.RE:=by
    intro eq
    have vv:=rs
    unfold v at vv
    omega
   have ll:=pr.BL8
   split_ifs<;>omega
  have bv:ord x (ext (KT (D.gj 1)))=n.middle+kind.isNode:=by
   have val:=AGx.site_values.1
   rw[<-val]
   exact (sub_add_cancel _ _).symm
  rw[ucj] at bv
  have l:=Rkq (R:=((D.APd.map jK).rootMultiplicity x)) (vZ:=vZ) h (by unfold vZ;omega) ok
  rw[av,bv,K3,rs,Int.toNat_of_nonneg nn] at l
  change 5*v+15*kind.isNode-42*kind.lowAllowance-31-15*min n.leading (max 1 (n.middle+kind.isNode))-20*O+(if n.leading≠1/\ (0<O \/kind.isNode=n.RE \/1<n.leading) then 10 else 0)<=_
  split_ifs at l ⊢<;>omega
 intro z
 rw[z,Int.toNat_zero] at h
 have l:=OhT (R:=((D.APd.map jK).rootMultiplicity x)) (vZ:=vZ) h
 rw[K3,rs] at l
 change 5*v+35*kind.isNode-25-21*kind.lowAllowance<=_
 linarith only[l,le]
def Cost (k r w a e i ρ N O:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*N-42*i-31-15*a-20*O<=2*ρ
def HTT (a w r i v:ℤ):ℤ:=
 max (max (3+v-2*i) (a+3-4*w)) (max (3*r-2*a+3) (max ((7*a-12*w-4*r+3)/2) (3*a-5*w-2*r+1)))
def EWC (a w r e i v:ℤ):ℤ:=max (2*r-w+1+e-a) (3*e+v-2*i)
def SZ (k r w a e i v ρ:ℤ):Prop:=
 k<=a-2*w\/0<=2*a-2*w-r/\(e=1→a<=2*r)/\Cost k r w a e i ρ 1 (HTT a w r i v)
def SH (k r w a e i v ρ:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*EWC a w r e i v+(if a≠1 then 10 else 0)<=2*ρ/\
 (2*r-w+e-a<0->3*e+v-2*i<=1->5*(8*k-4*w+a+e)+35*e-25-21*i<=ρ)/\
 (e=1 ->i=0 ->1<a ->2*r-w<a ->80*k+5*w+40*a<=4*ρ+90*r+152)
theorem zero {kind:ZR} {n:lI} {ρ:ℤ}
 (pr:AIk kind n) (KX:DQE kind n ρ)
 (AwT:kind.isNode=0 ->0<n.Ajb ->n.AUI=0)
 (hz:n.Np=0):
 let w:=n.Np-n.W4
 let r:=2*n.Xq+n.RE
 SZ n.tE r w n.leading n.RE kind.lowAllowance kind.threeCredit ρ:=by
 intro w r
 by_cases k:n.tE<=n.leading-2*w
 .exact .inl k
 right
 have wh:n.AI5=2*n.leading-2*w-r:=by
  have p:=pr.CCq
  have u:=pr.Cwn
  have v:=pr.DO5
  have a:=pr.BJv
  have b:=pr.Cfw
  have d:=pr.AmH
  have f:=pr.Zd
  have e:=pr.tX
  dsimp[w,r] at*
  clear * - k hz p u v a b d f e
  omega
 have ne:kind.isNode<=1:=by cases kind<;>decide
 have l0:0<=kind.isNode:=by cases kind<;>decide
 have jp:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have h:=pr.Avg
 have l:=pr.BL8
 have z:=pr.A7M
 have qe:0<=n.AI5:=by have:=pr.Bxn;have:=pr.CQ7;omega
 refine ⟨by omega,?_,?_⟩
 .intro he
  have away:kind.isNode=0:=by
   by_contra KG
   have FHg:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
   have node:kind.isNode=1:=FHg.resolve_left KG
   have eq:=pr.BO2 node
   rw[hz,ite_eq_right (by decide)] at eq
   omega
  have hw:w<r:=((GAN pr).CWt hz).2.1 he
  have hw0:=pr.tX
  have hs:=pr.Zd
  have cd:=pr.AmH
  have non:=pr.A1b
  have fac:=pr.A0I
  have head:=pr.A1c
  have source:=AwT away
  clear * - r w wh hw hw0 hs cd non fac head h jp l0 away source
  unfold r at*
  omega
 have ie:n.RE+kind.lowAllowance<=1:=by
  by_cases j:kind.isNode=1
  .have o:=pr.BO2 j
   rw[hz,ite_eq_right (by decide)] at o
   omega
  omega
 let O:=HTT n.leading w r kind.lowAllowance kind.threeCredit
 have lo:3+kind.threeCredit-2*kind.lowAllowance<=O/\n.leading+3-4*w<=O/\3*r-2*n.leading+3<=O/\
  7*n.leading-12*w-4*r+2<=2*O/\3*n.leading-5*w-2*r+1<=O:=by
  unfold O HTT
  omega
 have vn:0<=kind.threeCredit:=by cases kind<;>decide
 have li:Limits n kind.isNode (O-1+kind.isNode):=by
  unfold Limits
  rw[wh]
  have en:n.RE+kind.isNode<=1:=by
   by_cases j:kind.isNode=1
   .have o:=pr.BO2 j
    rw[hz,ite_eq_right (by decide)] at o
    omega
   omega
  clear * - lo l0 ne jp h l z hz ie en vn
  dsimp only[w,r] at*
  constructor<;>omega
 have AAO:=(KX _ li (by omega)).1
 change 5*(8*n.tE-4*w+n.leading+n.RE)+15*1-42*kind.lowAllowance-31-15*n.leading-20*O<=_
 dsimp[w] at*
 split_ifs at AAO<;>omega
def Eti (a w r e i v:ℤ):ℤ:=
 let N:=1-e
 max (3*N+v-2*i) (max (min (a+3*N+e-4*w) (2*N+r+1-2*w))
   (max (3*r-2*a+2*N-e+1)
    (max ((-a-12*w+8*r+10*N-3*e+i+8)/6) ((-4*a-20*w+16*r+19*N-7*e+16)/12))))
def MC3 (k r w a e i v ρ:ℤ):Prop:=
 k<=a-2*w \/5*(8*k-4*w+a+e)+15*(1-e)-42*i-31-15*a-20*Eti a w r e i v+
 (if a≠1 then 10 else 0)<=2*ρ
private theorem K5 (a w r e i v N b:ℤ)
 (ee:0<=e/\e<=1) (nn:0<=N) (en:N+e<=1) (ni:i<=N) (vn:0<=v)
 (bl:-i<=b) (bh:b<=2*r+1-a):
 let O:=Eti a w r e i v+N+e-1
 let h:=a+3*N+e-4*w
 let q:=2*a-2*w-r
 let d:=2*(N-w+r)-e-q
 (3*N+v-2*i<=O)/\ 0<=O/\ (h<=O\/h+(b+N)<=2*O)/\d<O/\
 4*q-2*a+h-(b+N)+4*d+3<=6*O/\8*q-5*a+h+8*d+5<=12*O:=by
 let F:=Eti a w r e i v
 let M:=1-e
 have lo:3*M+v-2*i<=F/\ min (a+3*M+e-4*w) (2*M+r+1-2*w)<=F/\
     3*r-2*a+2*M-e+1<=F/\
     -a-12*w+8*r+10*M-3*e+i+3<=6*F/\ -4*a-20*w+16*r+19*M-7*e+5<=12*F:=by
  unfold F M Eti
  dsimp only
  omega
 dsimp only
 unfold F M at lo
 omega
theorem SOE {kind:ZR} {n:lI} {ρ:ℤ}
 (pr:AIk kind n) (KX:DQE kind n ρ)
 (AwT:kind.isNode=0 ->0<n.Ajb ->n.AUI=0)
 (hz:n.Np=0):
 let w:=n.Np-n.W4
 let r:=2*n.Xq+n.RE
 MC3 n.tE r w n.leading n.RE kind.lowAllowance kind.threeCredit ρ:=by
 intro w r
 by_cases k:n.tE<=n.leading-2*w
 .exact .inl k
 right
 have wh:n.AI5=2*n.leading-2*w-r:=by
  have p:=pr.CCq
  have u:=pr.Cwn
  have v:=pr.DO5
  have a:=pr.BJv
  have b:=pr.Cfw
  have d:=pr.AmH
  have f:=pr.Zd
  have e:=pr.tX
  dsimp[w,r] at*
  clear * - k hz p u v a b d f e
  omega
 have ne:kind.isNode<=1:=by cases kind<;>decide
 have l0:0<=kind.isNode:=by cases kind<;>decide
 have jp:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have h:=pr.Avg
 have l:=pr.BL8
 have z:=pr.A7M
 have qe:0<=n.AI5:=by have:=pr.Bxn;have:=pr.CQ7;omega
 have en:n.RE+kind.isNode<=1:=by
  by_cases j:kind.isNode=1
  .have o:=pr.BO2 j
   rw[hz,ite_eq_right (by decide)] at o
   omega
  omega
 have vn:0<=kind.threeCredit:=by cases kind<;>decide
 have bh:n.middle<=2*r+1-n.leading:=by
  have h0:=pr.A0I
  have h1:=pr.Zd
  have h2:=pr.AmH
  have h3:=pr.A1b
  have h4:=pr.A1c
  clear * - r h0 h1 h2 h3 h4
  unfold r
  omega
 have sm:=K5 n.leading w r n.RE kind.lowAllowance kind.threeCredit kind.isNode
    n.middle (by omega) l0 (by omega) jp vn h bh
 let O:=Eti n.leading w r n.RE kind.lowAllowance kind.threeCredit
 have li:Limits n kind.isNode (O+kind.isNode+n.RE-1):=by
  unfold Limits
  dsimp only
  rw[wh]
  simpa only [O,w,r,hz,add_zero] using sm.2
 have AAO:=(KX _ li (by have:=sm.1;unfold O;omega)).1
 have dd:n.RE<=r:=by
  have:=pr.AmH
  have:=pr.A1b
  have:=pr.Zd
  have:=pr.uiX
  unfold r
  omega
 have keep:n.leading=0 ->0<O+kind.isNode+n.RE-1:=by
  intro hl
  have ee:=pr.A7M
  unfold O Eti;dsimp only
  omega
 split_ifs at AAO ⊢<;>(dsimp only [O,w,r] at*;omega)
theorem high {kind:ZR} {n:lI} {ρ:ℤ}
 (pr:AIk kind n) (KX:DQE kind n ρ)
 (pos:0<n.Np):
 let w:=n.Np-n.W4
 let r:=2*n.Xq+n.RE
 r<w ->w=2*n.Np+n.leading-r ->
 SH n.tE r w n.leading n.RE kind.lowAllowance kind.threeCredit ρ:=by
 intro w r hw he
 have sh:=GAN pr
 have qr:n.AI5=r:=by
  have cp:n.ABa<n.Np:=lt_of_not_ge fun h=>not_le.mpr hw (sh.DFc pos h).2
  rw[pr.tX,(sh.AFX pos).1 cp]
  exact sh.KX.symm
 have ne:kind.isNode=n.RE:=by
  have o:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  rcases o with o|o
  .exact o.trans (pr.EV3 o pos).symm
  rw[o,pr.BO2 o,if_pos pos]
 have l0:0<=kind.isNode/\kind.isNode<=1:=by cases kind<;>decide
 have jp:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have h:=pr.Avg
 have l:=pr.BL8
 have vn:0<=kind.threeCredit:=by cases kind<;>decide
 have eligible (O:ℤ) (nn:0<=O) (en:2*r-w+1+n.RE-n.leading<=O):Limits n kind.isNode O:=by
  unfold Limits
  rw[qr]
  clear * - l0 ne jp h l hw he pos nn en
  dsimp only[w,r] at*
  constructor<;>omega
 constructor
 .let O:=EWC n.leading w r n.RE kind.lowAllowance kind.threeCredit
  have lo:2*r-w+1+n.RE-n.leading<=O/\3*n.RE+kind.threeCredit-2*kind.lowAllowance<=O:=by
   unfold O EWC
   omega
  have AAO:=(KX _ (eligible O (by omega) lo.1) (by omega)).1
  rw[ne] at AAO
  simp only [eq_self,or_true,true_or,and_true] at AAO
  unfold O at AAO
  unfold w r at*
  split_ifs at AAO ⊢<;>omega
 constructor
 .intro x y
  have AAO:=(KX _ (eligible 0 (by decide) (by omega)) (by omega)).2 rfl
  rw[ne] at AAO
  exact AAO
 intro fe il al hot
 have vc:kind.threeCredit=0:=by
  have z:kind≠.three:=fun eq=>by have:=pr.CWL eq;omega
  clear * - z
  cases kind<;>first | rfl | contradiction
 have Drq:2*n.middle<=4*n.Np+4*r-5*w:=by
  have cp:n.ABa<n.Np:=lt_of_not_ge fun u=>not_le.mpr hw (sh.DFc pos u).2
  have gg:=(sh.AFX pos).1 cp
  have ur:=sh.KX
  have shift:=sh.shift
  have mp:=sh.GYw
  have wr:=sh.wr
  have pa:=sh.AE6
  have em:=pr.Bxn
  clear * - gg ur shift mp wr pa hot he il h fe hw em
  unfold r w at*
  omega
 have AAO:=(KX 3 (eligible 3 (by decide) (by omega)) (by omega)).1
 rw[if_pos (show n.leading≠1/\ ((0:ℤ)<3 \/kind.isNode=n.RE \/1<n.leading) by omega)] at AAO
 clear * - AAO Drq h he il ne fe
 unfold r w at*
 omega
end
end uct
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
set_option maxHeartbeats 5500000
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
structure EWD (k r w e v i a G ρ T u:ℤ):Prop where
 pos:0<=ρ
 Qw:0<=T/\T%2=0/\(T>0 ->v=0)/\(u=0\/(u=1/\3<=a/\1<=k+i/\2<=r+i))/\
  (u=1 ->T%4=2)/\(u=0 ->T%4=0)
 floor:8*k-4*w-34-31*i+a+e<=ρ
 ZU:0<8*k-4*w-34-31*i ->5*(8*k-4*w-34-31*i)-40*r+66<=3*(ρ+8*T+4*u)
 fixed:0<T ->5*(8*k-4*w+a+e)-18*T+10*u<=ρ
 OsV:0<T ->5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=ρ
 AD1:G=0 ->2*w-2*i<=a/\a<=2*r+1+i
 zero:G=0 ->T=0 ->0<=8*k-4*w-34-31*i+a+e ->
  5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(ρ+34+31*i)
 mid:0<G ->r+i<w ->r-e<2*(w-G-i) ->0<=8*k-4*w-34-31*i+a+e ->
  5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66<=3*(ρ+8*T)
 direct:0<G ->r+i<w ->T=0 ->e=0 ->34<=8*k-4*w+a+e ->
  5*(8*k-4*w+a+e)-104-20*(2*r-w)-10*a<=3*ρ
 Mo2:G=0 ->T=0 ->uct.SZ k r w a e i v ρ
 LXf:G=0 ->T=0 ->uct.MC3 k r w a e i v ρ
 E1l:0<G ->r<w ->w=2*G+a-r ->T=0 ->uct.SH k r w a e i v ρ
theorem EWD.raw {ρ:ℤ} (pos:0<=ρ):EWD 0 0 0 0 0 0 0 0 ρ 0 0:=by
 constructor<;>intros<;>(first | omega | left;omega)
theorem S2j {i a h u y g G e p m k w r:ℤ} (s:uuC i a h u y g G e p m k w r)
  (z:G=0):2*w-2*i<=a/\a<=2*r+1+i:=by
 have wk:=(s.CWt z).1
 have low:=s.low
 have OJ:=s.poly
 have fac:=s.factor
 have KX:=s.KX
 have num:=s.num
 have mid:=s.mid
 have tr:=s.JgY
 have org:=s.org
 have bk:=(s.basic z.ge).2.1
 clear * - z wk low OJ fac KX num mid tr org bk
 omega
private theorem K8 {A B R vZ P:ℕ} {ρ:ℤ}
  (RA:((min ((R-vZ)+(if vZ<=R then uiW R A B else 0))
      ((R-vZ)+4*(R-vZ+34-9*P)):ℕ):ℤ)<=ρ):
  (R:ℤ)-vZ<=ρ/\(vZ<=R ->
  5*((R:ℤ)-vZ)+2*vZ+18-20*B-10*A<=3*ρ\/15*((R:ℤ)-vZ)+408-108*P<=3*ρ):=by
 refine ⟨by omega,fun ok=>?_⟩
 rw[ite_eq_left ok] at RA
 unfold uiW at RA
 omega
private theorem K7 {A B R N P:ℕ} {a h k r w e i d G ρ:ℤ}
  (low:i=0\/i=1) (rn:0<=r) (ADK:0<=a) (src:e=0\/e=1)
  (add:a+h<=2*r+1) (hm: -i<=h) (dn:0<=d) (Qw:(P:ℤ)=2*d)
  (aa:(A:ℤ)=a+4*d-2*(d%2)) (bb:(B:ℤ)=h+2*d+N)
  (ro:(R:ℤ)=11*N+8*k-4*w+a+e+16*d+2*(d%2))
  (pm:0<G ->r+i<w ->r-e<2*(w-G-i) ->2*h+w<=2*r/\w<=2*r+i)
  (RA:let vZ:=34+11*N+31*i.toNat+8*P
     ((min ((R-vZ)+(if vZ<=R then uiW R A B else 0))
      ((R-vZ)+4*(R-vZ+34-9*P)):ℕ):ℤ)<=ρ):
  8*k-4*w-34-31*i+a+e<=ρ/\
  (0<8*k-4*w-34-31*i ->5*(8*k-4*w-34-31*i)-40*r+66<=3*(ρ+8*P+4*(d%2)))/\
  (P=0 ->0<=8*k-4*w-34-31*i+a+e ->
   5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(ρ+34+31*i))/\
  (0<G ->r+i<w ->r-e<2*(w-G-i) ->0<=8*k-4*w-34-31*i+a+e ->
   5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66<=3*(ρ+8*P)):=by
 let vZ:=34+11*N+31*i.toNat+8*P
 have hd:(vZ:ℤ)=34+11*N+31*i+8*P:=by unfold vZ;omega
 have K4:((min ((R-vZ)+(if vZ<=R then uiW R A B else 0))
      ((R-vZ)+4*(R-vZ+34-9*P)):ℕ):ℤ)<=ρ:=RA
 clear RA
 obtain ⟨base,ABc⟩:=K8 K4
 have da:0<=d%2:=by omega
 have ee:0<=e:=by omega
 have ia:0<=i:=by omega
 have iu:i<=1:=by omega
 have sn:0<=(N:ℤ):=by omega
 have pn:0<=(P:ℤ):=by omega
 have a0:a<=2*r+1+i:=by
  have h0: -i<=h:=hm
  omega
 clear K4 low src dn hm
 have floor:8*k-4*w-34-31*i+a+e<=ρ:=by linarith only[hd,base,ro,Qw,da]
 refine ⟨floor,?_,?_,?_⟩
 .intro pos
  have ok:vZ<=R:=by omega
  rcases ABc ok with O7|Kw
  .linarith only[O7,ro,hd,Qw,da,ADK,ee,add,aa,bb,ia,sn]
  .linarith only[Kw,floor,ro,hd,Qw,da,ADK,ee,pos,rn]
 .intro z hi
  have ok:vZ<=R:=by omega
  have zz:(P:ℤ)=0:=by omega
  rcases ABc ok with O7|Kw
  .linarith only[O7,ro,hd,Qw,da,add,aa,bb,sn,zz]
  .linarith only[Kw,ro,hd,Qw,da,zz,a0,rn,iu,hi]
 intro gp up AAO hi
 obtain ⟨mh,wc⟩:=pm gp up AAO
 have ok:vZ<=R:=by omega
 rcases ABc ok with O7|Kw
 .linarith only[O7,ro,hd,Qw,da,ee,mh,aa,bb,ia,sn]
 .linarith only[Kw,floor,ro,hd,Qw,da,ee,wc,iu,ADK,hi]
def up7 (kind:ZR) (n:lI) (c p ρ:ℤ):Prop:=
  ∀d m:ℤ,c=0 ->p=2*d ->0<=d ->(0<d ->kind.threeCredit=0) ->
   (d%2=1 ->4*d+d%2<=n.leading/\2*d+d%2<=n.middle+kind.lowAllowance/\
    2*d+d%2<=n.tE+kind.lowAllowance) ->
   uuC kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
    (n.AVK-3*d+d%2) n.AUI n.Ajb n.Np n.RE
    n.ABa m (n.tE-2*d)
    (n.Np-n.W4-d+d%2) (2*n.Xq+n.RE-3*d+d%2) ->
   EWD (n.tE-2*d) (2*n.Xq+n.RE-3*d+d%2)
    (n.Np-n.W4-d+d%2) n.RE kind.threeCredit kind.lowAllowance
    (n.leading-4*d+2*(d%2)) n.Np ρ (2*d) (d%2)
theorem up7.free {kind:ZR} {n:lI} {ρ:ℤ}
  (pr:AIk kind n) (d:up7 kind n 0 0 ρ):
  EWD n.tE (2*n.Xq+n.RE) (n.Np-n.W4)
   n.RE kind.threeCredit kind.lowAllowance n.leading n.Np ρ 0 0:=by
 have sh:=GAN pr
 specialize d 0 n.AGU rfl rfl (by decide) (by intro h;omega) (by intro h;omega)
 simpa using d (by simpa using sh)
theorem up7.fixed {kind:ZR} {n:lI} {ρ d B m:ℤ}
  (pr:AIk kind n) (raw:uuB d kind n B m) (KX:up7 kind n 0 (2*d) ρ):
  EWD (n.tE-2*d) (2*n.Xq+n.RE-3*d+d%2)
   (n.Np-n.W4-d+d%2) n.RE kind.threeCredit kind.lowAllowance
   (n.leading-4*d+2*(d%2)) n.Np ρ (2*d) (d%2):=
 KX d _ rfl rfl (le_trans (by decide) raw.pos) (fun _=>raw.three)
  (fun _=>⟨raw.a,raw.b,raw.det⟩) (raw.normalize pr)
private theorem K9 {n:lI} {kind:ZR}
  {x:L} {A B:Polynomial L} {R c p N ρ:ℕ} (bn:B≠0)
  (pr:AIk kind n)
  (aa:(A.rootMultiplicity x:ℤ)=n.leading) (bb:(B.rootMultiplicity x:ℤ)=n.middle+N)
  (ro:(R:ℤ)=11*(N:ℤ)+n.leading+n.RE+4*n.Akp)
  (ni:kind.lowAllowance<=N)
  (guard:uqw x A B R (34+11*N+31*kind.lowAllowance.toNat+20*c+8*p) (9*p)<=ρ)
  (Qw:p≠0 ->u02 R c p kind.lowAllowance.toNat<=ρ)
  (K2:c=0→p=0->uct.DQE kind n ρ)
  (direct:JiM kind n c p ρ)
  (AwT:kind.isNode=0 ->0<n.Ajb ->n.AUI=0):up7 kind n c p ρ:=by
 intro d m c0 p2 dn v0 odd sh
 have cp:c=0:=Int.ofNat_eq_zero.mp c0
 have de:=pr.det_eq
 have sr:=pr.BTx
 have rn:=(sh.basic pr.Awx).1
 have add:n.leading-4*d+2*(d%2)+(n.middle-2*d)<=
   2*(2*n.Xq+n.RE-3*d+d%2)+1:=by
  have eq:=sh.factor
  have ur:=sh.KX
  have poly:=sh.poly
  have org:=sh.org
  clear * - eq ur poly org
  omega
 simp only[uqw,CRb,upW,ite_eq_right bn,cp,mul_zero,add_zero] at guard
 have po:=K7 (A:=A.rootMultiplicity x) (B:=B.rootMultiplicity x) (R:=R) (N:=N)
  (ρ:=(ρ:ℤ)) (k:=n.tE-2*d) (i:=kind.lowAllowance) (d:=d)
  sh.low rn sh.ADK sh.src add sh.mid dn p2 (by clear * - aa;omega) (by clear * - bb;omega)
  (by clear * - ro sr de;omega) (RV3 sh) (Int.ofNat_le.mpr guard)
 obtain ⟨floor,ZU,z,mid⟩:=po
 rw[p2] at ZU mid
 refine ⟨by omega,?_,floor,ZU,?_,?_,S2j sh,fun _ h=>z (by omega),mid,?_,?_,?_,?_⟩
 .have lo:=sh.low
  clear * - add odd v0 dn lo
  refine ⟨by omega,by omega,fun h=>v0 (by omega),?_,by omega,by omega⟩
  by_cases h:d%2=1
  .have:=odd h
   right
   omega
  left
  omega
 .intro hp
  have hn:p≠0:=by omega
  have h:=Qw hn
  rw[u02,ite_eq_right hn,cp] at h
  clear * - ro sr de p2 h ni
  omega
 .intro hp
  have hn:p≠0:=by omega
  have h:=Qw hn
  rw[u02,ite_eq_right hn,cp] at h
  clear * - ro sr de p2 h ni
  omega
 .intro gp up zz fe hi
  have dz:d=0:=by omega
  subst d
  simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at up hi ⊢
  exact direct c0 (by omega) gp up fe hi
 .intro z t
  have dz:d=0:=by omega
  have l:=uct.zero pr (K2 cp (by omega)) AwT z
  subst d
  simpa only [Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 .intro z t
  have dz:d=0:=by omega
  have l:=uct.SOE pr (K2 cp (by omega)) AwT z
  subst d
  simpa only [Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 .intro gp hw he ht
  have dz:d=0:=by omega
  subst d
  simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at hw he ⊢
  exact uct.high pr (K2 cp (by omega)) gp hw he
theorem Ym.AFC.utH {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:A.AFC B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (MG Qw:K[X]) (x:L) {kind:ZR} (AGx:BYj D x kind)
  {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
  (bn:D.gj 1≠0) (qn:q≠0)
  (direct:JiM kind (data.pointNumbers x m) (ord x (ext (KT MG))) (ord x (ext (KT Qw)))
   (uhB D MG Qw x))
  :up7 kind (data.pointNumbers x m) (ord x (ext (KT MG))) (ord x (ext (KT Qw)))
   (uhB D MG Qw x):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (KT D.APd))=11*ord x (ext (KT LY))+n.leading+n.RE+
   4*n.Akp:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (KT (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (KT (D.gj 1)))=n.middle+ord x (ext (KT LY)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨node,low,_⟩:=AGx.site_values
 rw[ucj] at aa
 rw[ucj,ucj] at bb ro
 rw[ucj,ucj] at direct ⊢
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 rw[ucj] at node
 have ni:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have AwT:kind.isNode=0 ->0<(data.pointNumbers x m).Ajb ->(data.pointNumbers x m).AUI=0:=by
  intro away ha
  have loc:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
  have cp:IsCoprime A.G A.Ow.den:=by
   obtain ⟨u,v,h⟩:=A.Ow.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.AoP,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold Ym.G Brl
   calc
    _=u*(iv*C A.gamma)*A.Ow.num+v*A.Ow.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  have mn:LY≠0:=by
   intro z
   have h:=udu
   rw[z,natDegree_zero] at h
   omega
  have O:ord x (ext (KT LY))=0:=AGx.site_values.1.trans away
  change 0<ord x (ext (KT A.G)) at ha
  change ord x (ext (KT A.Y))=0
  rw[ucj] at ha O ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.Ow.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.Ow.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  have mm:(LY.map jK).eval x≠0:=by
   intro z
   have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
   omega
  have ym:(A.Y.map jK).eval x≠0:=by
   intro z
   have H:=congrArg (fun p:K[X]=>(p.map jK).eval x) loc
   simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
    z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
   exact mul_ne_zero mm (pow_ne_zero 4 dm) H
  rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
 apply K9 nb pr aa bb ro (ni.trans node.ge) _ _ (uct.Fo8 data bn qn p2 q2 r2 MG Qw AGx pr) direct AwT
 .unfold uhB
  rw[low]
  exact le_max_left _ _
 intro pn
 unfold uhB
 rw[low,ite_eq_right (by simp[pn])]
 exact le_trans (le_max_left _ _) (le_max_right _ _)
