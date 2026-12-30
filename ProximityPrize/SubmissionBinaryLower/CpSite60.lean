import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => Ou
local notation "deg" => Mb
attribute [local irreducible] LY
private theorem B9Y (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem WU {D:Mt} {s:Ra D}
 {p q:K[X]} {R T:E} (A:Ym s p q R T):
 IsCoprime A.G A.Ow.den:=by
 obtain ⟨u,v,h⟩:=A.Ow.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[<-C_mul,inv_mul_cancel₀ A.AoP,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold Ym.G Brl
 calc
  _=u*(inv*C A.gamma)*A.Ow.num+v*A.Ow.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem G3y (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (KT p))=0\/ord x (ext (KT q))=0:=by
 rw[ucj,ucj]
 by_contra! KG
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X]=>(z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq
theorem D16 {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
  ∃ e m KZ:ℤ,ord x (ext (KT LY))=e/\
    (e=1->oM D x=0->ord x (ext (KT (D.gj 2)))=1->
      ∀ j:ℤ,ord x (ext (KT (D.gj 1)))-e=4*j->2*j<m→m<=1)/\
    (e=1->oM D x=0->∀ j:ℤ,ord x (ext A.Ow.next)=2*j->
      m<=ord x (ext (KT (D.gj 2)))\/2*m<=ord x (ext (KT (D.gj 1)))-e)/\Cell c (ord x (ext A.Ow.next)) (ord x (ext (KT A.G)))
    (ord x (ext (KT (D.gj 2)))) (ord x (ext (KT (D.gj 1)))-e)
    (ord x (ext (KT A.Y))) m
    (ord x (ext (udG p q r))-4*udQ D x)
    (ord x (ext A.Q)) (-ord x (ext (ud5 s q r)))
    (ord x (ext R)) (ord x (ext T)) (ord x (ext (KT q)))
    (ord x (ext (KT (A.WT B)))) (ord x (ext (KT (ACN (C A.eta) B.num B.den))))
    (ord x (ext B.next)) (max 0 (-ord x (ext (A.Akq B)))) KZ
    (ord x (ext (KT B.den))) (oM D x) e (uem D x)
    (udQ D x) (ord x (ext (KT A.Ow.den))) (ord x (ext A.P)) (ord x v) (ord x l):=by
 obtain ⟨e,m,A2Q,data,WW,D1X,AIl,me,KX,node,Bjx,FH9,Ov⟩:=Mr2 A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width Kw ADn x
 have Cmi:=(_root_.map_ne_zero ext).mpr (A.EYc r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.Dzf r p2 q2 r2 norm)
 rw[map_mul,map_pow] at ueq
 have A6w:=congrArg (ord x) ueq
 rw[Tp x ((_root_.map_ne_zero ext).mpr A.Ow.next_ne) (pow_ne_zero 2 Cmi),Vj x Cmi] at A6w
 have bs:=u0v D x
 have fact:=data.Zd
 have src:=data.ABq
 have g0:0<=ord x (ext (KT A.G)):=by rw[ucj];positivity
 have par:(-ord x (ext (ud5 s q r)))%2=
   ord x (ext (KT (ACN (C A.eta) B.num B.den))):=by
  clear * - fact src A6w
  omega
 have Gn:ext (KT A.G)≠0:=(_root_.map_ne_zero ext).mpr (B9Y _
  (fun z=>qn ((IsFractionRing.injective K[X] E) (by
   have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
   rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
 have h0:0<=udQ D x:=by unfold udQ;split<;>decide
 have te:ord x (ext T)+(ord x (ext (udG p q r))-4*udQ D x)+
   3*oM D x>=0:=by
  have low:=u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x
  change max 0 (-ord x (ext T))+4*udQ D x<=
   ord x (ext (udG p q r))+3*oM D x at low
  clear * - low
  omega
 have g1:0<=ord x (ext (KT (A.WT B))):=by rw[ucj];positivity
 have h1:udQ D x+oM D x<=1:=by
  unfold oM
  split
  .rename_i low
   obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp low
   have l:=(Finset.mem_filter.mp hj).2
   rw[upg D j x hx.symm,if_neg (by omega)]
   decide
  .unfold udQ;split<;>decide
 have he:udQ D x<=e:=by
  rw[<-me]
  by_cases n:∃ j:I,x=jK (BinaryIRSProfile.domain j)
  .rw[ulo x n]
   unfold udQ;split<;>decide
  rw[usX x n,u6F D x n]
 refine ⟨e,m,A2Q,me,Bjx,FH9,⟨data,bs,g0,g1,node,par,le_max_left _ _,Ov,h0,h1,he,
  te,D1X,ICz A qn r p2 q2 r2 Rn x,WW,AIl,
  by rw[ucj];positivity,
  G3y x _ _ (fun z=>Gn (by rw[z,map_zero,map_zero])) A.Ow.ASI (WU A),?_,?_,?_⟩⟩
 .intro k
  have Bfg:=h.oY.mp k
  obtain ⟨u,un,hd,_,Gprop,Yprop,phiProp⟩:=A.u1t B Bfg
  have uN:=(_root_.map_ne_zero ext).mpr (B9Y _ (C_ne_zero.mpr un))
  have u0:ord x (ext (KT (C u)))=0:=uiZ x u
  have Yn:ext (KT A.Y)≠0:=(_root_.map_ne_zero ext).mpr (B9Y _ (uic A.Ow.coprime).ne_zero)
  have gEq:ord x (ext (KT A.G))=ord x (ext (KT (A.WT B))):=by
   rw[Gprop,map_mul,map_mul,Tp x uN Gn,u0,zero_add]
  have yEq:ord x (ext (KT A.Y))=ord x (ext (KT (ACN (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,Tp x (pow_ne_zero _ uN) Yn,Vj x uN,u0,mul_zero,zero_add]
  have Dou:ord x (ext (A.Akq B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,Tp x uN Cmi,u0,zero_add]
  have rel: -ord x (ext (ud5 s q r))<=
    2*max 0 (-ord x (ext (A.Akq B)))-ord x (ext A.Ow.next):=by clear * - A6w Dou; omega
  refine ⟨gEq,yEq,rel,?_,by intro hp;clear * - Dou A6w hp;omega,?_⟩
  .intro i0 m0 a3 h1 z1
   have f:=data.factor
   have so:=data.source
   have wr:=data.tX
   have OJ:=data.AEc
   apply IEC s p0 p q r qn p2 q2 r2 R T Rn norm ADn x a3<;>
    clear * - g0 i0 m0 a3 h1 z1 rel f so wr OJ<;>omega
  rw[hd,map_mul,map_mul,Tp x uN ((_root_.map_ne_zero ext).mpr (B9Y _ A.Ow.ASI)),u0,zero_add]
 .intro k
  have Pn:A.P≠0:=fun z=>Bool.false_ne_true (k.symm.trans (h.oY.mpr z))
  have AFX:=A.B07 B
  have Wn:ext (KT (A.AFX B))≠0:=by
   intro z
   have aux:=congrArg ext AFX
   simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
   exact (_root_.map_ne_zero ext).mpr Pn aux
  have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (KT (A.AFX B))):=by
   have h:=congrArg ext AFX
   simp only[map_mul,map_pow] at h
   rw[h,Tp x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),Vj x Wn]
   rfl
  have pos:0<=ord x (ext (KT (A.AFX B))):=by rw[ucj];positivity
  have nn:=A.G1w bn x Pn
  have f0:=(A.u15 bn x).1
  have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear * - order;omega
  have ps:0<=ord x (ext A.P)+ord x (ext B.next):=by
   have low:0<=oM D x/\oM D x<=1:=by
    unfold oM;split<;>omega
   clear * - fact f0 nn src pe low
   omega
  have pd:ord x (ext B.next)<=ord x (ext A.P):=by clear * - order pos;omega
  exact ⟨pd,ps,pe,KX Pn⟩
 rw[sub_add_cancel];exact h.AGx x
theorem site {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
  ∃ e m KZ:ℤ,Cell c (ord x (ext A.Ow.next)) (ord x (ext (KT A.G)))
    (ord x (ext (KT (D.gj 2)))) (ord x (ext (KT (D.gj 1)))-e)
    (ord x (ext (KT A.Y))) m
    (ord x (ext (udG p q r))-4*udQ D x)
    (ord x (ext A.Q)) (-ord x (ext (ud5 s q r)))
    (ord x (ext R)) (ord x (ext T)) (ord x (ext (KT q)))
    (ord x (ext (KT (A.WT B)))) (ord x (ext (KT (ACN (C A.eta) B.num B.den))))
    (ord x (ext B.next)) (max 0 (-ord x (ext (A.Akq B)))) KZ
    (ord x (ext (KT B.den))) (oM D x) e (uem D x)
    (udQ D x) (ord x (ext (KT A.Ow.den))) (ord x (ext A.P)) (ord x v) (ord x l):=by
 obtain ⟨e,m,k,_,_,_,pr⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x h
 exact ⟨e,m,k,pr⟩
