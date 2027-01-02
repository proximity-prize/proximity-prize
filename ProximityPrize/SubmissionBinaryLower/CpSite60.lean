import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open O5
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => jO
attribute [local irreducible] jF
private lemma nz₂(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma XA{D:kA}{s:pX D}
 {p q:K[X]}{R T:E}(A:CQ s p q R T):
 IsCoprime A.G A.lU.den:=by
 obtain⟨u,v,h⟩:=A.lU.coprime
 let a:=C A.gamma⁻¹
 have b:a*C A.gamma=1:=by
  unfold a
  rw[<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine⟨u*a,v-u*a*A.nu,?_⟩
 unfold CQ.G aDT
 calc
  _=u*(a*C A.gamma)*A.lU.num+v*A.lU.den:=by ring
  _=_:=by rw[b,mul_one,h]
private lemma djE(x:L)(p q:K[X])(d:p≠0)(j:q≠0)
  (h:IsCoprime p q):ord x (ext (ji p))=0\/ord x (ext (ji q))=0:=by
 rw[LD,LD]
 by_contra! b
 have c:=(Polynomial.map_ne_zero_iff (jK).injective).mpr d
 have g:=(Polynomial.map_ne_zero_iff (jK).injective).mpr j
 have f:(p.map jK).eval x=0:=(rootMultiplicity_pos c).mp (by omega)
 have k:(q.map jK).eval x=0:=(rootMultiplicity_pos g).mp (by omega)
 obtain⟨u,v,e⟩:=h
 have a:=congrArg (fun z:K[X]=>(z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,f,k,mul_zero,add_zero] at a
 exact zero_ne_one a
lemma bAN{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(W:D.gj 1≠0)(N:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (H:q^2=(D.gj 2*D.gj 1).derivative)(J:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (a:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L){c:Tag}{v l:G}(h:Pass A r c v l):
  ∃ e m π₀:ℤ,ord x (ext (ji jF))=e/\
    (e=1->Fb D x=0->ord x (ext (ji (D.gj 2)))=1->
      ∀ j:ℤ,ord x (ext (ji (D.gj 1)))-e=4*j->2*j<m->m<=1)/\
    (e=1->Fb D x=0->∀ j:ℤ,ord x (ext A.lU.next)=2*j->
      m<=ord x (ext (ji (D.gj 2)))\/2*m<=ord x (ext (ji (D.gj 1)))-e)/\Cell c (ord x (ext A.lU.next)) (ord x (ext (ji A.G)))
    (ord x (ext (ji (D.gj 2)))) (ord x (ext (ji (D.gj 1)))-e)
    (ord x (ext (ji A.Y))) m
    (ord x (ext (PE p q r))-4*PA D x)
    (ord x (ext A.Q)) (-ord x (ext (Uy s q r)))
    (ord x (ext R)) (ord x (ext T)) (ord x (ext (ji q)))
    (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (Kr (C A.eta) B.num B.den))))
    (ord x (ext B.next)) (max 0 (-ord x (ext (A.ag5 B)))) π₀
    (ord x (ext (ji B.den))) (Fb D x) e (TN D x)
    (PA D x) (ord x (ext (ji A.lU.den))) (ord x (ext A.P)) (ord x v) (ord x l):=by
 obtain⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,pole66,pair72,lI⟩:=hBU A B p0 W N r p2 H J
  Rn Tn Φn norm width cap a x
 have t:=(_root_.map_ne_zero ext).mpr (A.bQE r p0 p2 H J norm)
 have V:=congrArg ext (A.bsm r p2 H J norm)
 rw[map_mul,map_pow] at V
 have b:=congrArg (ord x) V
 rw[sC x ((_root_.map_ne_zero ext).mpr A.lU.next_ne) (pow_ne_zero 2 t),tI x t] at b
 have bs:=u0v D x
 have w:=data.second_factor
 have S:=data.second_source
 have g0:0<=ord x (ext (ji A.G)):=by rw[LD];positivity
 have wb:(-ord x (ext (Uy s q r)))%2 =
   ord x (ext (ji (Kr (C A.eta) B.num B.den))):=by
  clear*-w S b
  omega
 have Gn:ext (ji A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _
  (fun z=>N ((IsFractionRing.injective K[X] E) (by
   have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
   rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
 have h0:0<=PA D x:=by unfold PA;split<;>decide
 have te:ord x (ext T)+(ord x (ext (PE p q r))-4*PA D x)+
   3*Fb D x>=0:=by
  have d:=u7t s p0 W p q r N p2 H J R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*PA D x <=
   ord x (ext (PE p q r))+3*Fb D x at d
  clear*-d
  omega
 have g1:0<=ord x (ext (ji (A.tA B))):=by rw[LD];positivity
 have h1:PA D x+Fb D x<=1:=by
  unfold Fb
  split
  ·rename_i d
   obtain⟨j,hj,hx⟩:=Finset.mem_map.mp d
   have l:=(Finset.mem_filter.mp hj).2
   rw[upg D j x hx.symm,if_neg (by omega)]
   decide
  ·unfold PA;split<;>decide
 have he:PA D x<=e:=by
  rw[<-me]
  by_cases n:∃ j:I,x=jK (BinaryIRSProfile.domain j)
  ·rw[ulo x n]
   unfold PA;split<;>decide
  rw[usX x n,u6F D x n]
 refine⟨e,m,piBound,me,pole66,pair72,⟨data,bs,g0,g1,node,wb,le_max_left _ _,lI,h0,h1,he,
  te,right41,eg8 A N r p2 H J Rn x,sharp,sharper,
  by rw[LD];positivity,
  djE x _ _ (fun z=>Gn (by rw[z,map_zero,map_zero])) A.lU.abU (XA A),?_,?_,?_⟩⟩
 ·intro k
  have y:=h.abl.mp k
  obtain⟨u,un,hd,_,Gprop,Yprop,phiProp⟩:=A.u1t B y
  have U:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr un))
  have F:ord x (ext (ji (C u)))=0:=uiZ x u
  have Yn:ext (ji A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic A.lU.coprime).ne_zero)
  have wa:ord x (ext (ji A.G))=ord x (ext (ji (A.tA B))):=by
   rw[Gprop,map_mul,map_mul,sC x U Gn,F,zero_add]
  have we:ord x (ext (ji A.Y))=ord x (ext (ji (Kr (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,sC x (pow_ne_zero _ U) Yn,tI x U,F,mul_zero,zero_add]
  have o:ord x (ext (A.ag5 B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,sC x U t,F,zero_add]
  have O:-ord x (ext (Uy s q r)) <=
    2*max 0 (-ord x (ext (A.ag5 B)))-ord x (ext A.lU.next):=by clear*-b o;omega
  refine⟨wa,we,O,?_,by intro hp;clear*-o b hp;omega,?_⟩
  ·intro i0 m0 a3 h1 z1
   have f:=data.factor
   have so:=data.source
   have wr:=data.wronskian
   have wc:=data.polar_lower
   apply eim s p0 p q r N p2 H J R T Rn norm a x a3<;>
    clear*-g0 i0 m0 a3 h1 z1 O f so wr wc<;>omega
  rw[hd,map_mul,map_mul,sC x U ((_root_.map_ne_zero ext).mpr (nz₂ _ A.lU.abU)),F,zero_add]
 ·intro k
  have Pn:A.P≠0:=fun z=>Bool.false_ne_true (k.symm.trans (h.abl.mpr z))
  have ab7:=A.aIC B
  have Wn:ext (ji (A.ab7 B))≠0:=by
   intro z
   have M:=congrArg ext ab7
   simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at M
   exact(_root_.map_ne_zero ext).mpr Pn M
  have g:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (ji (A.ab7 B))):=by
   have h:=congrArg ext ab7
   simp only[map_mul,map_pow] at h
   rw[h,sC x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),tI x Wn]
   rfl
  have wd:0<=ord x (ext (ji (A.ab7 B))):=by rw[LD];positivity
  have nn:=A.dhO W x Pn
  have f0:=(A.u15 W x).1
  have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear*-g;omega
  have ps:0<=ord x (ext A.P)+ord x (ext B.next):=by
   have d:0<=Fb D x/\Fb D x<=1:=by
    unfold Fb;split<;>omega
   clear*-w f0 nn S pe d
   omega
  have pd:ord x (ext B.next)<=ord x (ext A.P):=by clear*-g wd;omega
  exact⟨pd,ps,pe,pay Pn⟩
 rw[sub_add_cancel];exact h.Sp x
lemma site{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(f:D.gj 1≠0)(j:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (g:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)
  (b:R≠0)(d:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (a:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L){c:Tag}{v l:G}(h:Pass A r c v l):
  ∃ e m π₀:ℤ,Cell c (ord x (ext A.lU.next)) (ord x (ext (ji A.G)))
    (ord x (ext (ji (D.gj 2)))) (ord x (ext (ji (D.gj 1)))-e)
    (ord x (ext (ji A.Y))) m
    (ord x (ext (PE p q r))-4*PA D x)
    (ord x (ext A.Q)) (-ord x (ext (Uy s q r)))
    (ord x (ext R)) (ord x (ext T)) (ord x (ext (ji q)))
    (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (Kr (C A.eta) B.num B.den))))
    (ord x (ext B.next)) (max 0 (-ord x (ext (A.ag5 B)))) π₀
    (ord x (ext (ji B.den))) (Fb D x) e (TN D x)
    (PA D x) (ord x (ext (ji A.lU.den))) (ord x (ext A.P)) (ord x v) (ord x l):=by
 obtain⟨e,m,k,_,_,_,pr⟩:=bAN A B p0 f j r p2 g n b d Φn norm width cap a x h
 exact⟨e,m,k,pr⟩
