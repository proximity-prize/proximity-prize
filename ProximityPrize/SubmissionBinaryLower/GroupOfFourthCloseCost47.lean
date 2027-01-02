import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.jZ
section
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 210000
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
def uix(x:F)(a:E)(d:ℤ):Prop:=a≠0->d<=ord x a
namespace uix
variable {x:F}{a b v:FractionRing F[X]}{m n:ℤ}
lemma mk{d:ℤ}(h:a=0\/d<=ord x a):uix x a d:=
 fun b=>h.resolve_left b
lemma ws(h:uix x a m):a=0\/m<=ord x a:=or_iff_not_imp_left.mpr h
lemma OX(x:F)(a:E):uix x a (ord x a):=fun _=>le_rfl
lemma we(h:uix x a m)(l:n<=m):uix x a n:=fun b=>l.trans (h b)
lemma mul(c:uix x a m)(d:uix x b n):uix x (a*b) (m+n):=by
 intro e
 obtain⟨an,bn⟩:=mul_ne_zero_iff.mp e
 rw[sC x an bn]
 exact add_le_add (c an) (d bn)
lemma add(c:uix x a m)(d:uix x b n):uix x (a+b) (min m n):=
 fun e=>uhn x e c.ws d.ws
lemma pow(h:uix x a m)(i:ℕ)(z:i≠0:=by decide):uix x (a^i) (i*m):=by
 intro c
 have b:a≠0:=by intro d;rw[d,zero_pow z] at c;exact c rfl
 rw[tI x b]
 exact mul_le_mul_of_nonneg_left (h b) (by positivity)
lemma root(h:uix x a m)(e:rationalDerivative a=b^2):uix x b (m/2):=
 mk (u85 x e _ h.ws)
lemma quotient(h:uix x a m)(e:b≠0):uix x (a/b) (m-ord x b):=by
 intro d
 have c:a≠0:=by intro z;rw[z,zero_div] at d;exact d rfl
 rw[Xq x c e]
 have:=h c;omega
lemma bmp(h:uix x (a^2*v) n)(c:uix x a m)
  {r:ℤ}(d:0<=r)(f:0< r->v≠0/\ord x v= -r)(g:n<=2*m):
  uix x a ((r+n+1)/2):=by
 intro b
 rcases eq_or_lt_of_le d with z|p
 ·have:=c b
  omega
 obtain⟨vn,ov⟩:=f p
 have e:=h (mul_ne_zero (pow_ne_zero _ b) vn)
 rw[sC x (pow_ne_zero _ b) vn,tI x b,ov] at e
 omega
end uix
end
section
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
section
structure b3G (x:F)(a b c p q r:E)(d B m:ℤ):Prop where
 p0:uix x p (max (2*d+d%2) ((m+3*d+d%2+max (d%2) B+1)/2))
 q0:3*d+d%2<=ord x q
 r0:uix x r (max (d+d%2) ((m+d+d%2+max (d%2) B+1)/2))
 p1:uix x p ((ord x a+max (d%2) B)/2)
 q1:m+5*d+2*(d%2)<=2*ord x q
 r1:uix x r ((ord x b+max (d%2) B)/2)
lemma jWs(x:F){a b c p q r v g f e:E}(G:q≠0)
  {d B m:ℤ}(dp:1<=d)(b0:0<=B)(b1:B<=1)
  (P:4*d+d%2<=ord x a)(Q:2*d+d%2<=ord x b)(n:uix x c (max (d%2) B))
  (k:uix x g (3*d+d%2))(j:uix x f (d+d%2))(h:uix x e 0)
  (m0:0<=m)(o:0< m->v≠0/\ord x v= -m)
  (R:rationalDerivative (a*c)=p^2)(T:rationalDerivative (a*b)=q^2)
  (V:rationalDerivative (b*c)=r^2)
  (S:p^2*v=a*e+c*g)(U:q^2*v=a*f+b*g)(W:r^2*v=b*e+c*f):
  b3G x a b c p q r d B m:=by
 have s:=uix.OX x a
 have t:=uix.OX x b
 have w:=(s.mul n).root R
 have i:=((s.mul t).root T) G
 have y:=(t.mul n).root V
 have A:=s.we P
 have C:=t.we Q
 have M:uix x (p^2*v) (3*d+d%2+max (d%2) B):=by
  rw[S]
  exact((A.mul h).add (n.mul k)).we (by omega)
 have N:uix x (q^2*v) (5*d+2*(d%2)):=by
  rw[U]
  exact((A.mul j).add (C.mul k)).we (by omega)
 have O:uix x (r^2*v) (d+d%2+max (d%2) B):=by
  rw[W]
  exact((C.mul h).add (n.mul j)).we (by omega)
 have u:uix x p (2*d+d%2):=w.we (by omega)
 have D:3*d+d%2<=ord x q:=by omega
 have z:uix x r (d+d%2):=y.we (by omega)
 have H:=M.bmp u m0 o (by omega)
 have cq:=N.bmp ((uix.OX x q).we D) m0 o (by omega) G
 have J:=O.bmp z m0 o (by omega)
 refine⟨?_,D,?_,w,by omega,y⟩
 ·intro l
  have:=H l
  exact max_le (u l) (by omega)
 ·intro l
  have:=J l
  exact max_le (z l) (by omega)
lemma b3G.det{x:F}{a b c p q r M k:E}{d B m:ℤ}(h:b3G x a b c p q r d B m)
  (n:q≠0)(g:M≠0)(l:k≠0)(j:M^2*k=p^2+q*r)(o:B<=1):
  4*d+2*(d%2)<=ord x k+2*ord x M/\m+3*d+d%2+B<=ord x k+2*ord x M /\
  min (ord x a-1+max (d%2) B) (ord x q+(ord x b+max (d%2) B)/2)<=ord x k+2*ord x M:=by
 have f (u:ℤ)(pc:p≠0->u<=2*ord x p)(rc:r≠0->u<=ord x q+ord x r):
   u<=ord x k+2*ord x M:=by
  have:=drB x n g l j u
   (or_iff_not_imp_left.mpr pc) (or_iff_not_imp_left.mpr rc)
  omega
 have q0:=h.q0
 have q1:=h.q1
 refine⟨f _ ?_ ?_,f _ ?_ ?_,f _ ?_ ?_⟩
 ·intro e;have:=h.p0 e;omega
 ·intro e;have:=h.r0 e;omega
 ·intro e;have:=h.p0 e;omega
 ·intro e;have:=h.r0 e;omega
 ·intro e;have:=h.p1 e;omega
 ·intro e;have:=h.r1 e;omega
end
section
lemma b3G.shift{x:F}{a b c p q r M v U:E}{d B m:ℤ}(h:b3G x a b c p q r d B m)
  (e:M≠0)(f:U≠0)(g:U=(r+q*v^2)/M^2)
  (j:uix x v (-m)):
  -ord x U<=max (-d-d%2) (2*m-ord x q)+2*ord x M:=by
 have z:=((h.r0.add ((uix.OX x q).mul (j.pow 2))).quotient (pow_ne_zero 2 e))
 rw[<-g,tI x e] at z
 have:=z f
 omega
private lemma flH(x:F){a p q:E}
  (d:a≠0)(e:q≠0){v:ℤ}
  (c:p=0\/v<=ord x p):
  Hj (a*p/q)=0\/(ord x a+v-ord x q)/2<=ord x (Hj (a*p/q)):=by
 apply hDY
 by_cases b:p=0
 ·exact Or.inl (by rw[b,mul_zero,zero_div])
 rw[Xq x (mul_ne_zero d b) e,sC x d b]
 exact Or.inr (by have h:=c.resolve_left b;omega)
private lemma flG(x:F)(u:E)(h:ℤ)
  (a:rationalDerivative u=0\/2*h<=ord x (rationalDerivative u)):
  Hj u=0\/h<=ord x (Hj u):=by
 by_cases z:Hj u=0
 ·exact Or.inl z
 have b:rationalDerivative u≠0:=pow_ne_zero _ z
 have e:=a.resolve_left b
 change 2*h<=ord x ((Hj u)^2) at e
 rw[tI x z] at e
 change 2*h<=2*ord x (Hj u) at e
 exact Or.inr (by omega)
lemma b3G.middle{x:F}{a b c p q r g R M gamma P v:E}{d B m:ℤ}
  (h:b3G x a b c p q r d B m)
  (w:b≠0)(y:q≠0)(j:M≠0)(o:g≠0)(γn:gamma≠0)
  (l:R≠0)(s:P≠0)(γ0:ord x gamma=0)
  (n:Hj (b*v)=Hj (b*p/q)+gamma*M*R/g*P)
  (t:uix x (rationalDerivative (b*v)) (d+d%2)):
  ord x g-ord x M-ord x R+min ((d+1)/2)
   ((ord x b+max (2*d) ((m+3*d+2*(d%2)+1)/2)-ord x q)/2)<=ord x P:=by
 let e:=gamma*M*R/g*P
 have f:e≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn j) l) o) s
 have left:=flG x (b*v) ((d+1)/2) (t.we (by omega)).ws
 have right:=flH x w y (h.p0.we
  (show max (2*d) ((m+3*d+2*(d%2)+1)/2)<=_ from by omega)).ws
 have k:e=Hj (b*v)+Hj (b*p/q):=by
  have u:Hj (b*v)=Hj (b*p/q)+e:=n
  rw[u,add_comm (Hj (b*p/q)) e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:=uhn x (k ▸ f) left right
 rw[<-k] at z
 unfold e at z
 rw[sC x (div_ne_zero (mul_ne_zero (mul_ne_zero γn j) l) o) s,
  Xq x (mul_ne_zero (mul_ne_zero γn j) l) o,
  sC x (mul_ne_zero γn j) l,sC x γn j,γ0,zero_add] at z
 omega
end
section
lemma mKT(x:F){a b c v M gamma d U H g R:E}
  (j:a≠0)(h:M≠0)(γn:gamma≠0)(γ0:ord x gamma=0)(yn:d≠0)
  (o:U≠0)(r:g≠0)
  (e:H=gamma^4*a*M^3*d*U^4)
  (n:H=a*v^4+b*v^2+c)(t:R=g*U)
  {m k:ℤ}(p:uix x v (-m))(q:uix x c k):
  4*(ord x g-ord x R)<=ord x d +
   max (ord x a+3*ord x M-k)
    (max (4*m+3*ord x M) (2*m+ord x a+3*ord x M-ord x b)):=by
 have s:H≠0:=e.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 γn) j) (pow_ne_zero 3 h)) yn) (pow_ne_zero 4 o)
 have f:=(((uix.OX x a).mul (p.pow 4)).add
  ((uix.OX x b).mul (p.pow 2))).add q
 rw[<-n] at f
 have l:=f s
 rw[e,sC x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) j)
  (pow_ne_zero 3 h)) yn) (pow_ne_zero 4 o),
  sC x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) j) (pow_ne_zero 3 h)) yn,
  sC x (mul_ne_zero (pow_ne_zero 4 γn) j) (pow_ne_zero 3 h),
  sC x (pow_ne_zero 4 γn) j,tI x γn,tI x h,tI x o,γ0] at l
 rw[t,sC x r o]
 omega
end
end
section
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
open ubQ.ub2 ubQ.ub2.ubr Hv
open VE
attribute [local irreducible] jF
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
section
structure uh7 (D:kA)(t:K[X]):Prop where
 tn:t≠0
 att:t^3∣Mi D 2/\t∣Mi D 1/\∃A B:K[X],D.gj 2=t^4*A/\D.gj 1=t^2*B/\t∣t.derivative*A /\
  t∣t.derivative*B/\t∣t.derivative*D.gj 0
 clear:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0
namespace uh7
variable {t:K[X]}(f:uh7 D t)
lemma bmX{i:I}(j:D.k i=1){x:L}(g:x=jK (BinaryIRSProfile.domain i))
  (d:0< ord x (ext (ji t)))(f:uh7 D t):
  uix x (ext (ji (D.gj 0))) 1:=by
 rw[g,LD,<-eq_rootMultiplicity_map (jK).injective] at d
 have n:t.eval (BinaryIRSProfile.domain i)=0:=
  (rootMultiplicity_pos f.tn).mp (by omega)
 obtain⟨_,_,a,b,ea,eb,_⟩:=f.att
 have h:=uqS (D:=D) i
 rw[j,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at h
 have e:=(dvd_iff_isRoot.mp h)
 simp only[IsRoot,eval_add,eval_mul,eval_pow,n,zero_pow (by decide:(4:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
 intro c
 have l:D.gj 0≠0:=by intro z;rw[z,map_zero,map_zero] at c;exact c rfl
 have m:=(rootMultiplicity_pos l).mpr e
 rw[g,LD,<-eq_rootMultiplicity_map (jK).injective]
 omega
lemma iUT{x:L}{a:oY}(b:ax8 D x a)
  (d:0< ord x (ext (ji t)))(f:uh7 D t):
  a.isNode=a.qW/\a.RO=0 /\
  ∃ B:ℤ,0<=B/\B<=a.qW/\(a=.one->B=1) /\
   uix x (ext (ji (D.gj 0))) B:=by
 have c (i:I)(xi:x=jK (BinaryIRSProfile.domain i))(hk:2<=D.k i):False:=by
  rw[xi,LD,<-eq_rootMultiplicity_map (jK).injective] at d
  exact f.clear i hk ((rootMultiplicity_pos f.tn).mp (by omega))
 have e:uix x (ext (ji (D.gj 0))) 0:=
  fun _=>by rw[LD];positivity
 cases b with
 | high i xi hi _=>exact(c i xi hi.ge).elim
 | exception i xi ex=>exact(c i xi ex.1.ge).elim
 | three i xi hi=>exact(c i xi (by omega)).elim
 | one i xi hi=>exact⟨rfl,rfl,1,by decide,by decide,fun _=>rfl,f.bmX hi xi d⟩
 | zero i xi hi=>exact⟨rfl,rfl,0,by decide,by decide,by simp,e⟩
 | exterior h=>exact⟨rfl,rfl,0,by decide,by decide,by simp,e⟩
end uh7
end
namespace uh7
section
lemma nz{u:K[X]}(a:u≠0):ji u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr a
lemma nzL{u:K[X]}(a:u≠0):ext (ji u)≠0:=
 (_root_.map_ne_zero ext).mpr (nz a)
lemma nL:ext (ji jF)≠0:=nzL (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma wrD(D:kA)(i j:Fin 3)(z:K[X])(e:z^2=(D.gj i*D.gj j).derivative):
  rationalDerivative (ext (ji (D.gj i))*ext (ji (D.gj j)))=ext (ji z)^2:=by
 rw[<-map_mul,<-map_mul,uh8,ufU,
  <-e,map_pow,map_pow]
lemma wrV(s:pX D)(i j:Fin 3)(z:K[X])(e:z^2=(D.gj i*D.gj j).derivative):
  ext (ji z)^2*ext (Ec s)=
   ext (ji (D.gj i))*ext (ji (Mi D j))+
   ext (ji (D.gj j))*ext (ji (Mi D i)):=by
 have h:=congrArg ext (uy7 s i j)
 rw[<-e] at h
 simpa only[Mi,map_add,map_mul,map_pow] using h
noncomputable def bI5 (x:L)(v:EL):ℤ:=max 0 (-ord x v)
lemma hv4(x:L)(v:EL):uix x v (-bI5 x v):=by
 intro a
 unfold bI5
 omega
lemma mp(x:L)(v:EL)(a:0< bI5 x v):v≠0/\ord x v= -bI5 x v:=by
 unfold bI5 at a ⊢
 refine⟨?_,by omega⟩
 intro z
 rw[z,uli] at a
 omega
lemma m1B{t:K[X]}(f:uh7 D t)(s:pX D)(l:D.gj 1≠0)(v:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(e:q^2=(D.gj 2*D.gj 1).derivative)
  (g:r^2=(D.gj 1*D.gj 0).derivative)(x:L)(B:ℤ)
  (m:0< ord x (ext (ji t)))(j:0<=B)(k:B<=1)
  (o:uix x (ext (ji (D.gj 0))) B):
  let d:=ord x (ext (ji t))
  4*d+d%2<=ord x (ext (ji (D.gj 2))) /\
  2*d+d%2<=ord x (ext (ji (D.gj 1))) /\
  uix x (ext (ji (D.gj 0))) (max (d%2) B) /\
  uix x (rationalDerivative (ext (ji (D.gj 1))*ext (Ec s))) (d+d%2) /\
  b3G x (ext (ji (D.gj 2))) (ext (ji (D.gj 1))) (ext (ji (D.gj 0)))
   (ext (ji p)) (ext (ji q)) (ext (ji r)) d B (bI5 x (ext (Ec s))):=by
 intro d
 obtain⟨fa,fb',fc,fd,fe⟩:=jdm x f.tn D.GV l
  (hBl D x 2) (hBl D x 1) f.att
 have a {u:K[X]}{n:ℤ}(h:u=0\/n<=ord x (ext (ji u))):uix x (ext (ji u)) n:=by
  intro b
  exact h.resolve_left (by intro z;rw[z,map_zero,map_zero] at b;exact b rfl)
 have c:uix x (ext (ji (D.gj 0))) (max (d%2) B):=fun b=>max_le (a fc b) (o b)
 refine⟨fa,fb',c,?_,?_⟩
 ·rw[<-map_mul,uh8,us8]
  exact a fe
 ·exact jWs x (nzL v) m j k fa fb' c (a fd) (a fe)
   (fun _=>by rw[LD];positivity) (le_max_left _ _) (mp x _)
   (wrD D 2 0 p p2) (wrD D 2 1 q e) (wrD D 1 0 r g)
   (wrV s 2 0 p p2) (wrV s 2 1 q e) (wrV s 1 0 r g)
end
section
lemma MS{t:K[X]}(f:uh7 D t)(data:A.OR B r)(p0:s.P0≠0)
  (bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)(x:L)(m:ℤ)(g:oY)
  (w:ax8 D x g)(pr:aaH g (data.Em x m)):
  ukf 0 (2*ord x (ext (ji t))) (ord x (ext (ji t))) g (data.Em x m):=by
 let d:=ord x (ext (ji t))
 have dn:0<=d:=by unfold d;rw[LD];positivity
 rcases eq_or_lt_of_le dn with dz|V
 ·unfold d at dz
  rw[<-dz]
  exact .inl ⟨rfl,mul_zero 2,rfl⟩
 obtain⟨low,three,l,l0,li,one,cl⟩:=f.iUT w V
 have l1:l<=1:=li.trans (by cases g<;>decide)
 obtain⟨aa,bb,cc,bd,h⟩:=f.m1B s bn qn p2 q2 r2 x l V l0 l1 cl
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let c:=ext (ji (D.gj 0))
 let j:=ext (ji q)
 let o:=ext (ji p)
 let Q:=ext (ji r)
 let v:=ext (Ec s)
 let k:=ext (PE p q r)
 let M:=ext (ji jF)
 let γ:=ext (ji (C A.gamma))
 let u:=ext (ji (Kr (C A.eta) B.num B.den))
 let U:=ext data.direction
 let H:=ext ((D.f1.map ji).eval (Ec s))
 let n:=data.Em x m
 have N:M≠0:=nL
 have J:j≠0:=nzL qn
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr data.bis
 have F:M^2*k=o^2+j*Q:=by
  unfold k PE
  rw[map_div₀,map_add,map_pow,map_mul,map_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero _ N)
 have y:ord x M=g.qW:=w.aiF.1.trans low
 obtain⟨k0,km,ka⟩:=h.det J N kn F l1
 have i:ord x k=2*n.determinantRoot:=pr.det_eq
 have γn:γ≠0:=nzL (C_ne_zero.mpr A.gamma_ne)
 have γz:ord x γ=0:=uiZ x _
 have un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne
 have gn:ext (ji (A.tA B))≠0:=nzL data.secondG_ne
 have yn:u≠0:=nzL (uic B.coprime).ne_zero
 have sl:H=γ^4*a*M^3*u*U^4:=by
  simpa only[H,γ,a,M,u,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have O:H=a*v^4+b*v^2+c:=by
  unfold H
  rw[(unF s).1]
  simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  rfl
 have re:ext R=ext (ji (A.tA B))*U:=by simpa only[U,map_mul] using congrArg ext data.R_eq
 have sp:=mKT x (nzL D.GV) N γn γz yn un gn sl O re (hv4 x v) cc
 have sh:=(ukT s p0 q r q2 r2)
 have us:=h.shift N ((_root_.map_ne_zero ext).mpr sh) (by
  simp only[Uy,M,v,map_div₀,map_add,map_mul,map_pow]) (hv4 x v)
 have pn:A.P≠0:=by
  intro z
  have eq:=A.aIC B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.a2g)) eq.symm
 have W:ext (ji A.G)≠0:=by
  have e:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  intro z
  apply J
  unfold j
  rw[e,map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
 have T:Hj (b*v)=Hj (b*o/j)+γ*M*ext R/ext (ji A.G)*ext A.P:=by
  have bo:=congrArg ext (A.cqS qn 0).2.1
  rw[mul_div_assoc b o j]
  simpa only[b,v,o,j,γ,M,map_add,map_zero,mul_zero,add_zero,map_mul,map_div₀,<-uts] using bo
 have md:=h.middle (nzL bn) J N W γn ((_root_.map_ne_zero ext).mpr data.am0)
  ((_root_.map_ne_zero ext).mpr pn) γz T bd
 have S:n.middle+g.qW=ord x b:=by
  change ord x b-ord x M+g.qW=_
  rw[y,sub_add_cancel]
 have ad:ord x a=n.leading:=rfl
 have qd:ord x j=n.wronskianOrder:=rfl
 change 4*d+d%2<=ord x a at aa
 change 2*d+d%2<=ord x b at bb
 change 4*d+2*(d%2)<=ord x k+2*ord x M at k0
 change _<=ord x k+2*ord x M at km ka
 have pt:uuB d g n l (bI5 x v):=by
  refine⟨low,three,l0,li,one,V,aa,?_,le_max_left _ _,h.q0,h.q1,?_,?_,?_,?_,?_,?_⟩
  ·rw[S];exact bb
  ·rw[i,y] at k0;omega
  ·rw[i,y] at km;exact km
  ·rw[i,y] at ka;rw[S];exact ka
  ·change 4*(n.secondNumerator-n.firstDirection)<=n.finalSource+
    max (n.leading+3*ord x M-max (d%2) l) (max (4*bI5 x v+3*ord x M)
     (2*bI5 x v+n.leading+3*ord x M-ord x b)) at sp
   rw[y,<-S,show ∀z:ℤ,z+3*g.qW-(n.middle+g.qW)=
    z+2*g.qW-n.middle from fun z=>by ring] at sp
   exact sp
  ·rw[y] at us;exact us
  ·rw[S]
   rw[y] at md;exact md
 exact .inr (.inr ⟨rfl,rfl,l,bI5 x v,pt⟩)
end
end uh7
end GlobalBridge
end
end
end ProximityPrize.SubmissionBinaryLower.jZ
end
end UnitGroupOfFourthMoveGlobal47
section UnitGroupOfFourthCloseCost47
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open ufC jZ BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
namespace u9d
section
lemma b9B:jF≠0:=by
 intro a
 have v:=Hv.UZ
 rw[a,natDegree_zero] at v
 omega
lemma inh(p:K[X])(h:p≠0):ji p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
noncomputable def btJ (q:K[X]):K[X]:=(jF*q).derivative
noncomputable def jM (a b q:K[X]):K[X]:=((a*b)*(jF*q)).derivative
noncomputable def hM (p q r:K[X]):K[X]:=p^2+q*r
lemma fQP(A:CQ s p q R T):
  ji (btJ q)=(ji A.G)^2*A.Q^2:=by
 have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 rw[btJ,<-ufU,map_mul,h,
  show ji jF*(A.lU.next*(ji A.G)^2)=
   (ji A.G)^2*(ji jF*A.lU.next) by ring,
  TA,uhJ,zero_mul,zero_add]
 rfl
lemma gyj(A:CQ s p q R T):
  ji (jM (D.gj 2) (D.gj 1) q)=(ji jF*A.lU.next*ji A.G)^2*A.P^2:=by
 have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 have b:ji (D.gj 2*D.gj 1)=ji jF*St D:=by
  unfold St
  rw[mul_comm (ji jF),div_mul_cancel₀ _ (inh _ b9B)]
 have a:St D=A.lU.next^2*ji A.Y:=A.lU.factor
 rw[jM,<-ufU,map_mul,b.trans (congrArg (ji jF * ·) a),(map_mul ji jF q).trans (congrArg (ji jF * ·) h),
  show ji jF*(A.lU.next^2*ji A.Y)*
   (ji jF*(A.lU.next*(ji A.G)^2))=
   (ji jF*A.lU.next*ji A.G)^2*(A.lU.next*ji A.Y) by ring,
  TA,uhJ,zero_mul,zero_add]
 rfl
lemma glK(data:A.OR B r):
  ji (hM p q r)=(ji jF)^2*A.adO^2:=by
 have h:=data.det
 unfold PE at h
 rw[hM,map_add,map_mul,map_pow,(div_eq_iff (pow_ne_zero 2 (inh _ b9B))).mp h,mul_comm]
lemma Gne(A:CQ s p q R T)(a:q≠0):ji A.G≠0:=by
 have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 intro z
 exact inh _ a (by rw[h,z];ring)
lemma gG4(data:A.OR B r):A.P≠0:=by
 intro z
 have a:=A.aIC B
 rw[z] at a
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.a2g)) a.symm
lemma gG5(data:A.OR B r):A.Q≠0:=by
 have e:A.Q=B.next*(ji (A.tA B))^2:=B.wronskian
 rw[e]
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.secondG_ne))
lemma dxH(data:A.OR B r)(b:q≠0):
  hM p q r≠0/\btJ q≠0/\jM (D.gj 2) (D.gj 1) q≠0:=by
 refine⟨?_,?_,?_⟩
 ·intro a
  have e:=glK data
  rw[a,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (inh _ b9B)) (pow_ne_zero 2 data.root_ne) e.symm
 ·intro a
  have e:=fQP A
  rw[a,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (Gne A b)) (pow_ne_zero 2 (gG5 data)) e.symm
 ·intro a
  have e:=gyj A
  rw[a,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2
   (mul_ne_zero (mul_ne_zero (inh _ b9B) A.lU.next_ne) (Gne A b)))
   (pow_ne_zero 2 (gG4 data)) e.symm
end
section
noncomputable abbrev ordK (x:L)(p:K[X]):=ord x (ext (ji p))
noncomputable abbrev aOx (x:L)(p:E):=ord x (ext p)
lemma lift{a:E}(b:a≠0):ext a≠0:=(_root_.map_ne_zero ext).mpr b
lemma om(x:L){a b:E}(c:a≠0)(d:b≠0):
  aOx x (a*b)=aOx x a+aOx x b:=by
 unfold aOx
 rw[map_mul,sC x (lift c) (lift d)]
lemma opw(x:L){a:E}(b:a≠0)(n:ℕ):
  aOx x (a^n)=(n:ℤ)*aOx x a:=by
 unfold aOx
 rw[map_pow,tI x (lift b)]
lemma km(x:L){a b:K[X]}(c:a≠0)(d:b≠0):
  ordK x (a*b)=ordK x a+ordK x b:=by
 change aOx x _=_
 rw[map_mul,om x (inh _ c) (inh _ d)]
lemma kpw(x:L){a:K[X]}(b:a≠0)(n:ℕ):
  ordK x (a^n)=(n:ℤ)*ordK x a:=by
 change aOx x _=_
 rw[map_pow,opw x (inh _ b)]
structure euT (D:kA)(p q r:K[X])(x:L)(d:ℤ):Prop where
 nm:ordK x jF=0
 b:ordK x (D.gj 1)=ordK x (D.gj 2)+2*d
 ql:ordK x q=ordK x (D.gj 2)+d
 hl:ordK x (hM p q r)=2*ordK x (D.gj 2)+4*d
 jl:ordK x (jM (D.gj 2) (D.gj 1) q)=3*(ordK x (D.gj 2)+d)
 wl:ordK x (btJ q)=ordK x (D.gj 2)+d
lemma euT.raw(data:A.OR B r)(v:q≠0)
  {x:L}{d m:ℤ}(w:euT D p q r x d)
  (f:aaH .exterior (data.Em x m)):
  byW d .exterior (data.Em x m):=by
 obtain⟨nm,b,ql,hl,jl,wl⟩:=w
 have c:=Gne A v
 have g:=A.lU.next_ne
 have a:=inh _ b9B
 have l:=gG4 data
 have n:=gG5 data
 have u:=inh _ data.secondG_ne
 have M:=inh _ (dxH data v).1
 have y:aOx x (PE p q r)=2*ordK x (D.gj 2)+4*d:=by
  have e:PE p q r*(ji jF)^2=ji (hM p q r):=by
   rw[data.det,glK data,mul_comm]
  have k:PE p q r≠0:=by
   rw[data.det]
   exact pow_ne_zero _ data.root_ne
  have j:=congrArg (aOx x) e
  rw[om x k (pow_ne_zero _ a),opw x a] at j
  change aOx x (ji jF)=_ at nm
  change aOx x (ji (hM p q r))=_ at hl
  rw[hl,nm] at j
  simpa using j
 have o:=congrArg (aOx x) (gyj A)
 rw[om x (pow_ne_zero _ (mul_ne_zero (mul_ne_zero a g) c))
   (pow_ne_zero _ l),opw x (mul_ne_zero (mul_ne_zero a g) c),opw x l,
  om x (mul_ne_zero a g) c,om x a g] at o
 have h:=congrArg (aOx x) (fQP A)
 rw[om x (pow_ne_zero _ c) (pow_ne_zero _ n),opw x c,opw x n] at h
 have J:A.Q=B.next*(ji (A.tA B))^2:=B.wronskian
 rw[J,om x B.next_ne (pow_ne_zero _ u),opw x u] at h
 have s:=f.first_factor
 have z:=f.first_source_simple
 have C:=f.second_factor
 have N:=f.second_source_simple
 have H:=f.wronskian
 change ordK x (D.gj 2)+(ordK x (D.gj 1)-ordK x jF)=2*aOx x A.lU.next+ordK x A.Y at s
 change ordK x A.Y=0\/ordK x A.Y=1 at z
 change aOx x A.lU.next=2*aOx x B.next+_ at C
 change ordK x q=aOx x A.lU.next+2*aOx x (ji A.G) at H
 change aOx x (ji jF)=_ at nm
 change aOx x (ji (jM (D.gj 2) (D.gj 1) q))=_ at jl
 change aOx x (ji (btJ q))=_ at wl
 rw[nm,jl] at o
 rw[wl] at h
 have t:ordK x jF=0:=nm
 rw[t] at s
 refine⟨rfl,rfl,?_,y,ql,?_,?_⟩
 ·change ordK x (D.gj 1)-ordK x jF=_
  rw[t,sub_zero];exact b
 ·change 2*aOx x A.P=ordK x (D.gj 2)+d
  omega
 ·change aOx x (ji (A.tA B))=0
  omega
end
end u9d
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace HE
variable {f}(j:f.HE)
namespace Iu
variable {j}(p:j.Iu)
open ucl ucl.u9d
section
lemma l3v(A G g U V P Q C D:K[X])
  (k:g≠0)(l:g*P=Q^2)
  (e:g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0):
  V^8*discr A (G*g*U^2) C=U^8*discr A (G*g*V^2) D:=by
 have r:g*(A*G*P).derivative=P*(A*G*g).derivative:=by
  have d:=congrArg derivative l
  rw[RA,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have o:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))=(A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have h:=congrArg derivative o
 rw[RA,derivative_mul,RA,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),ufG,
  zero_mul,zero_add,derivative_mul (f:=U^4),ufG,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),RA,RA,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at h
 have n:=(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ k)
 have p:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
   (G*g*U*V)^2*Q^2:=by
  rw[<-l]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have j:=congrArg derivative p
 simp only[derivative_add,derivative_mul,RA,ufG,
   zero_mul,mul_zero,zero_add,add_zero] at j
 have b:g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
   P^2*(A*G*g).derivative=0:=by
  simpa only[derivative_mul] using j
 have q:V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative:=by
  linear_combination n-(U^4*(A*D).derivative+
   U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
 have a (X₁ X₂:K[X]):
   discr A (G*g*X₁^2) X₂=(A*X₂).derivative^2+
    X₁^4*(A*G*g).derivative*(G*g*X₂).derivative:=by
  unfold discr
  rw[show A*(G*g*X₁^2)=A*G*g*X₁^2 by ring,
    show G*g*X₁^2*X₂=G*g*X₂*X₁^2 by ring,
    derivative_mul (f:=A*G*g),RA,mul_zero,add_zero,
    derivative_mul (f:=G*g*X₂),RA,mul_zero,add_zero]
  ring
 rw[a,a]
 have c:=congrArg (fun t:K[X]=>t^2) q
 change (_:K[X])^2=(_+_)^2 at c
 rw[add_pow_char _ _ 2] at c
 have m:=congrArg (fun t:K[X]=>t^2) r
 change (_:K[X])^2=_^2 at m
 apply mul_left_cancel₀ (pow_ne_zero 2 k)
 linear_combination g^2*c+U^4*V^4*m+U^4*V^4*(A*G*g).derivative*b -
  (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])
lemma hBB(z:K)(e:z∈S):
  discr (f.a z) (f.H*f.b z) (f.c z) =
   (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z):=by
  rw[j.ea _ e,p.br z e,show f.c z=j.h z*j.Pz z from j.ec _ e]
  have d (h u v:K[X]):(h*u*(h*v)).derivative=h^2*(u*v).derivative:=by
   rw[show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
    RA,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[d,d,d]
  ring
lemma l3w(z y:K)(m:z∈S)(l:y∈S):
  (j.h z)^4*(p.r z)^8*discr (f.a y) (f.H*f.b y) (f.c y) =
   (j.h y)^4*(p.r y)^8*discr (f.a z) (f.H*f.b z) (f.c z):=by
 let c:=x q y+x q z
 have k:p.g*(j.P*c^2)=(p.L*c)^2:=by rw[<-mul_assoc,p.lp,mul_pow]
 have e:p.g^2*p.r z^4*j.Pz y+p.g^2*p.r y^4*j.Pz z+j.A*(j.P*c^2)^2+
   f.H*p.g^2*p.r y^2*p.r z^2*(j.P*c^2)=0:=by
  unfold c
  rw[mul_pow,<-pow_mul]
  exact(by convert NO.gaz (p:=p) y z using 1;ring)
 have d:=l3v _ _ _ _ _ _ _ _ _ p.gn k e
 rw[p.hBB _ m,p.hBB _ l]
 linear_combination (j.h z)^4*(j.h y)^4*d
lemma egT(z:K)(c:z∈S):
  f.a z*(f.H*f.b z)=p.xh z^2*(j.A*f.H*p.g):=by
 rw[j.ea _ c,p.br z c,xh]
 ring
end
section
lemma hBA{A B C D:K[X]}(b:(A*B).derivative=0)
  (a:A≠0)(e:A*C=B*D):A*C.derivative=B*D.derivative:=by
 apply mul_left_cancel₀ a
 have t:=congrArg derivative (show A^2*C=A*B*D by linear_combination A*e)
 rw[derivative_mul,RA,zero_mul,zero_add,derivative_mul (f:=A*B),
  b,zero_mul,zero_add] at t
 convert t using 1<;>ring
lemma l2L{z y:K}(g:z∈S)(e:y∈S)(m n:K[X])
  (c:m^2=(f.a z*(f.H*f.b z)).derivative)
  (d:n^2=(f.a y*(f.H*f.b y)).derivative):p.xh z*n=p.xh y*m:=by
 rw[p.egT _ g,derivative_mul,RA,zero_mul,zero_add] at c
 rw[p.egT _ e,derivative_mul,RA,zero_mul,zero_add] at d
 apply DF.eh8
 rw[mul_pow,mul_pow,c,d]
 ring
lemma l2K{z y:K}(a:p.d z y=0)(b:p.xh z≠0){m n:K[X]}
  (e:p.xh z*n=p.xh y*m):p.xh z*btJ n=p.xh y*btJ m:=by
 apply hBA a b
 linear_combination jF*e
lemma l2J{z y:K}(k:z∈S)(h:y∈S)
  (c:p.d z y=0)(l:p.xh z≠0){m n:K[X]}
  (e:p.xh z*n=p.xh y*m):
  p.xh z^3*jM (f.a y) (f.H*f.b y) n=p.xh y^3*jM (f.a z) (f.H*f.b z) m:=by
 apply hBA _ (pow_ne_zero _ l)
 ·rw[p.egT _ k,p.egT _ h]
  linear_combination (p.xh z)^2*(p.xh y)^2*(j.A*f.H*p.g)*jF*e
 ·rw[<-mul_pow,derivative_pow]
  unfold Iu.d at c
  rw[c,mul_zero]
end
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
lemma ftx(x:L₀){a:K[X]}(b:a≠0):
  0< ordK x a↔(a.map ι₀).eval x=0:=by
 unfold ordK
 rw[LD,Int.natCast_pos,rootMultiplicity_pos
  ((Polynomial.map_ne_zero_iff (ι₀).injective).mpr b)]
 rfl
lemma cxD(x:L₀)(a:K[X]):0<=ordK x a:=by
 unfold ordK
 rw[LD]
 positivity
lemma eB7{x:L₀}{a b:K[X]}(g:a≠0)(c:IsCoprime a b)(h:ordK x a≠0):
  ordK x b=0:=by
 have k:=(ftx x g).mp (lt_of_le_of_ne (cxD x a) (Ne.symm h))
 have d:(b.map ι₀).eval x≠0:=by
  intro m
  obtain⟨u,v,e⟩:=c
  have f:=congrArg (fun p:K[X]=>(p.map ι₀).eval x) e
  simp only[Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,k,m,
   mul_zero,add_zero,Polynomial.map_one,eval_one] at f
  exact zero_ne_one f
 have j:b≠0:=by intro l;rw[l,Polynomial.map_zero,eval_zero] at d;contradiction
 exact le_antisymm (not_lt.mp (mt (ftx x j).mp d)) (cxD x b)
lemma i9q{x:L₀}{k:oY}(h:ax8 D x k)
  (n:ordK x jF=0):k=.exterior:=by
 have a (i:I)(e:x=ι₀ (BinaryIRSProfile.domain i)):False:=by
  have m:0< ordK x jF:=by
   rw[ftx x b9B,e,eval_map,eval₂_at_apply,ujw,map_zero]
  omega
 cases h<;>first | rfl | exact False.elim (a _ (by assumption))
end
section
local notation "L₀" => AlgebraicClosure K
def bDd(f:ubr S q)(y:K):=discr (f.a y) (f.H*f.b y) (f.c y)
def cah(f:ubr S q)(y:K)(m:K[X]):=jM (f.a y) (f.H*f.b y) m
def blC(p:j.Iu)(z:K)(m:K[X]):=jF*j.A*p.g*f.H*p.xh z*m*bDd f z*btJ m*cah f z m
structure aW5 (z:K)(m:K[X]):Prop where
 good:p.Tt z
 m2:m^2=(f.a z*(f.H*f.b z)).derivative
 mn:m≠0
 dn:bDd f z≠0
 onz:btJ m≠0
 jnz:cah f z m≠0
variable {p}{z y:K}{m n:K[X]}
lemma hIQ{u v w:K[X]}{s:pX D}{d:f.abH}{R T:RatK}
  {A:CQ s u v R T}
  (b:NO.Equiv.aU0 d y s)(h:aeF A w):
  bDd f y=hM u v w^2:=by
 unfold bDd discr hM
 rw[b.a,b.b,b.c,<-h.p2,<-h.q2,<-h.r2,add_pow_char _ _ 2,mul_pow]
lemma bAO{u v w:K[X]}{s:pX D}{c:f.abH}{R T:RatK}
  {A:CQ s u v R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
  (b:NO.Equiv.aU0 c y s)(h:aeF A w)
  (data:A.OR B w)(g:p.Tt y):p.aW5 y v:=by
 obtain⟨hn,on,jn⟩:=dxH data h.qn
 refine⟨g,by rw[b.a,b.b,h.q2],h.qn,?_,on,?_⟩
 ·rw[hIQ b h]
  exact pow_ne_zero _ hn
 ·rw[cah,b.a,b.b]
  exact jn
lemma aW5.xhn(s:p.aW5 z m):p.xh z≠0:=
 mul_ne_zero (j.hn z s.good.mem) s.good.rn
lemma aW5.wn(s:p.aW5 z m):p.blC z m≠0:=
 mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero b9B j.an) p.gn) f.hn) s.xhn) s.mn) s.dn)
  s.onz) s.jnz
lemma aW5.cap(s:p.aW5 z m):(p.blC z m).natDegree<=40000000:=by
 have G:=f.ad z s.good.mem
 have J:=f.bd z s.good.mem
 have M:=f.cd z s.good.mem
 have N:=f.hd
 have y:=f.hu
 have u:=j.ad
 have x:=p.gd
 have l (a:K[X]):a.derivative.natDegree<=a.natDegree:=(natDegree_derivative_le _).trans (Nat.sub_le _ _)
 have B:m.natDegree<=3000000:=by
  have d:=congrArg natDegree s.m2
  rw[natDegree_pow] at d
  have e:=natDegree_derivative_le (f.a z*(f.H*f.b z))
  have v:=natDegree_mul_le (p:=f.a z) (q:=f.H*f.b z)
  have w:=natDegree_mul_le (p:=f.H) (q:=f.b z)
  omega
 have V:=p.xhd s.good
 have U:=UZ
 have h (a b:K[X]):(a*b).natDegree<=a.natDegree+b.natDegree:=natDegree_mul_le
 have W:=(l (jF*m)).trans (h jF m)
 have C:=h f.H (f.b z)
 have D:=h (f.a z) (f.H*f.b z)
 have i:=(l ((f.a z*(f.H*f.b z))*(jF*m))).trans
   ((h _ _).trans (Nat.add_le_add (h _ _) (h _ _)))
 have n:=(l (f.a z*f.c z)).trans (h _ _)
 have o:=(l (f.a z*(f.H*f.b z))).trans (h _ _)
 have r:=(l (f.H*f.b z*f.c z)).trans (h _ _)
 have t:(bDd f z).natDegree<=10000000:=by
  unfold bDd discr
  refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·rw[natDegree_pow];omega
  ·exact(h _ _).trans (by omega)
 unfold blC
 have k:=h jF j.A
 have O:=h (jF*j.A) p.g
 have P:=h (jF*j.A*p.g) f.H
 have Q:=h (jF*j.A*p.g*f.H) (p.xh z)
 have R:=h (jF*j.A*p.g*f.H*p.xh z) m
 have S:=h (jF*j.A*p.g*f.H*p.xh z*m) (bDd f z)
 have T:=h (jF*j.A*p.g*f.H*p.xh z*m*bDd f z) (btJ m)
 apply(h _ _).trans
 simp only[cah,btJ,jM] at *
 omega
end
section
local notation "L₀" => AlgebraicClosure K
variable {p}{z y:K}{m n:K[X]}
lemma aW5.fs3(s:p.aW5 z m)(t:p.aW5 y n)
  (l:p.d z y=0)(c:IsCoprime (p.r y) (p.blC z m))
  (α:L₀)(h:ordK α (p.r y)≠0):
  ordK α jF=0 /\
  ordK α (f.a y)=ordK α (j.h y) /\
  ordK α (f.H*f.b y)=ordK α (f.a y)+2*ordK α (p.r y) /\
  ordK α n=ordK α (f.a y)+ordK α (p.r y) /\
  ordK α (bDd f y)=4*ordK α (f.a y)+8*ordK α (p.r y) /\
  ordK α (cah f y n)=3*(ordK α (f.a y)+ordK α (p.r y)) /\
  ordK α (btJ n)=ordK α (f.a y)+ordK α (p.r y):=by
 have g {u:K[X]}(b:IsCoprime (p.r y) u):ordK α u=0:=eB7 t.good.rn b h
 unfold blC at c
 have R:=g c.of_mul_right_right
 have A:=c.of_mul_right_left
 have U:=g A.of_mul_right_right
 have B:=A.of_mul_right_left
 have O:=g B.of_mul_right_right
 have C:=B.of_mul_right_left
 have S:=g C.of_mul_right_right
 have D:=C.of_mul_right_left
 have q:=g D.of_mul_right_right
 have G:=D.of_mul_right_left
 have Q:=g G.of_mul_right_right
 have J:=G.of_mul_right_left
 have P:=g J.of_mul_right_right
 have M:=J.of_mul_right_left
 have N:=g M.of_mul_right_right
 have T:=g M.of_mul_right_left
 have a:ordK α (f.a y)=ordK α (j.h y):=by
  rw[j.ea _ t.good.mem,km α (j.hn _ t.good.mem) j.an,N,add_zero]
 have w:=p.l2L s.good.mem t.good.mem m n s.m2 t.m2
 have ea:ordK α (p.xh y)=ordK α (f.a y)+ordK α (p.r y):=by
  rw[xh,km α (j.hn _ t.good.mem) t.good.rn,a]
 refine⟨T,a,?_,?_,?_,?_,?_⟩
 ·rw[p.br _ t.good.mem,a,km α f.hn
    (mul_ne_zero (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn)),
    km α (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn),
    km α (j.hn _ t.good.mem) p.gn,kpw α t.good.rn,Q,P]
  norm_num
 ·have e:=congrArg (ordK α) w
  rw[km α s.xhn t.mn,km α t.xhn s.mn,q,ea,S,zero_add,add_zero] at e
  exact e
 ·have e:=congrArg (ordK α) (p.l3w z y s.good.mem t.good.mem)
  change ordK α (_*_*bDd f y)=ordK α (_*_*bDd f z) at e
  have k:=j.hn _ s.good.mem
  have o:=j.hn _ t.good.mem
  have v:=s.good.rn
  have x:=t.good.rn
  rw[km α (mul_ne_zero (pow_ne_zero _ k) (pow_ne_zero _ v)) t.dn,
    km α (mul_ne_zero (pow_ne_zero _ o) (pow_ne_zero _ x)) s.dn,
    km α (pow_ne_zero _ k) (pow_ne_zero _ v),
    km α (pow_ne_zero _ o) (pow_ne_zero _ x),
    kpw α k,kpw α o,kpw α v,kpw α x,O] at e
  rw[xh,km α k v] at q
  have:=cxD α (j.h z)
  have:=cxD α (p.r z)
  omega
 ·have e:=congrArg (ordK α) (p.l2J s.good.mem t.good.mem l s.xhn w)
  change ordK α (_*cah f y n)=ordK α (_*cah f z m) at e
  rw[km α (pow_ne_zero _ s.xhn) t.jnz,km α (pow_ne_zero _ t.xhn) s.jnz,
   kpw α s.xhn,kpw α t.xhn,q,ea,R] at e
  simpa using e
 ·have e:=congrArg (ordK α) (p.l2K l s.xhn w)
  rw[km α s.xhn t.onz,km α t.xhn s.onz,q,ea,U,zero_add,add_zero] at e
  exact e
end
section
local notation "L₀" => AlgebraicClosure K
open jZ
variable {p}{z y:K}{m n:K[X]}
lemma aW5.iKF{u v w:K[X]}{s:pX D}{k:f.abH}{R T:RatK}
  {A:CQ s u v R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
  (b:NO.Equiv.aU0 k y s)(h:aeF A w)
  (data:A.OR B w)(g:p.Tt y)
  (a:p.aW5 z m)(e:p.d z y=0)(c:IsCoprime (p.r y) (p.blC z m))
  {α:L₀}(d:ordK α (p.r y)≠0):
  ordK α (D.gj 2)=ordK α (j.h y)/\euT D u v w α (ordK α (p.r y)):=by
 obtain⟨nm,hl,b1,q1,d1,j1,o1⟩:=a.fs3 (bAO b h data g) e c α d
 rw[b.a] at hl q1 o1
 rw[b.a,b.b] at b1
 rw[cah,b.a,b.b] at j1
 rw[hIQ b h,kpw α (dxH data h.qn).1,b.a] at d1
 exact⟨hl,nm,b1,q1,by omega,j1,o1⟩
lemma aW5.mKt{u v w:K[X]}{s:pX D}{wR:f.abH}{R T:RatK}
  {A:CQ s u v R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
  (b:NO.Equiv.aU0 wR y s)(h:aeF A w)
  (data:A.OR B w)(g:p.Tt y)
  (a:p.aW5 z m)(q:p.d z y=0)(c:IsCoprime (p.r y) (p.blC z m))
  {T₀ U V:K[X]}(M:T₀≠0)(O:IsCoprime (p.r y) T₀)
  (H:j.h y=U*V)(P:IsCoprime (p.r y) V)(du:U∣p.r y^98000)
  (i:∀ (x:L₀)(m:ℤ)(n:oY),ax8 D x n ->
   aaH n (data.Em x m)->ordK x T₀≠0 ->
   ukf 0 (2*ordK x T₀) (ordK x T₀) n (data.Em x m)):
  um0 data (p.r y) (T₀^2*U) T₀:=by
 intro α k n o J
 change ukf (ordK α (p.r y)) (ordK α (T₀^2*U)) (ordK α T₀) _ _
 have N:U*V≠0:=H ▸ j.hn y g.mem
 have t:=left_ne_zero_of_mul N
 have vn:=right_ne_zero_of_mul N
 rw[km α (pow_ne_zero _ M) t,kpw α M]
 by_cases e:ordK α (p.r y)=0
 ·have F:ordK α U=0:=by
   obtain⟨l,hl⟩:=du
   have W:U*l≠0:=hl ▸ pow_ne_zero 98000 g.rn
   have S:=congrArg (ordK α) hl
   rw[kpw α g.rn,km α t (right_ne_zero_of_mul W),e,mul_zero] at S
   have:=cxD α U
   have:=cxD α l
   omega
  rw[e,F,add_zero]
  by_cases G:ordK α T₀=0
  ·rw[G]
   exact .inl ⟨rfl,mul_zero 2,rfl⟩
  exact i α k n o J G
 obtain⟨hl,loc⟩:=a.iKF b h data g q c e
 have x:=i9q o loc.nm
 subst n
 have raw:=loc.raw data h.qn J
 rw[H,km α t vn,eB7 g.rn P e,add_zero] at hl
 rw[eB7 g.rn O e,mul_zero,zero_add,<-hl]
 exact .inr (.inl ⟨rfl,rfl,raw⟩)
end
end Iu
end HE
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open ufC jZ BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open Hv
namespace u9d
lemma f1P(h:aeF A r)(data:A.OR B r)(ix j:ℕ)
  (t:(D.gj 2).natDegree+4*ix+j+5242874<=D.W_F)
  (u:(D.gj 1).natDegree+2*ix+j+2+5242874<=2097152+D.W_F):
  jO (PE p q r)+4*(ix:ℤ)+(j:ℤ)+5<=2*((D.W_F:ℤ)-5242874):=by
 have k:=inh _ b9B
 have g:=inh _ (dxH data h.qn).1
 have e:PE p q r=ji (hM p q r)/(ji jF)^2:=by
  simp only[PE,hM,map_add,map_pow,map_mul]
 rw[e,ufz g (pow_ne_zero _ k),El k,
  spatialDegree_algebraMap,spatialDegree_algebraMap,UZ]
 have f (a b c:K[X])(e:c^2=(a*b).derivative):
   2*c.natDegree<=a.natDegree+b.natDegree-1:=by
  have d:=natDegree_derivative_le (a*b)
  rw[<-e,natDegree_pow] at d
  exact d.trans (Nat.sub_le_sub_right natDegree_mul_le _)
 have l:=D.uh3 0
 change (D.gj 0).natDegree<=D.W_F+1-1048575 at l
 have n:=f _ _ _ h.p2
 have o:=f _ _ _ h.q2
 have s:=f _ _ _ h.r2
 have m:(hM p q r).natDegree<=max (2*p.natDegree) (q.natDegree+r.natDegree):=by
  refine(natDegree_add_le _ _).trans (max_le_max ?_ natDegree_mul_le)
  rw[natDegree_pow]
 push_cast
 omega
end u9d
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace HE
variable {f}(j:f.HE)
namespace Iu
variable {j}(p:j.Iu)
open ucl ucl.u9d
local notation "L₀" => AlgebraicClosure K
open jZ
variable {p}{z y:K}{m n:K[X]}
lemma ftY{s:pX D}(h:uqd s):
  ∃ (u v w:K[X])(R T:RatK)(A:CQ s u v R T)
   (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q),
   aeF A w /\
   1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ) /\
   1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ) /\
   ¬ujH D/\A.ag5 B=0/\
   Xu (pU A B w) ((sY.denominator (D.gj 2)).natDegree:ℚ) /\
   (aku (pU A B w) ((sY.denominator (D.gj 2)).natDegree:ℚ)/\(((aei (pU A B w) ((sY.denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B w) /\ ¬T60.uoJ A B w)\/T60.uoJ A B w)) /\Nonempty (A.OR B w):=by
 obtain⟨u,v,w,R,T,A,B,input,On,gate,short39,tight42,jR,zero,extra65,fit65⟩:=h
 exact⟨u,v,w,R,T,A,B,input,short39,tight42,jR,zero,extra65,fit65,
  A.u4y B input.p0 input.bn w input.p2 input.q2 input.r2
   input.Tn zero input.norm input.width⟩
lemma l2M{s:pX D}{c:f.abH}
  (b:NO.Equiv.aU0 c z s)(h:uqd s)(g:p.Tt z):
  ∃ m:K[X],p.aW5 z m/\p.blC z m≠0/\(p.blC z m).natDegree<=40000000:=by
 obtain⟨_,v,_,_,_,_,_,input,_,_,_,_,_,_,⟨data⟩⟩:=ftY h
 have a:=bAO b input data g
 exact⟨v,a,a.wn,a.cap⟩
lemma u7o{T₀:K[X]}(a:T₀^4∣D.gj 2):
  (denominator (D.gj 2)).natDegree+4*T₀.natDegree<=(D.gj 2).natDegree:=by
 have b:T₀^4∣(D.gj 2).derivative:=by
  obtain⟨q0,eq⟩:=a
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:DF.akY (D.gj 2)≠0:=by
  intro c
  have d:=erY (D.gj 2)
  rw[c] at d
  exact D.GV (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (cNZ a b) n
 have e:=DF.unP _ D.GV
 rw[natDegree_pow] at d
 omega
end Iu
end HE
end
end ubr
end
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open jZ
open Ew
open ubQ.ub2.ubr
noncomputable def uff (D:kA)(P Q T:K[X]):Finset I:=
 Finset.univ.filter fun i=>T.eval (BinaryIRSProfile.domain i)≠0 /\
  P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)
structure ugW (D:kA)(V:Finset K)(P S:K->K[X])(R T U:K[X])(ix Di:ℕ):Prop where
 rn:R≠0
 tn:T≠0
 un:U≠0
 ur:U∣R^98000
 rt:IsCoprime R T
 rc:IsCoprime R jF
 clear:∀ i:I,2<=D.k i->T.eval (BinaryIRSProfile.domain i)≠0
 res:R^20*U^9∣D.ResY
 base:∀y∈V,S y≠0/\(S y).natDegree=R.natDegree /\
  IsCoprime (S y) jF/\IsCoprime (S y) (D.gj 2)/\IsCoprime (S y) T/\IsCoprime (S y) R
 deg:∀y∈V,(P y).natDegree<=1048575+R.natDegree+T.natDegree+ix
 graph:∀y∈V,alz D (P y) (S y*T)=0/\acq D (P y) (S y*T)≠0 /\
  ∃M:K[X],acq D (P y) (S y*T)=R^4*U*M/\IsCoprime M R
 many:∀y∈V,1478981<=(uff D (P y) (S y*T) T).card+Di
 pair:∀y∈V,∀z∈V,y≠z->
  P y*S z+P z*S y≠0/\R∣P y*S z+P z*S y
noncomputable def uhK (D:kA)(ix:ℕ):=
 min ix (min (D.W_F-((D.gj 2).natDegree+4*ix+5242874))
  (2097152+D.W_F-((D.gj 1).natDegree+2*ix+2+5242874)))
structure nqR (D:kA)(db dt du ix Di:ℕ):Prop where
 size:db+dt+du+ix+Di<=5000
 ha:(D.gj 2).natDegree+4*ix+5242874<=D.W_F
 hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F
 ok:331056028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+13500000*(Ef.HV D:ℤ)+
  7000000*((Ef.HV D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(db:ℤ)+10000000000*(dt:ℤ)+8400000000*(ix:ℤ)+1100000000*((uhK D ix:ℤ)+(du:ℤ))+
  8100000000*(Di:ℤ)<=5050000000000
