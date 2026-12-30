import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
end ProximityPrize.SubmissionBinaryLower.ube.MY
namespace ProximityPrize.SubmissionBinaryLower.ube
section
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open MY
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 210000
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
def uix (x:F) (a:E) (d:ℤ):Prop:=a≠0 ->d<=ord x a
namespace uix
variable {x:F} {a b v:FractionRing F[X]} {m n:ℤ}
theorem mk {d:ℤ} (h:a=0\/d<=ord x a):uix x a d:=
 fun hn=>h.resolve_left hn
theorem ws (h:uix x a m):a=0\/m<=ord x a:=or_iff_not_imp_left.mpr h
theorem AFa (x:F) (a:E):uix x a (ord x a):=fun _=>le_rfl
theorem we (h:uix x a m) (l:n<=m):uix x a n:=fun hn=>l.trans (h hn)
theorem mul (ha:uix x a m) (hb:uix x b n):uix x (a*b) (m+n):=by
 intro hn
 obtain ⟨an,bn⟩:=mul_ne_zero_iff.mp hn
 rw[Tp x an bn]
 exact add_le_add (ha an) (hb bn)
theorem add (ha:uix x a m) (hb:uix x b n):uix x (a+b) (min m n):=
 fun hn=>uhn x hn ha.ws hb.ws
theorem pow (h:uix x a m) (i:ℕ) (z:i≠0:=by decide):uix x (a^i) (i*m):=by
 intro hn
 have an:a≠0:=by intro az;rw[az,zero_pow z] at hn;exact hn rfl
 rw[Vj x an]
 exact mul_le_mul_of_nonneg_left (h an) (by positivity)
theorem root (h:uix x a m) (e:Ou a=b^2):uix x b (m/2):=
 mk (u85 x e _ h.ws)
theorem quotient (h:uix x a m) (bn:b≠0):uix x (a/b) (m-ord x b):=by
 intro hn
 have an:a≠0:=by intro z;rw[z,zero_div] at hn;exact hn rfl
 rw[AOi x an bn]
 have:=h an;omega
theorem Dmn (h:uix x (a^2*v) n) (ha:uix x a m)
  {r:ℤ} (d:0<=r) (pr:0<r ->v≠0/\ord x v= -r) (ar:n<=2*m):
  uix x a ((r+n+1)/2):=by
 intro an
 rcases eq_or_lt_of_le d with z|p
 .have:=ha an
  omega
 obtain ⟨vn,ov⟩:=pr p
 have e:=h (mul_ne_zero (pow_ne_zero _ an) vn)
 rw[Tp x (pow_ne_zero _ an) vn,Vj x an,ov] at e
 omega
end uix
end
section
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
section
structure Ete (x:F) (a b c p q r:E) (d B m:ℤ):Prop where
 p0:uix x p (max (2*d+d%2) ((m+3*d+d%2+max (d%2) B+1)/2))
 q0:3*d+d%2<=ord x q
 r0:uix x r (max (d+d%2) ((m+d+d%2+max (d%2) B+1)/2))
 p1:uix x p ((ord x a+max (d%2) B)/2)
 q1:m+5*d+2*(d%2)<=2*ord x q
 r1:uix x r ((ord x b+max (d%2) B)/2)
theorem PfB (x:F) {a b c p q r v m₂ m₁ CE5:E} (qn:q≠0)
  {d B m:ℤ} (dp:1<=d) (b0:0<=B) (b1:B<=1)
  (fa:4*d+d%2<=ord x a) (fb:2*d+d%2<=ord x b) (fc:uix x c (max (d%2) B))
  (f₂:uix x m₂ (3*d+d%2)) (f₁:uix x m₁ (d+d%2)) (BPi:uix x CE5 0)
  (m0:0<=m) (mv:0<m ->v≠0/\ord x v= -m)
  (pd:Ou (a*c)=p^2) (qd:Ou (a*b)=q^2)
  (rd:Ou (b*c)=r^2)
  (pv:p^2*v=a*CE5+c*m₂) (qv:q^2*v=a*m₁+b*m₂) (rv:r^2*v=b*CE5+c*m₁):
  Ete x a b c p q r d B m:=by
 have oa:=uix.AFa x a
 have ob:=uix.AFa x b
 have ap:=(oa.mul fc).root pd
 have aq:=((oa.mul ob).root qd) qn
 have ar:=(ob.mul fc).root rd
 have ha:=oa.we fa
 have hb:=ob.we fb
 have ep:uix x (p^2*v) (3*d+d%2+max (d%2) B):=by
  rw[pv]
  exact ((ha.mul BPi).add (fc.mul f₂)).we (by omega)
 have eq:uix x (q^2*v) (5*d+2*(d%2)):=by
  rw[qv]
  exact ((ha.mul f₁).add (hb.mul f₂)).we (by omega)
 have er:uix x (r^2*v) (d+d%2+max (d%2) B):=by
  rw[rv]
  exact ((hb.mul BPi).add (fc.mul f₁)).we (by omega)
 have a0:uix x p (2*d+d%2):=ap.we (by omega)
 have q0:3*d+d%2<=ord x q:=by omega
 have b2:uix x r (d+d%2):=ar.we (by omega)
 have cp:=ep.Dmn a0 m0 mv (by omega)
 have cq:=eq.Dmn ((uix.AFa x q).we q0) m0 mv (by omega) qn
 have cr:=er.Dmn b2 m0 mv (by omega)
 refine ⟨?_,q0,?_,ap,by omega,ar⟩
 .intro hn
  have:=cp hn
  exact max_le (a0 hn) (by omega)
 .intro hn
  have:=cr hn
  exact max_le (b2 hn) (by omega)
theorem Ete.det {x:F} {a b c p q r M k:E} {d B m:ℤ} (h:Ete x a b c p q r d B m)
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (eq:M^2*k=p^2+q*r) (b1:B<=1):
  4*d+2*(d%2)<=ord x k+2*ord x M/\m+3*d+d%2+B<=ord x k+2*ord x M/\
  min (ord x a-1+max (d%2) B) (ord x q+(ord x b+max (d%2) B)/2)<=ord x k+2*ord x M:=by
 have f (u:ℤ) (pc:p≠0 ->u<=2*ord x p) (rc:r≠0 ->u<=ord x q+ord x r):
   u<=ord x k+2*ord x M:=by
  have:=HCi x qn Mn kn eq u
   (or_iff_not_imp_left.mpr pc) (or_iff_not_imp_left.mpr rc)
  omega
 have q0:=h.q0
 have q1:=h.q1
 refine ⟨f _ ?_ ?_,f _ ?_ ?_,f _ ?_ ?_⟩
 .intro hn;have:=h.p0 hn;omega
 .intro hn;have:=h.r0 hn;omega
 .intro hn;have:=h.p0 hn;omega
 .intro hn;have:=h.r0 hn;omega
 .intro hn;have:=h.p1 hn;omega
 .intro hn;have:=h.r1 hn;omega
end
section
theorem Ete.shift {x:F} {a b c p q r M v U:E} {d B m:ℤ} (h:Ete x a b c p q r d B m)
  (Mn:M≠0) (Un:U≠0) (eq:U=(r+q*v^2)/M^2)
  (vo:uix x v (-m)):
  -ord x U<=max (-d-d%2) (2*m-ord x q)+2*ord x M:=by
 have z:=((h.r0.add ((uix.AFa x q).mul (vo.pow 2))).quotient (pow_ne_zero 2 Mn))
 rw[<-eq,Vj x Mn] at z
 have:=z Un
 omega
private theorem ICx (x:F) {a p q:E}
  (an:a≠0) (qn:q≠0) {v:ℤ}
  (pad:p=0\/v<=ord x p):
  ABB (a*p/q)=0\/(ord x a+v-ord x q)/2<=ord x (ABB (a*p/q)):=by
 apply Ms0
 by_cases pz:p=0
 .exact Or.inl (by rw[pz,mul_zero,zero_div])
 rw[AOi x (mul_ne_zero an pz) qn,Tp x an pz]
 exact Or.inr (by have h:=pad.resolve_left pz;omega)
private theorem ICv (x:F) (u:E) (h:ℤ)
  (reg:Ou u=0\/2*h<=ord x (Ou u)):
  ABB u=0\/h<=ord x (ABB u):=by
 by_cases z:ABB u=0
 .exact Or.inl z
 have dn:Ou u≠0:=pow_ne_zero _ z
 have e:=reg.resolve_left dn
 change 2*h<=ord x ((ABB u)^2) at e
 rw[Vj x z] at e
 change 2*h<=2*ord x (ABB u) at e
 exact Or.inr (by omega)
theorem Ete.middle {x:F} {a b c p q r g R M gamma P v:E} {d B m:ℤ}
  (h:Ete x a b c p q r d B m)
  (bn:b≠0) (qn:q≠0) (Mn:M≠0) (gn:g≠0) (γn:gamma≠0)
  (Rn:R≠0) (pn:P≠0) (γ0:ord x gamma=0)
  (bEq:ABB (b*v)=ABB (b*p/q)+gamma*M*R/g*P)
  (bD:uix x (Ou (b*v)) (d+d%2)):
  ord x g-ord x M-ord x R+min ((d+1)/2)
   ((ord x b+max (2*d) ((m+3*d+2*(d%2)+1)/2)-ord x q)/2)<=ord x P:=by
 let term:=gamma*M*R/g*P
 have termN:term≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
 have left:=ICv x (b*v) ((d+1)/2) (bD.we (by omega)).ws
 have right:=ICx x bn qn (h.p0.we
  (show max (2*d) ((m+3*d+2*(d%2)+1)/2)<=_ from by omega)).ws
 have sum:term=ABB (b*v)+ABB (b*p/q):=by
  have bb:ABB (b*v)=ABB (b*p/q)+term:=bEq
  rw[bb,add_comm (ABB (b*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:=uhn x (sum ▸ termN) left right
 rw[<-sum] at z
 unfold term at z
 rw[Tp x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
  AOi x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
  Tp x (mul_ne_zero γn Mn) Rn,Tp x γn Mn,γ0,zero_add] at z
 omega
end
section
theorem S1x (x:F) {a b c v M gamma ARw U H g R:E}
  (an:a≠0) (Mn:M≠0) (γn:gamma≠0) (γ0:ord x gamma=0) (yn:ARw≠0)
  (Un:U≠0) (gn:g≠0)
  (slope:H=gamma^4*a*M^3*ARw*U^4)
  (form:H=a*v^4+b*v^2+c) (re:R=g*U)
  {m k:ℤ} (vo:uix x v (-m)) (co:uix x c k):
  4*(ord x g-ord x R)<=ord x ARw+
   max (ord x a+3*ord x M-k)
    (max (4*m+3*ord x M) (2*m+ord x a+3*ord x M-ord x b)):=by
 have hn:H≠0:=slope.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un)
 have f:=(((uix.AFa x a).mul (vo.pow 4)).add
  ((uix.AFa x b).mul (vo.pow 2))).add co
 rw[<-form] at f
 have l:=f hn
 rw[slope,Tp x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an)
  (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un),
  Tp x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn,
  Tp x (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn),
  Tp x (pow_ne_zero 4 γn) an,Vj x γn,Vj x Mn,Vj x Un,γ0] at l
 rw[re,Tp x gn Un]
 omega
end
end
section
open Polynomial ubl ubY ucB ubQ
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
open ubQ.ub2 ubQ.ub2.Wz ucP
open udk
attribute [local irreducible] LY
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
section
structure uh7 (D:Mt) (t:K[X]):Prop where
 tn:t≠0
 Au5:t^3∣Mi D 2/\t∣Mi D 1/\∃A B:K[X],D.gj 2=t^4*A/\D.gj 1=t^2*B/\t∣t.derivative*A/\
  t∣t.derivative*B/\t∣t.derivative*D.gj 0
 clear:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0
namespace uh7
variable {t:K[X]} (f:uh7 D t)
theorem AcL {i:I} (hi:D.k i=1) {x:L} (xi:x=jK (BinaryIRSProfile.domain i))
  (d:0<ord x (ext (KT t))) (f:uh7 D t):
  uix x (ext (KT (D.gj 0))) 1:=by
 rw[xi,ucj,<-eq_rootMultiplicity_map (jK).injective] at d
 have tx:t.eval (BinaryIRSProfile.domain i)=0:=
  (rootMultiplicity_pos f.tn).mp (by omega)
 obtain ⟨_,_,a,b,ea,eb,_⟩:=f.Au5
 have h:=uqS (D:=D) i
 rw[hi,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at h
 have e:=(dvd_iff_isRoot.mp h)
 simp only[IsRoot,eval_add,eval_mul,eval_pow,tx,zero_pow (by decide:(4:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
 intro ne
 have nn:D.gj 0≠0:=by intro z;rw[z,map_zero,map_zero] at ne;exact ne rfl
 have one:=(rootMultiplicity_pos nn).mpr e
 rw[xi,ucj,<-eq_rootMultiplicity_map (jK).injective]
 omega
theorem Ori {x:L} {kind:ZR} (site:BYj D x kind)
  (d:0<ord x (ext (KT t))) (f:uh7 D t):
  kind.isNode=kind.lowAllowance/\kind.threeCredit=0/\
  ∃ B:ℤ,0<=B/\B<=kind.lowAllowance/\(kind=.one ->B=1)/\
   uix x (ext (KT (D.gj 0))) B:=by
 have nh (i:I) (xi:x=jK (BinaryIRSProfile.domain i)) (hk:2<=D.k i):False:=by
  rw[xi,ucj,<-eq_rootMultiplicity_map (jK).injective] at d
  exact f.clear i hk ((rootMultiplicity_pos f.tn).mp (by omega))
 have c0:uix x (ext (KT (D.gj 0))) 0:=
  fun _=>by rw[ucj];positivity
 cases site with
 | high i xi hi _=>exact (nh i xi hi.ge).elim
 | exception i xi ex=>exact (nh i xi ex.1.ge).elim
 | three i xi hi=>exact (nh i xi (by omega)).elim
 | one i xi hi=>exact ⟨rfl,rfl,1,by decide,by decide,fun _=>rfl,f.AcL hi xi d⟩
 | zero i xi hi=>exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
 | Apr h=>exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
end uh7
end
namespace uh7
section
theorem nz {u:K[X]} (pn:u≠0):KT u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr pn
theorem nzL {u:K[X]} (pn:u≠0):ext (KT u)≠0:=
 (_root_.map_ne_zero ext).mpr (nz pn)
theorem nL:ext (KT LY)≠0:=nzL (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem wrD (D:Mt) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative):
  Ou (ext (KT (D.gj i))*ext (KT (D.gj j)))=ext (KT z)^2:=by
 rw[<-map_mul,<-map_mul,uh8,ufU,
  <-e,map_pow,map_pow]
theorem wrV (s:Ra D) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative):
  ext (KT z)^2*ext (iV s)=
   ext (KT (D.gj i))*ext (KT (Mi D j))+
   ext (KT (D.gj j))*ext (KT (Mi D i)):=by
 have h:=congrArg ext (uy7 s i j)
 rw[<-e] at h
 simpa only [Mi,map_add,map_mul,map_pow] using h
noncomputable def EI7 (x:L) (v:EL):ℤ:=max 0 (-ord x v)
theorem Mo6 (x:L) (v:EL):uix x v (-EI7 x v):=by
 intro vn
 unfold EI7
 omega
theorem mp (x:L) (v:EL) (pos:0<EI7 x v):v≠0/\ord x v= -EI7 x v:=by
 unfold EI7 at pos ⊢
 refine ⟨?_,by omega⟩
 intro z
 rw[z,uli] at pos
 omega
theorem S8J {t:K[X]} (f:uh7 D t) (s:Ra D) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (B:ℤ)
  (dp:0<ord x (ext (KT t))) (b0:0<=B) (b1:B<=1)
  (fb:uix x (ext (KT (D.gj 0))) B):
  let d:=ord x (ext (KT t))
  4*d+d%2<=ord x (ext (KT (D.gj 2)))/\
  2*d+d%2<=ord x (ext (KT (D.gj 1)))/\
  uix x (ext (KT (D.gj 0))) (max (d%2) B)/\
  uix x (Ou (ext (KT (D.gj 1))*ext (iV s))) (d+d%2)/\
  Ete x (ext (KT (D.gj 2))) (ext (KT (D.gj 1))) (ext (KT (D.gj 0)))
   (ext (KT p)) (ext (KT q)) (ext (KT r)) d B (EI7 x (ext (iV s))):=by
 intro d
 obtain ⟨fa,fb',fc,fd,fe⟩:=O48 x f.tn D.ucc bn
  (Mrd D x 2) (Mrd D x 1) f.Au5
 have mul {u:K[X]} {n:ℤ} (h:u=0\/n<=ord x (ext (KT u))):uix x (ext (KT u)) n:=by
  intro hn
  exact h.resolve_left (by intro z;rw[z,map_zero,map_zero] at hn;exact hn rfl)
 have f0:uix x (ext (KT (D.gj 0))) (max (d%2) B):=fun hn=>max_le (mul fc hn) (fb hn)
 refine ⟨fa,fb',f0,?_,?_⟩
 .rw[<-map_mul,uh8,us8]
  exact mul fe
 .exact PfB x (nzL qn) dp b0 b1 fa fb' f0 (mul fd) (mul fe)
   (fun _=>by rw[ucj];positivity) (le_max_left _ _) (mp x _)
   (wrD D 2 0 p p2) (wrD D 2 1 q q2) (wrD D 1 0 r r2)
   (wrV s 2 0 p p2) (wrV s 2 1 q q2) (wrV s 1 0 r r2)
end
section
theorem X7 {t:K[X]} (f:uh7 D t) (data:A.AFC B r) (p0:s.P0≠0)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (m:ℤ) (kind:ZR)
  (site:BYj D x kind) (pr:AIk kind (data.pointNumbers x m)):
  ukf 0 (2*ord x (ext (KT t))) (ord x (ext (KT t))) kind (data.pointNumbers x m):=by
 let d:=ord x (ext (KT t))
 have dn:0<=d:=by unfold d;rw[ucj];positivity
 rcases eq_or_lt_of_le dn with dz|dp
 .unfold d at dz
  rw[<-dz]
  exact .inl ⟨rfl,mul_zero 2,rfl⟩
 obtain ⟨low,three,l,l0,li,one,cl⟩:=f.Ori site dp
 have l1:l<=1:=li.trans (by cases kind<;>decide)
 obtain ⟨aa,bb,cc,bd,h⟩:=f.S8J s bn qn p2 q2 r2 x l dp l0 l1 cl
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let c:=ext (KT (D.gj 0))
 let q₀:=ext (KT q)
 let p₀:=ext (KT p)
 let AE9:=ext (KT r)
 let v:=ext (iV s)
 let k:=ext (udG p q r)
 let M:=ext (KT LY)
 let γ:=ext (KT (C A.gamma))
 let ARw:=ext (KT (ACN (C A.eta) B.num B.den))
 let U:=ext data.direction
 let H:=ext ((D.f1.map KT).eval (iV s))
 let n:=data.pointNumbers x m
 have Mn:M≠0:=nL
 have qn':q₀≠0:=nzL qn
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr data.CHH
 have K5:M^2*k=p₀^2+q₀*AE9:=by
  unfold k udG
  rw[map_div₀,map_add,map_pow,map_mul,map_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero _ Mn)
 have me:ord x M=kind.lowAllowance:=site.site_values.1.trans low
 obtain ⟨k0,km,ka⟩:=h.det qn' Mn kn K5 l1
 have ke:ord x k=2*n.tE:=pr.det_eq
 have γn:γ≠0:=nzL (C_ne_zero.mpr A.AoP)
 have K4:ord x γ=0:=uiZ x _
 have un:U≠0:=(_root_.map_ne_zero ext).mpr data.BDp
 have gn:ext (KT (A.WT B))≠0:=nzL data.Ba0
 have yn:ARw≠0:=nzL (uic B.coprime).ne_zero
 have sl:H=γ^4*a*M^3*ARw*U^4:=by
  simpa only [H,γ,a,M,ARw,U,map_mul,map_pow] using congrArg ext data.GVP
 have form:H=a*v^4+b*v^2+c:=by
  unfold H
  rw[(unF s).1]
  simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  rfl
 have re:ext R=ext (KT (A.WT B))*U:=by simpa only [U,map_mul] using congrArg ext data.EKO
 have sp:=S1x x (nzL D.ucc) Mn γn K4 yn un gn sl form re (Mo6 x v) cc
 have sh:=(ukT s p0 q r q2 r2)
 have us:=h.shift Mn ((_root_.map_ne_zero ext).mpr sh) (by
  simp only[ud5,M,v,map_div₀,map_add,map_mul,map_pow]) (Mo6 x v)
 have pn:A.P≠0:=by
  intro z
  have eq:=A.B07 B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.Cpz)) eq.symm
 have gne:ext (KT A.G)≠0:=by
  have e:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
  intro z
  apply qn'
  unfold q₀
  rw[e,map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
 have bd':ABB (b*v)=ABB (b*p₀/q₀)+γ*M*ext R/ext (KT A.G)*ext A.P:=by
  have bo:=congrArg ext (A.shifted_odd_plane_equations qn 0).2.1
  rw[mul_div_assoc b p₀ q₀]
  simpa only [b,v,p₀,q₀,γ,M,map_add,map_zero,mul_zero,add_zero,map_mul,map_div₀,<-uts] using bo
 have md:=h.middle (nzL bn) qn' Mn gne γn ((_root_.map_ne_zero ext).mpr data.A3X)
  ((_root_.map_ne_zero ext).mpr pn) K4 bd' bd
 have br:n.middle+kind.lowAllowance=ord x b:=by
  change ord x b-ord x M+kind.lowAllowance=_
  rw[me,sub_add_cancel]
 have ad:ord x a=n.leading:=rfl
 have qd:ord x q₀=n.AI5:=rfl
 change 4*d+d%2<=ord x a at aa
 change 2*d+d%2<=ord x b at bb
 change 4*d+2*(d%2)<=ord x k+2*ord x M at k0
 change _<=ord x k+2*ord x M at km ka
 have pt:uuB d kind n l (EI7 x v):=by
  refine ⟨low,three,l0,li,one,dp,aa,?_,le_max_left _ _,h.q0,h.q1,?_,?_,?_,?_,?_,?_⟩
  .rw[br];exact bb
  .rw[ke,me] at k0;omega
  .rw[ke,me] at km;exact km
  .rw[ke,me] at ka;rw[br];exact ka
  .change 4*(n.Np-n.W4)<=n.RE+
    max (n.leading+3*ord x M-max (d%2) l) (max (4*EI7 x v+3*ord x M)
     (2*EI7 x v+n.leading+3*ord x M-ord x b)) at sp
   rw[me,<-br,show ∀z:ℤ,z+3*kind.lowAllowance-(n.middle+kind.lowAllowance)=
    z+2*kind.lowAllowance-n.middle from fun z=>by ring] at sp
   exact sp
  .rw[me] at us;exact us
  .rw[br]
   rw[me] at md;exact md
 exact .inr (.inr ⟨rfl,rfl,l,EI7 x v,pt⟩)
end
end uh7
end GlobalBridge
end
end
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitGroupOfFourthMoveGlobal47
section UnitGroupOfFourthCloseCost47
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
namespace u9d
section
theorem E1m:LY≠0:=by
 intro hn
 have v:=ucP.udu
 rw[hn,natDegree_zero] at v
 omega
theorem inh (p:K[X]) (h:p≠0):KT p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
noncomputable def Dn7 (q:K[X]):K[X]:=(LY*q).derivative
noncomputable def jM (a b q:K[X]):K[X]:=((a*b)*(LY*q)).derivative
noncomputable def hM (p q r:K[X]):K[X]:=p^2+q*r
theorem LIz (A:Ym s p q R T):
  KT (Dn7 q)=(KT A.G)^2*A.Q^2:=by
 have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 rw[Dn7,<-ufU,map_mul,h,
  show KT LY*(A.Ow.next*(KT A.G)^2)=
   (KT A.G)^2*(KT LY*A.Ow.next) by ring,
  ugO,uhJ,zero_mul,zero_add]
 rfl
theorem Lpi (A:Ym s p q R T):
  KT (jM (D.gj 2) (D.gj 1) q)=(KT LY*A.Ow.next*KT A.G)^2*A.P^2:=by
 have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 have ab:KT (D.gj 2*D.gj 1)=KT LY*udN D:=by
  unfold udN
  rw[mul_comm (KT LY),div_mul_cancel₀ _ (inh _ E1m)]
 have fac:udN D=A.Ow.next^2*KT A.Y:=A.Ow.factor
 rw[jM,<-ufU,map_mul,ab.trans (congrArg (KT LY*·) fac),(map_mul KT LY q).trans (congrArg (KT LY*·) h),
  show KT LY*(A.Ow.next^2*KT A.Y)*
   (KT LY*(A.Ow.next*(KT A.G)^2))=
   (KT LY*A.Ow.next*KT A.G)^2*(A.Ow.next*KT A.Y) by ring,
  ugO,uhJ,zero_mul,zero_add]
 rfl
theorem Hec (data:A.AFC B r):
  KT (hM p q r)=(KT LY)^2*A.AY2^2:=by
 have h:=data.det
 unfold udG at h
 rw[hM,map_add,map_mul,map_pow,(div_eq_iff (pow_ne_zero 2 (inh _ E1m))).mp h,mul_comm]
theorem Gne (A:Ym s p q R T) (qn:q≠0):KT A.G≠0:=by
 have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 intro z
 exact inh _ qn (by rw[h,z];ring)
theorem LuB (data:A.AFC B r):A.P≠0:=by
 intro z
 have eq:=A.B07 B
 rw[z] at eq
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.Cpz)) eq.symm
theorem MCW (data:A.AFC B r):A.Q≠0:=by
 have e:A.Q=B.next*(KT (A.WT B))^2:=B.tX
 rw[e]
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.Ba0))
theorem HSy (data:A.AFC B r) (qn:q≠0):
  hM p q r≠0/\Dn7 q≠0/\jM (D.gj 2) (D.gj 1) q≠0:=by
 refine ⟨?_,?_,?_⟩
 .intro hn
  have e:=Hec data
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (inh _ E1m)) (pow_ne_zero 2 data.C6Z) e.symm
 .intro hn
  have e:=LIz A
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (Gne A qn)) (pow_ne_zero 2 (MCW data)) e.symm
 .intro hn
  have e:=Lpi A
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2
   (mul_ne_zero (mul_ne_zero (inh _ E1m) A.Ow.next_ne) (Gne A qn)))
   (pow_ne_zero 2 (LuB data)) e.symm
end
section
noncomputable abbrev AAz (x:L) (p:K[X]):=ord x (ext (KT p))
noncomputable abbrev CE6 (x:L) (p:E):=ord x (ext p)
theorem lift {a:E} (an:a≠0):ext a≠0:=(_root_.map_ne_zero ext).mpr an
theorem om (x:L) {a b:E} (an:a≠0) (bn:b≠0):
  CE6 x (a*b)=CE6 x a+CE6 x b:=by
 unfold CE6
 rw[map_mul,Tp x (lift an) (lift bn)]
theorem opw (x:L) {a:E} (an:a≠0) (n:ℕ):
  CE6 x (a^n)=(n:ℤ)*CE6 x a:=by
 unfold CE6
 rw[map_pow,Vj x (lift an)]
theorem km (x:L) {a b:K[X]} (an:a≠0) (bn:b≠0):
  AAz x (a*b)=AAz x a+AAz x b:=by
 change CE6 x _=_
 rw[map_mul,om x (inh _ an) (inh _ bn)]
theorem kpw (x:L) {a:K[X]} (an:a≠0) (n:ℕ):
  AAz x (a^n)=(n:ℤ)*AAz x a:=by
 change CE6 x _=_
 rw[map_pow,opw x (inh _ an)]
structure Igi (D:Mt) (p q r:K[X]) (x:L) (d:ℤ):Prop where
 nm:AAz x LY=0
 b:AAz x (D.gj 1)=AAz x (D.gj 2)+2*d
 ql:AAz x q=AAz x (D.gj 2)+d
 hl:AAz x (hM p q r)=2*AAz x (D.gj 2)+4*d
 jl:AAz x (jM (D.gj 2) (D.gj 1) q)=3*(AAz x (D.gj 2)+d)
 wl:AAz x (Dn7 q)=AAz x (D.gj 2)+d
theorem Igi.raw (data:A.AFC B r) (qn:q≠0)
  {x:L} {d m:ℤ} (w:Igi D p q r x d)
  (pr:AIk .Apr (data.pointNumbers x m)):
  Dzi d .Apr (data.pointNumbers x m):=by
 obtain ⟨nm,b,ql,hl,jl,wl⟩:=w
 have mg:=Gne A qn
 have nx:=A.Ow.next_ne
 have mn:=inh _ E1m
 have cp:=LuB data
 have cq:=MCW data
 have nz:=inh _ data.Ba0
 have hn:=inh _ (HSy data qn).1
 have hD:CE6 x (udG p q r)=2*AAz x (D.gj 2)+4*d:=by
  have e:udG p q r*(KT LY)^2=KT (hM p q r):=by
   rw[data.det,Hec data,mul_comm]
  have hn':udG p q r≠0:=by
   rw[data.det]
   exact pow_ne_zero _ data.C6Z
  have ee:=congrArg (CE6 x) e
  rw[om x hn' (pow_ne_zero _ mn),opw x mn] at ee
  change CE6 x (KT LY)=_ at nm
  change CE6 x (KT (hM p q r))=_ at hl
  rw[hl,nm] at ee
  simpa using ee
 have e1:=congrArg (CE6 x) (Lpi A)
 rw[om x (pow_ne_zero _ (mul_ne_zero (mul_ne_zero mn nx) mg))
   (pow_ne_zero _ cp),opw x (mul_ne_zero (mul_ne_zero mn nx) mg),opw x cp,
  om x (mul_ne_zero mn nx) mg,om x mn nx] at e1
 have e2:=congrArg (CE6 x) (LIz A)
 rw[om x (pow_ne_zero _ mg) (pow_ne_zero _ cq),opw x mg,opw x cq] at e2
 have qq:A.Q=B.next*(KT (A.WT B))^2:=B.tX
 rw[qq,om x B.next_ne (pow_ne_zero _ nz),opw x nz] at e2
 have i1:=pr.A0I
 have i2:=pr.A1c
 have i3:=pr.Zd
 have i4:=pr.A7M
 have i5:=pr.tX
 change AAz x (D.gj 2)+(AAz x (D.gj 1)-AAz x LY)=2*CE6 x A.Ow.next+AAz x A.Y at i1
 change AAz x A.Y=0\/AAz x A.Y=1 at i2
 change CE6 x A.Ow.next=2*CE6 x B.next+_ at i3
 change AAz x q=CE6 x A.Ow.next+2*CE6 x (KT A.G) at i5
 change CE6 x (KT LY)=_ at nm
 change CE6 x (KT (jM (D.gj 2) (D.gj 1) q))=_ at jl
 change CE6 x (KT (Dn7 q))=_ at wl
 rw[nm,jl] at e1
 rw[wl] at e2
 have nh:AAz x LY=0:=nm
 rw[nh] at i1
 refine ⟨rfl,rfl,?_,hD,ql,?_,?_⟩
 .change AAz x (D.gj 1)-AAz x LY=_
  rw[nh,sub_zero];exact b
 .change 2*CE6 x A.P=AAz x (D.gj 2)+d
  omega
 .change CE6 x (KT (A.WT B))=0
  omega
end
end u9d
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 900000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace vP
variable {f} (j:f.vP)
namespace AAA
variable {j} (p:j.AAA)
open ucl ucl.u9d
section
theorem SQd (A G g U V P Q C D:K[X])
  (gn:g≠0) (gp:g*P=Q^2)
  (e:g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0):
  V^8*discr A (G*g*U^2) C=U^8*discr A (G*g*V^2) D:=by
 have pm:g*(A*G*P).derivative=P*(A*G*g).derivative:=by
  have d:=congrArg derivative gp
  rw[uc9,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have ec:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))=(A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have dc:=congrArg derivative ec
 rw[uc9,derivative_mul,uc9,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),ufG,
  zero_mul,zero_add,derivative_mul (f:=U^4),ufG,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),uc9,uc9,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
 have cd:=(mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
 have ed:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
   (G*g*U*V)^2*Q^2:=by
  rw[<-gp]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have dd:=congrArg derivative ed
 simp only[derivative_add,derivative_mul,uc9,ufG,
   zero_mul,mul_zero,zero_add,add_zero] at dd
 have dd':g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
   P^2*(A*G*g).derivative=0:=by
  simpa only [derivative_mul] using dd
 have ee:V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative:=by
  linear_combination cd-(U^4*(A*D).derivative+
   U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
 have norm (BSS X₂:K[X]):
   discr A (G*g*BSS^2) X₂=(A*X₂).derivative^2+
    BSS^4*(A*G*g).derivative*(G*g*X₂).derivative:=by
  unfold discr
  rw[show A*(G*g*BSS^2)=A*G*g*BSS^2 by ring,
    show G*g*BSS^2*X₂=G*g*X₂*BSS^2 by ring,
    derivative_mul (f:=A*G*g),uc9,mul_zero,add_zero,
    derivative_mul (f:=G*g*X₂),uc9,mul_zero,add_zero]
  ring
 rw[norm,norm]
 have e2:=congrArg (fun t:K[X]=>t^2) ee
 change (_:K[X])^2=(_+_)^2 at e2
 rw[add_pow_char _ _ 2] at e2
 have p2:=congrArg (fun t:K[X]=>t^2) pm
 change (_:K[X])^2=_^2 at p2
 apply mul_left_cancel₀ (pow_ne_zero 2 gn)
 linear_combination g^2*e2+U^4*V^4*p2+U^4*V^4*(A*G*g).derivative*dd' -
  (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])
theorem Mrn (z:K) (hz:z∈S):
  discr (f.a z) (f.H*f.b z) (f.c z)=
   (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z):=by
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec _ hz]
  have rule (h u v:K[X]):(h*u*(h*v)).derivative=h^2*(u*v).derivative:=by
   rw[show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
    uc9,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[rule,rule,rule]
  ring
theorem SQe (z y:K) (hz:z∈S) (hy:y∈S):
  (j.h z)^4*(p.r z)^8*discr (f.a y) (f.H*f.b y) (f.c y)=
   (j.h y)^4*(p.r y)^8*discr (f.a z) (f.H*f.b z) (f.c z):=by
 let c:=x q y+x q z
 have gp:p.g*(j.P*c^2)=(p.L*c)^2:=by rw[<-mul_assoc,p.lp,mul_pow]
 have e:p.g^2*p.r z^4*j.Pz y+p.g^2*p.r y^4*j.Pz z+j.A*(j.P*c^2)^2+
   f.H*p.g^2*p.r y^2*p.r z^2*(j.P*c^2)=0:=by
  unfold c
  rw[mul_pow,<-pow_mul]
  exact (by convert Reduced.LXv (p:=p) y z using 1;ring)
 have f0:=SQd _ _ _ _ _ _ _ _ _ p.gn gp e
 rw[p.Mrn _ hz,p.Mrn _ hy]
 linear_combination (j.h z)^4*(j.h y)^4*f0
theorem ICj (z:K) (hz:z∈S):
  f.a z*(f.H*f.b z)=p.xh z^2*(j.A*f.H*p.g):=by
 rw[j.ea _ hz,p.br z hz,xh]
 ring
end
section
theorem Mrm {A B C D:K[X]} (f0:(A*B).derivative=0)
  (an:A≠0) (e:A*C=B*D):A*C.derivative=B*D.derivative:=by
 apply mul_left_cancel₀ an
 have t:=congrArg derivative (show A^2*C=A*B*D by linear_combination A*e)
 rw[derivative_mul,uc9,zero_mul,zero_add,derivative_mul (f:=A*B),
  f0,zero_mul,zero_add] at t
 convert t using 1<;>ring
theorem SP1 {z y:K} (hz:z∈S) (hy:y∈S) (m n:K[X])
  (m2:m^2=(f.a z*(f.H*f.b z)).derivative)
  (n2:n^2=(f.a y*(f.H*f.b y)).derivative):p.xh z*n=p.xh y*m:=by
 rw[p.ICj _ hz,derivative_mul,uc9,zero_mul,zero_add] at m2
 rw[p.ICj _ hy,derivative_mul,uc9,zero_mul,zero_add] at n2
 apply Yx.ID0
 rw[mul_pow,mul_pow,m2,n2]
 ring
theorem SP0 {z y:K} (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
  (e:p.xh z*n=p.xh y*m):p.xh z*Dn7 n=p.xh y*Dn7 m:=by
 apply Mrm flat zn
 linear_combination LY*e
theorem SPz {z y:K} (hz:z∈S) (hy:y∈S)
  (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
  (e:p.xh z*n=p.xh y*m):
  p.xh z^3*jM (f.a y) (f.H*f.b y) n=p.xh y^3*jM (f.a z) (f.H*f.b z) m:=by
 apply Mrm _ (pow_ne_zero _ zn)
 .rw[p.ICj _ hz,p.ICj _ hy]
  linear_combination (p.xh z)^2*(p.xh y)^2*(j.A*f.H*p.g)*LY*e
 .rw[<-mul_pow,derivative_pow]
  unfold AAA.d at flat
  rw[flat,mul_zero]
end
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem JpD (x:L₀) {a:K[X]} (an:a≠0):
  0<AAz x a↔(a.map ι₀).eval x=0:=by
 unfold AAz
 rw[ucj,Int.natCast_pos,rootMultiplicity_pos
  ((Polynomial.map_ne_zero_iff (ι₀).injective).mpr an)]
 rfl
theorem FpA (x:L₀) (a:K[X]):0<=AAz x a:=by
 unfold AAz
 rw[ucj]
 positivity
theorem Il8 {x:L₀} {a b:K[X]} (an:a≠0) (c:IsCoprime a b) (h:AAz x a≠0):
  AAz x b=0:=by
 have ha:=(JpD x an).mp (lt_of_le_of_ne (FpA x a) (Ne.symm h))
 have hb:(b.map ι₀).eval x≠0:=by
  intro hz
  obtain ⟨u,v,e⟩:=c
  have hh:=congrArg (fun p:K[X]=>(p.map ι₀).eval x) e
  simp only[Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ha,hz,
   mul_zero,add_zero,Polynomial.map_one,eval_one] at hh
  exact zero_ne_one hh
 have bn:b≠0:=by intro he;rw[he,Polynomial.map_zero,eval_zero] at hb;contradiction
 exact le_antisymm (not_lt.mp (mt (JpD x bn).mp hb)) (FpA x b)
theorem O14 {x:L₀} {k:ZR} (h:BYj D x k)
  (n:AAz x LY=0):k=.Apr:=by
 have no (i:I) (e:x=ι₀ (BinaryIRSProfile.domain i)):False:=by
  have m:0<AAz x LY:=by
   rw[JpD x E1m,e,eval_map,eval₂_at_apply,ujw,map_zero]
  omega
 cases h<;>first | rfl | exact False.elim (no _ (by assumption))
end
section
local notation "L₀" => AlgebraicClosure K
def D6y (f:Wz S q) (y:K):=discr (f.a y) (f.H*f.b y) (f.c y)
def E2B (f:Wz S q) (y:K) (m:K[X]):=jM (f.a y) (f.H*f.b y) m
def DUb (p:j.AAA) (z:K) (m:K[X]):=LY*j.A*p.g*f.H*p.xh z*m*D6y f z*Dn7 m*E2B f z m
structure Ccr (z:K) (m:K[X]):Prop where
 good:p.AJK z
 m2:m^2=(f.a z*(f.H*f.b z)).derivative
 mn:m≠0
 dn:D6y f z≠0
 onz:Dn7 m≠0
 jnz:E2B f z m≠0
variable {p} {z y:K} {m n:K[X]}
theorem Mw3 {u v w:K[X]} {s:Ra D} {wR:f.ARE} {R T:RatK}
  {A:Ym s u v R T}
  (b:Reduced.Equiv.CW8 wR y s) (h:AaX A w):
  D6y f y=hM u v w ^2:=by
 unfold D6y discr hM
 rw[b.a,b.b,b.c,<-h.p2,<-h.q2,<-h.r2,add_pow_char _ _ 2,mul_pow]
theorem D17 {u v w:K[X]} {s:Ra D} {wR:f.ARE} {R T:RatK}
  {A:Ym s u v R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
  (b:Reduced.Equiv.CW8 wR y s) (h:AaX A w)
  (data:A.AFC B w) (g:p.AJK y):p.Ccr y v:=by
 obtain ⟨hn,on,jn⟩:=HSy data h.qn
 refine ⟨g,by rw[b.a,b.b,h.q2],h.qn,?_,on,?_⟩
 .rw[Mw3 b h]
  exact pow_ne_zero _ hn
 .rw[E2B,b.a,b.b]
  exact jn
theorem Ccr.xhn (s:p.Ccr z m):p.xh z≠0:=
 mul_ne_zero (j.hn z s.good.mem) s.good.rn
theorem Ccr.wn (s:p.Ccr z m):p.DUb z m≠0:=
 mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero E1m j.an) p.gn) f.hn) s.xhn) s.mn) s.dn)
  s.onz) s.jnz
theorem Ccr.Kw (s:p.Ccr z m):(p.DUb z m).natDegree<=40000000:=by
 have ha:=f.ad z s.good.mem
 have hb:=f.bd z s.good.mem
 have hc:=f.cd z s.good.mem
 have hh:=f.hd
 have dh:=f.hu
 have da:=j.ad
 have dg:=p.gd
 have dn47 (a:K[X]):a.derivative.natDegree<=a.natDegree:=(natDegree_derivative_le _).trans (Nat.sub_le _ _)
 have dm:m.natDegree<=3000000:=by
  have d:=congrArg natDegree s.m2
  rw[natDegree_pow] at d
  have e:=natDegree_derivative_le (f.a z*(f.H*f.b z))
  have v:=natDegree_mul_le (p:=f.a z) (q:=f.H*f.b z)
  have w:=natDegree_mul_le (p:=f.H) (q:=f.b z)
  omega
 have s1:=p.xhd s.good
 have nd:=udu
 have mm (a b:K[X]):(a*b).natDegree<=a.natDegree+b.natDegree:=natDegree_mul_le
 have s2:=(dn47 (LY*m)).trans (mm LY m)
 have f1:=mm f.H (f.b z)
 have f2:=mm (f.a z) (f.H*f.b z)
 have s3:=(dn47 ((f.a z*(f.H*f.b z))*(LY*m))).trans
   ((mm _ _).trans (Nat.add_le_add (mm _ _) (mm _ _)))
 have d1:=(dn47 (f.a z*f.c z)).trans (mm _ _)
 have d2:=(dn47 (f.a z*(f.H*f.b z))).trans (mm _ _)
 have d3:=(dn47 (f.H*f.b z*f.c z)).trans (mm _ _)
 have d4:(D6y f z).natDegree<=10000000:=by
  unfold D6y discr
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  .rw[natDegree_pow];omega
  .exact (mm _ _).trans (by omega)
 unfold DUb
 have k:=mm LY j.A
 have k1:=mm (LY*j.A) p.g
 have k2:=mm (LY*j.A*p.g) f.H
 have k3:=mm (LY*j.A*p.g*f.H) (p.xh z)
 have k4:=mm (LY*j.A*p.g*f.H*p.xh z) m
 have k5:=mm (LY*j.A*p.g*f.H*p.xh z*m) (D6y f z)
 have k6:=mm (LY*j.A*p.g*f.H*p.xh z*m*D6y f z) (Dn7 m)
 apply (mm _ _).trans
 simp only[E2B,Dn7,jM] at*
 omega
end
section
local notation "L₀" => AlgebraicClosure K
variable {p} {z y:K} {m n:K[X]}
theorem Ccr.Joh (s:p.Ccr z m) (t:p.Ccr y n)
  (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.DUb z m))
  (α:L₀) (h:AAz α (p.r y)≠0):
  AAz α LY=0/\
  AAz α (f.a y)=AAz α (j.h y)/\
  AAz α (f.H*f.b y)=AAz α (f.a y)+2*AAz α (p.r y)/\
  AAz α n=AAz α (f.a y)+AAz α (p.r y)/\
  AAz α (D6y f y)=4*AAz α (f.a y)+8*AAz α (p.r y)/\
  AAz α (E2B f y n)=3*(AAz α (f.a y)+AAz α (p.r y))/\
  AAz α (Dn7 n)=AAz α (f.a y)+AAz α (p.r y):=by
 have WU {u:K[X]} (b:IsCoprime (p.r y) u):AAz α u=0:=Il8 t.good.rn b h
 unfold DUb at c
 have cj:=WU c.of_mul_right_right
 have c1:=c.of_mul_right_left
 have co:=WU c1.of_mul_right_right
 have c2:=c1.of_mul_right_left
 have cd:=WU c2.of_mul_right_right
 have c3:=c2.of_mul_right_left
 have cm:=WU c3.of_mul_right_right
 have c4:=c3.of_mul_right_left
 have cx:=WU c4.of_mul_right_right
 have c5:=c4.of_mul_right_left
 have ch:=WU c5.of_mul_right_right
 have c6:=c5.of_mul_right_left
 have cg:=WU c6.of_mul_right_right
 have c7:=c6.of_mul_right_left
 have ca:=WU c7.of_mul_right_right
 have cn:=WU c7.of_mul_right_left
 have a:AAz α (f.a y)=AAz α (j.h y):=by
  rw[j.ea _ t.good.mem,km α (j.hn _ t.good.mem) j.an,ca,add_zero]
 have eq:=p.SP1 s.good.mem t.good.mem m n s.m2 t.m2
 have ea:AAz α (p.xh y)=AAz α (f.a y)+AAz α (p.r y):=by
  rw[xh,km α (j.hn _ t.good.mem) t.good.rn,a]
 refine ⟨cn,a,?_,?_,?_,?_,?_⟩
 .rw[p.br _ t.good.mem,a,km α f.hn
    (mul_ne_zero (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn)),
    km α (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn),
    km α (j.hn _ t.good.mem) p.gn,kpw α t.good.rn,ch,cg]
  norm_num
 .have e:=congrArg (AAz α) eq
  rw[km α s.xhn t.mn,km α t.xhn s.mn,cx,ea,cm,zero_add,add_zero] at e
  exact e
 .have e:=congrArg (AAz α) (p.SQe z y s.good.mem t.good.mem)
  change AAz α (_*_*D6y f y)=AAz α (_*_*D6y f z) at e
  have K2:=j.hn _ s.good.mem
  have K3:=j.hn _ t.good.mem
  have zr:=s.good.rn
  have yr:=t.good.rn
  rw[km α (mul_ne_zero (pow_ne_zero _ K2) (pow_ne_zero _ zr)) t.dn,
    km α (mul_ne_zero (pow_ne_zero _ K3) (pow_ne_zero _ yr)) s.dn,
    km α (pow_ne_zero _ K2) (pow_ne_zero _ zr),
    km α (pow_ne_zero _ K3) (pow_ne_zero _ yr),
    kpw α K2,kpw α K3,kpw α zr,kpw α yr,cd] at e
  rw[xh,km α K2 zr] at cx
  have:=FpA α (j.h z)
  have:=FpA α (p.r z)
  omega
 .have e:=congrArg (AAz α) (p.SPz s.good.mem t.good.mem flat s.xhn eq)
  change AAz α (_*E2B f y n)=AAz α (_*E2B f z m) at e
  rw[km α (pow_ne_zero _ s.xhn) t.jnz,km α (pow_ne_zero _ t.xhn) s.jnz,
   kpw α s.xhn,kpw α t.xhn,cx,ea,cj] at e
  simpa using e
 .have e:=congrArg (AAz α) (p.SP0 flat s.xhn eq)
  rw[km α s.xhn t.onz,km α t.xhn s.onz,cx,ea,co,zero_add,add_zero] at e
  exact e
end
section
local notation "L₀" => AlgebraicClosure K
open ube
variable {p} {z y:K} {m n:K[X]}
theorem Ccr.atMotion {u v w:K[X]} {s:Ra D} {wR:f.ARE} {R T:RatK}
  {A:Ym s u v R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
  (b:Reduced.Equiv.CW8 wR y s) (h:AaX A w)
  (data:A.AFC B w) (g:p.AJK y)
  (a:p.Ccr z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.DUb z m))
  {α:L₀} (d:AAz α (p.r y)≠0):
  AAz α (D.gj 2)=AAz α (j.h y)/\Igi D u v w α (AAz α (p.r y)):=by
 obtain ⟨nm,hl,b1,q1,d1,j1,o1⟩:=a.Joh (D17 b h data g) flat c α d
 rw[b.a] at hl q1 o1
 rw[b.a,b.b] at b1
 rw[E2B,b.a,b.b] at j1
 rw[Mw3 b h,kpw α (HSy data h.qn).1,b.a] at d1
 exact ⟨hl,nm,b1,q1,by omega,j1,o1⟩
theorem Ccr.uDhF {u v w:K[X]} {s:Ra D} {wR:f.ARE} {R T:RatK}
  {A:Ym s u v R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
  (b:Reduced.Equiv.CW8 wR y s) (h:AaX A w)
  (data:A.AFC B w) (g:p.AJK y)
  (a:p.Ccr z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.DUb z m))
  {tP U V:K[X]} (tn:tP≠0) (cp:IsCoprime (p.r y) tP)
  (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^98000)
  (tp:∀ (x:L₀) (m:ℤ) (kind:ZR),BYj D x kind ->
   AIk kind (data.pointNumbers x m) ->AAz x tP≠0 ->
   ukf 0 (2*AAz x tP) (AAz x tP) kind (data.pointNumbers x m)):
  um0 data (p.r y) (tP^2*U) tP:=by
 intro α k kind site pr
 change ukf (AAz α (p.r y)) (AAz α (tP^2*U)) (AAz α tP) _ _
 have un:U*V≠0:=hu ▸ j.hn y g.mem
 have uu:=left_ne_zero_of_mul un
 have vn:=right_ne_zero_of_mul un
 rw[km α (pow_ne_zero _ tn) uu,kpw α tn]
 by_cases e:AAz α (p.r y)=0
 .have u0:AAz α U=0:=by
   obtain ⟨l,hl⟩:=du
   have nv:U*l≠0:=hl ▸ pow_ne_zero 98000 g.rn
   have ee:=congrArg (AAz α) hl
   rw[kpw α g.rn,km α uu (right_ne_zero_of_mul nv),e,mul_zero] at ee
   have:=FpA α U
   have:=FpA α l
   omega
  rw[e,u0,add_zero]
  by_cases et:AAz α tP=0
  .rw[et]
   exact .inl ⟨rfl,mul_zero 2,rfl⟩
  exact tp α k kind site pr et
 obtain ⟨hl,loc⟩:=a.atMotion b h data g flat c e
 have x:=O14 site loc.nm
 subst kind
 have raw:=loc.raw data h.qn pr
 rw[hu,km α uu vn,Il8 g.rn cv e,add_zero] at hl
 rw[Il8 g.rn cp e,mul_zero,zero_add,<-hl]
 exact .inr (.inl ⟨rfl,rfl,raw⟩)
end
end AAA
end vP
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
open ucP
namespace u9d
theorem LRY (h:AaX A r) (data:A.AFC B r) (ix sl:ℕ)
  (ha:(D.gj 2).natDegree+4*ix+sl+5242874<=D.Mg)
  (hb:(D.gj 1).natDegree+2*ix+sl+2+5242874<=2097152+D.Mg):
  Mb (udG p q r)+4*(ix:ℤ)+(sl:ℤ)+5<=2*((D.Mg:ℤ)-5242874):=by
 have en:=inh _ E1m
 have Edt:=inh _ (HSy data h.qn).1
 have e:udG p q r=KT (hM p q r)/(KT LY)^2:=by
  simp only[udG,hM,map_add,map_pow,map_mul]
 rw[e,ufz Edt (pow_ne_zero _ en),udA en,
  AAJ,AAJ,udu]
 have deg (a b c:K[X]) (e:c^2=(a*b).derivative):
   2*c.natDegree<=a.natDegree+b.natDegree-1:=by
  have d:=natDegree_derivative_le (a*b)
  rw[<-e,natDegree_pow] at d
  exact d.trans (Nat.sub_le_sub_right natDegree_mul_le _)
 have hc:=D.uh3 0
 change (D.gj 0).natDegree<=D.Mg+1-1048575 at hc
 have dp:=deg _ _ _ h.p2
 have dq:=deg _ _ _ h.q2
 have dr:=deg _ _ _ h.r2
 have bh:(hM p q r).natDegree<=max (2*p.natDegree) (q.natDegree+r.natDegree):=by
  refine (natDegree_add_le _ _).trans (max_le_max ?_ natDegree_mul_le)
  rw[natDegree_pow]
 push_cast
 omega
end u9d
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
section
set_option maxHeartbeats 900000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace vP
variable {f} (j:f.vP)
namespace AAA
variable {j} (p:j.AAA)
open ucl ucl.u9d
local notation "L₀" => AlgebraicClosure K
open ube
variable {p} {z y:K} {m n:K[X]}
theorem JpY {s:Ra D} (h:uqd s):
  ∃ (u v w:K[X]) (R T:RatK) (A:Ym s u v R T)
   (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q),
   AaX A w/\
   1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ)/\
   1000*((D.Mg:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ)/\
   ¬ujH D/\A.Akq B=0/\
   AMn (SV A B w) ((uby.Px (D.gj 2)).natDegree:ℚ)/\
   (Ayu (SV A B w) ((uby.Px (D.gj 2)).natDegree:ℚ)/\ (((AZj (SV A B w) ((uby.Px (D.gj 2)).natDegree:ℚ) \/T60.u9Z A B w)/\ ¬T60.uoJ A B w) \/T60.uoJ A B w))/\Nonempty (A.AFC B w):=by
 obtain ⟨u,v,w,R,T,A,B,input,On,gate,Ac6,Rl,KG,zero,AIb,fit65⟩:=h
 exact ⟨u,v,w,R,T,A,B,input,Ac6,Rl,KG,zero,AIb,fit65,
  A.u4y B input.p0 input.bn w input.p2 input.q2 input.r2
   input.Tn zero input.norm input.width⟩
theorem SP2 {s:Ra D} {wR:f.ARE}
  (b:Reduced.Equiv.CW8 wR z s) (h:uqd s) (g:p.AJK z):
  ∃ m:K[X],p.Ccr z m/\p.DUb z m≠0/\(p.DUb z m).natDegree<=40000000:=by
 obtain ⟨_,v,_,_,_,_,_,input,_,_,_,_,_,_,⟨data⟩⟩:=JpY h
 have a:=D17 b input data g
 exact ⟨v,a,a.wn,a.Kw⟩
theorem u7o {tP:K[X]} (f0:tP^4∣D.gj 2):
  (Px (D.gj 2)).natDegree+4*tP.natDegree<=(D.gj 2).natDegree:=by
 have f1:tP^4∣(D.gj 2).derivative:=by
  obtain ⟨q0,eq⟩:=f0
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:Yx.A2k (D.gj 2)≠0:=by
  intro ht
  have d:=IeJ (D.gj 2)
  rw[ht] at d
  exact D.ucc (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (G1t f0 f1) n
 have e:=Yx.unP _ D.ucc
 rw[natDegree_pow] at d
 omega
end AAA
end vP
end
end Wz
end
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ube
open ucD
open ubQ.ub2.Wz
noncomputable def uff (D:Mt) (P Q T:K[X]):Finset I:=
 Finset.univ.filter fun i=>T.eval (BinaryIRSProfile.domain i)≠0/\
  P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)
structure ugW (D:Mt) (V:Finset K) (P S:K->K[X]) (R T U:K[X]) (ix XC:ℕ):Prop where
 rn:R≠0
 tn:T≠0
 un:U≠0
 ur:U∣R^98000
 rt:IsCoprime R T
 rc:IsCoprime R LY
 clear:∀ i:I,2<=D.k i->T.eval (BinaryIRSProfile.domain i)≠0
 res:R^20*U^9∣D.APd
 base:∀y∈V,S y≠0/\(S y).natDegree=R.natDegree/\
  IsCoprime (S y) LY/\IsCoprime (S y) (D.gj 2)/\IsCoprime (S y) T/\IsCoprime (S y) R
 deg:∀y∈V,(P y).natDegree<=1048575+R.natDegree+T.natDegree+ix
 graph:∀y∈V,AV2 D (P y) (S y*T)=0/\ATn D (P y) (S y*T)≠0/\
  ∃M:K[X],ATn D (P y) (S y*T)=R^4*U*M/\IsCoprime M R
 many:∀y∈V,1479061<=(uff D (P y) (S y*T) T).card+XC
 pair:∀y∈V,∀z∈V,y≠z->
  P y*S z+P z*S y≠0/\R∣P y*S z+P z*S y
noncomputable def uhK (D:Mt) (ix:ℕ):=
 min ix (min (D.Mg-((D.gj 2).natDegree+4*ix+5242874))
  (2097152+D.Mg-((D.gj 1).natDegree+2*ix+2+5242874)))
structure TFe (D:Mt) (db dt du ix XC:ℕ):Prop where
 size:db+dt+du+ix+XC<=5000
 ha:(D.gj 2).natDegree+4*ix+5242874<=D.Mg
 hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.Mg
 ok:330408028000000-1100000000*((D.Mg:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+13500000*(ucu.sK D:ℤ)+
  7000000*((ucu.sK D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(db:ℤ)+10000000000*(dt:ℤ)+8400000000*(ix:ℤ)+1100000000*((uhK D ix:ℤ)+(du:ℤ))+
  8100000000*(XC:ℤ)<=5050000000000
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthCloseCost47
