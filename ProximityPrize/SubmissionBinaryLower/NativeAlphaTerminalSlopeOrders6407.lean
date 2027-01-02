import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 380000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private lemma nz(u:K[X])(h:u≠0):ji u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
lemma CQ.OR.cLB{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}{A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}{r:K[X]}
  (data:A.OR B r)(x:L):
  let H:=ext ((D.f1.map ji).eval (Ec s))
  let a:=ext (ji (D.gj 2))
  let M:=ext (ji jF)
  let z:=ord x (ext (ji (Kr (C A.eta) B.num B.den)))
  H≠0/\ord x H=ord x a+3*ord x M+z+
   4*(ord x (ext R)-ord x (ext (ji (A.tA B)))):=by
 have d (u:E)(hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have o:jF≠0:=fun z=>by
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega
 let b:=Kr (C A.eta) B.num B.den
 let a:=ext (ji (D.gj 2))
 let M:=ext (ji jF)
 let g:=ext (ji (C A.gamma))
 let c:=ext (ji b)
 let U:=ext data.direction
 have e:=d _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have f:=d _ (nz _ D.GV)
 have j:=d _ (nz _ o)
 have l:c≠0:=d _ (nz b (uic B.coprime).ne_zero)
 have k:=d _ data.direction_ne
 have v:=d _ (nz _ data.secondG_ne)
 have m:ext ((D.f1.map ji).eval (Ec s))=g^4*a*M^3*c*U^4:=by
  simpa only[b,c,a,M,g,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have h:=congrArg (ord x) m
 rw[sC x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 e) f) (pow_ne_zero 3 j)) l)
   (pow_ne_zero 4 k),sC x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 e) f) (pow_ne_zero 3 j)) l,
  sC x (mul_ne_zero (pow_ne_zero 4 e) f) (pow_ne_zero 3 j),
  sC x (pow_ne_zero 4 e) f,tI x e,tI x j,tI x k] at h
 have t:ord x g=0:=uiZ x _
 rw[t] at h
 simp only[Nat.cast_ofNat,mul_zero,zero_add] at h
 have n:=congrArg (ord x∘ext) data.R_eq
 simp only[Function.comp_apply,map_mul,sC x v k] at n
 refine⟨m.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 e) f)
  (pow_ne_zero 3 j)) l) (pow_ne_zero 4 k),?_⟩
 change ord x (ext ((D.f1.map ji).eval (Ec s)))=ord x a+3*ord x M+ord x c+
  4*(ord x (ext R)-ord x (ext (ji (A.tA B))))
 linarith only[h,n]
lemma mLu
  {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2](x:F)
  {a b c V H:FractionRing F[X]}(l:a≠0)(m:b≠0)(h:V≠0)(p:H≠0)
  (o:H=a*V^4+b*V^2+c)(d:ℤ)(f:c=0\/d<=ord x c):
  min d (min (ord x b+2*ord x V) (ord x H))<=ord x a+4*ord x V:=by
 have j:a*V^4≠0:=mul_ne_zero l (pow_ne_zero 4 h)
 have n:b*V^2≠0:=mul_ne_zero m (pow_ne_zero 2 h)
 have g:a*V^4=(b*V^2+H)+c:=by
  rw[o]
  linear_combination -((b*V^2)+c)*CharTwo.two_eq_zero (R:=FractionRing F[X])
 have k:min d (min (ord x (b*V^2)) (ord x H))<=ord x (a*V^4):=by
  by_cases z:b*V^2+H=0
  ·rw[g,z,zero_add] at j ⊢
   exact(min_le_left _ _).trans (f.resolve_left j)
  have first:=ulG x n p z
  have e:=uhn x (g ▸ j) (Or.inr first) f
  rw[<-g,min_comm] at e
  exact e
 simpa only[sC x l (pow_ne_zero 4 h),sC x m (pow_ne_zero 2 h),tI x h,
  Nat.cast_ofNat] using k
lemma mLp
  {F:Type*} [Field F](x:F){R T M:FractionRing F[X]}
  (g:R≠0)(d:T≠0)(f:M≠0)(k:ord x M=1)
  (n:ℤ)(a:n<=ord x (R^4+M*T^4)):
  n<=4*ord x R:=by
 have b:=tI x g (n:=4)
 have c:=sC x f (pow_ne_zero 4 d)
 rw[tI x d,k] at c
 have le:ord x (R^4)≠ord x (M*T^4):=by
  rw[b,c]
  push_cast
  omega
 rcases lt_or_gt_of_ne le with j|h
 ·have e:=(uiJ x (pow_ne_zero 4 g) (mul_ne_zero f (pow_ne_zero 4 d)) j).2
  rw[e,b] at a
  exact a
 ·have e:=(uiJ x (mul_ne_zero f (pow_ne_zero 4 d)) (pow_ne_zero 4 g) h).2
  rw[add_comm] at e
  rw[e] at a
  rw[b] at h
  exact a.trans h.le
