import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 380000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (u:K[X]) (h:u≠0):KT u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
theorem Ym.AFC.F9v {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:A.AFC B r) (x:L):
  let H:=ext ((D.f1.map KT).eval (iV s))
  let a:=ext (KT (D.gj 2))
  let M:=ext (KT LY)
  let z:=ord x (ext (KT (ACN (C A.eta) B.num B.den)))
  H≠0/\ord x H=ord x a+3*ord x M+z+
   4*(ord x (ext R)-ord x (ext (KT (A.WT B)))):=by
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have Mn:LY≠0:=fun z=>by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega
 let source:=ACN (C A.eta) B.num B.den
 let a:=ext (KT (D.gj 2))
 let M:=ext (KT LY)
 let g:=ext (KT (C A.gamma))
 let Ws:=ext (KT source)
 let U:=ext data.direction
 have gn:=en _ (nz _ (C_ne_zero.mpr A.AoP))
 have an:=en _ (nz _ D.ucc)
 have mn:=en _ (nz _ Mn)
 have sn:Ws≠0:=en _ (nz source (uic B.coprime).ne_zero)
 have un:=en _ data.BDp
 have rg:=en _ (nz _ data.Ba0)
 have eq:ext ((D.f1.map KT).eval (iV s))=g^4*a*M^3*Ws*U^4:=by
  simpa only [source,Ws,a,M,g,U,map_mul,map_pow] using congrArg ext data.GVP
 have h:=congrArg (ord x) eq
 rw[Tp x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) an) (pow_ne_zero 3 mn)) sn)
   (pow_ne_zero 4 un),Tp x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) an) (pow_ne_zero 3 mn)) sn,
  Tp x (mul_ne_zero (pow_ne_zero 4 gn) an) (pow_ne_zero 3 mn),
  Tp x (pow_ne_zero 4 gn) an,Vj x gn,Vj x mn,Vj x un] at h
 have g0:ord x g=0:=uiZ x _
 rw[g0] at h
 simp only[Nat.cast_ofNat,mul_zero,zero_add] at h
 have rh:=congrArg (ord x ∘ ext) data.EKO
 simp only[Function.comp_apply,map_mul,Tp x rg un] at rh
 refine ⟨eq.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) an)
  (pow_ne_zero 3 mn)) sn) (pow_ne_zero 4 un),?_⟩
 change ord x (ext ((D.f1.map KT).eval (iV s)))=ord x a+3*ord x M+ord x Ws+
  4*(ord x (ext R)-ord x (ext (KT (A.WT B))))
 linarith only[h,rh]
theorem S2S
  {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2] (x:F)
  {a b c V H:FractionRing F[X]} (an:a≠0) (bn:b≠0) (vn:V≠0) (hn:H≠0)
  (eq:H=a*V^4+b*V^2+c) (d:ℤ) (lower:c=0\/d<=ord x c):
  min d (min (ord x b+2*ord x V) (ord x H))<=ord x a+4*ord x V:=by
 have aN:a*V^4≠0:=mul_ne_zero an (pow_ne_zero 4 vn)
 have bN:b*V^2≠0:=mul_ne_zero bn (pow_ne_zero 2 vn)
 have rel:a*V^4=(b*V^2+H)+c:=by
  rw[eq]
  linear_combination -((b*V^2)+c)*CharTwo.two_eq_zero (R:=FractionRing F[X])
 have low:min d (min (ord x (b*V^2)) (ord x H))<=ord x (a*V^4):=by
  by_cases z:b*V^2+H=0
  .rw[rel,z,zero_add] at aN ⊢
   exact (min_le_left _ _).trans (lower.resolve_left aN)
  have first:=ulG x bN hn z
  have bound:=uhn x (rel ▸ aN) (Or.inr first) lower
  rw[<-rel,min_comm] at bound
  exact bound
 simpa only [Tp x an (pow_ne_zero 4 vn),Tp x bn (pow_ne_zero 2 vn),Vj x vn,
  Nat.cast_ofNat] using low
theorem S2P
  {F:Type*} [Field F] (x:F) {R T M:FractionRing F[X]}
  (Rn:R≠0) (Tn:T≠0) (Mn:M≠0) (me:ord x M=1)
  (n:ℤ) (lower:n<=ord x (R^4+M*T^4)):
  n<=4*ord x R:=by
 have lhs:=Vj x Rn (n:=4)
 have rhs:=Tp x Mn (pow_ne_zero 4 Tn)
 rw[Vj x Tn,me] at rhs
 have le:ord x (R^4)≠ord x (M*T^4):=by
  rw[lhs,rhs]
  push_cast
  omega
 rcases lt_or_gt_of_ne le with lo|hi
 .have e:=(uiJ x (pow_ne_zero 4 Rn) (mul_ne_zero Mn (pow_ne_zero 4 Tn)) lo).2
  rw[e,lhs] at lower
  exact lower
 .have e:=(uiJ x (mul_ne_zero Mn (pow_ne_zero 4 Tn)) (pow_ne_zero 4 Rn) hi).2
  rw[add_comm] at e
  rw[e] at lower
  rw[lhs] at hi
  exact lower.trans hi.le
