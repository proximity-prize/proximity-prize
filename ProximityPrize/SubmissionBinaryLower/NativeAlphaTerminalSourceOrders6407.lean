import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSlopeOrders6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 500000
set_option maxRecDepth 4500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private lemma nz(x:K[X])(h:x≠0):ji x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
lemma CQ.OR.irH{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}{A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}{r:K[X]}
  (data:A.OR B r)(x:L):
  ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (A.arz B)):=by
 have e (u:E)(hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have b:=e _ B.next_ne
 have a:=e _ (nz _ data.a2g)
 have c:=e _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have h:=congrArg (ord x∘ext) (A.aIC B)
 have o:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (ji (A.ab7 B))):=by
  simpa only[Function.comp_apply,map_mul,map_pow,sC x b (pow_ne_zero 2 a),
   tI x a,Nat.cast_ofNat] using h
 unfold CQ.arz
 rw[map_mul,sC x c a,uiZ,zero_add]
 exact o
end
section
set_option maxHeartbeats 580000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
lemma CQ.OR.imP{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}{A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}{r:K[X]}
  (data:A.OR B r)(x:L):
  let M:=ord x (ext (ji jF))
  let g:=ord x (ext (ji (A.tA B)))
  let o:=ord x (ext (ji B.den))
  let t:=ord x (ext (ji (Kr (C A.eta) B.num B.den)))
  (g=0\/o=0)/\(0< o->t=0)/\(M=0->0< g->t=0):=by
 let a:=(A.tA B).map jK
 let b:=B.den.map jK
 let c:=(Kr (C A.eta) B.num B.den).map jK
 let γ:=(jK) A.gamma
 let M:=jF.map jK
 have H:a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr data.secondG_ne
 have N:b≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr B.abU
 have w:M≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr (fun z=>by
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega)
 have O:IsCoprime a b:=(A.u8l B).map (Polynomial.mapRingHom jK)
 have d (e:a.eval x=0):b.eval x≠0:=by
  intro P
  obtain⟨u,v,h⟩:=O
  have f:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,e,P,mul_zero,add_zero] at f
  exact zero_ne_one f
 have j:M.eval x*(b.eval x)^4=γ^4*c.eval x+(a.eval x)^4:=by
  have e:=congrArg (fun p:K[X]=>(p.map jK).eval x) B.amW
  simpa only[M,a,b,c,γ,CQ.tA,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
   eval_mul,eval_pow,eval_add,eval_C] using e
 dsimp only
 simp only[LD]
 change ((a.rootMultiplicity x:ℤ)=0\/(b.rootMultiplicity x:ℤ)=0) /\
  (0<(b.rootMultiplicity x:ℤ)->(c.rootMultiplicity x:ℤ)=0) /\
  ((M.rootMultiplicity x:ℤ)=0->0<(a.rootMultiplicity x:ℤ)->(c.rootMultiplicity x:ℤ)=0)
 have z (h:c.eval x≠0):(c.rootMultiplicity x:ℤ)=0:=by rw[rootMultiplicity_eq_zero h,Nat.cast_zero]
 constructor
 ·by_cases l:a.eval x=0
  ·right
   rw[rootMultiplicity_eq_zero (d l),Nat.cast_zero]
  ·left
   rw[rootMultiplicity_eq_zero l,Nat.cast_zero]
 constructor
 ·intro J
  have m:b.eval x=0:=(rootMultiplicity_pos N).mp (by exact_mod_cast J)
  apply z
  intro W
  rw[m,W,zero_pow (by decide:(4:ℕ)≠0),mul_zero,mul_zero,zero_add] at j
  exact d (by by_contra U;exact pow_ne_zero 4 U j.symm) m
 ·intro i S
  have k:M.eval x≠0:=by
   intro y
   have u:=(rootMultiplicity_pos w).mpr y
   omega
  have n:a.eval x=0:=(rootMultiplicity_pos H).mp (by exact_mod_cast S)
  apply z
  intro V
  rw[n,V,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at j
  exact mul_ne_zero k (pow_ne_zero 4 (d n)) j
