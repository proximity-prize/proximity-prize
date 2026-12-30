import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSlopeOrders6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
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
private theorem nz (x:K[X]) (h:x≠0):KT x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
theorem Ym.AFC.cross_order {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:A.AFC B r) (x:L):
  ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (A.BGx B)):=by
 have e (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have fn:=e _ B.next_ne
 have wn:=e _ (nz _ data.Cpz)
 have gn:=e _ (nz _ (C_ne_zero.mpr A.AoP))
 have h:=congrArg (ord x ∘ ext) (A.B07 B)
 have o:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (KT (A.AFX B))):=by
  simpa only [Function.comp_apply,map_mul,map_pow,Tp x fn (pow_ne_zero 2 wn),
   Vj x wn,Nat.cast_ofNat] using h
 unfold Ym.BGx
 rw[map_mul,Tp x gn wn,uiZ,zero_add]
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
theorem Ym.AFC.source_orders {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:A.AFC B r) (x:L):
  let M:=ord x (ext (KT LY))
  let g:=ord x (ext (KT (A.WT B)))
  let zd:=ord x (ext (KT B.den))
  let zz:=ord x (ext (KT (ACN (C A.eta) B.num B.den)))
  (g=0\/zd=0)/\(0<zd->zz=0)/\(M=0->0<g->zz=0):=by
 let a:=(A.WT B).map jK
 let b:=B.den.map jK
 let source:=(ACN (C A.eta) B.num B.den).map jK
 let γ:=(jK) A.gamma
 let M:=LY.map jK
 have an:a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr data.Ba0
 have bn:b≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr B.ASI
 have Mn:M≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr (fun z=>by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 have cp:IsCoprime a b:=(A.u8l B).map (Polynomial.mapRingHom jK)
 have no_common (e:a.eval x=0):b.eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp
  have KG:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,e,en,mul_zero,add_zero] at KG
  exact zero_ne_one KG
 have eq:M.eval x*(b.eval x)^4=γ^4*source.eval x+(a.eval x)^4:=by
  have e:=congrArg (fun p:K[X]=>(p.map jK).eval x) B.A1h
  simpa only [M,a,b,source,γ,Ym.WT,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
   eval_mul,eval_pow,eval_add,eval_C] using e
 dsimp only
 simp only[ucj]
 change ((a.rootMultiplicity x:ℤ)=0\/(b.rootMultiplicity x:ℤ)=0)/\
  (0<(b.rootMultiplicity x:ℤ)->(source.rootMultiplicity x:ℤ)=0)/\
  ((M.rootMultiplicity x:ℤ)=0->0<(a.rootMultiplicity x:ℤ)->(source.rootMultiplicity x:ℤ)=0)
 have z (h:source.eval x≠0):(source.rootMultiplicity x:ℤ)=0:=by rw[rootMultiplicity_eq_zero h,Nat.cast_zero]
 constructor
 .by_cases ar:a.eval x=0
  .right
   rw[rootMultiplicity_eq_zero (no_common ar),Nat.cast_zero]
  .left
   rw[rootMultiplicity_eq_zero ar,Nat.cast_zero]
 constructor
 .intro b0
  have br:b.eval x=0:=(rootMultiplicity_pos bn).mp (by exact_mod_cast b0)
  apply z
  intro sr
  rw[br,sr,zero_pow (by decide:(4:ℕ)≠0),mul_zero,mul_zero,zero_add] at eq
  exact no_common (by by_contra nx;exact pow_ne_zero 4 nx eq.symm) br
 .intro me g0
  have me':M.eval x≠0:=by
   intro Mr
   have u:=(rootMultiplicity_pos Mn).mpr Mr
   omega
  have ge:a.eval x=0:=(rootMultiplicity_pos an).mp (by exact_mod_cast g0)
  apply z
  intro se
  rw[ge,se,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at eq
  exact mul_ne_zero me' (pow_ne_zero 4 (no_common ge)) eq
