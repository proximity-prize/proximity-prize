import ProximityPrize.SubmissionBinaryLower.ContactDegree65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
open Projective47
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
include NL sd in
theorem rebate60 (rt:IsCoprime r T) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (rx:(μ r).eval x=0):
  t.excess60 (some x)≤(if t.tier.e=13 then 25 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=14 then (-15:ℝ) else 3)*ordK(x,T)-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r):=by
  have off:=t.miss60 sd x rx
  have tx:token D (some x)=0:=by rw[token,off_marks D off]
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,off_marksLow D T off,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.shared60 n rfl t.tier.low t.tier.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:c≤ordK(x,U):=smallR aux x div (by rw[zapply];exact rx)
  let N:ℝ:=Fintype.card (↥t.labels)
  let a':=valueG W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=metric W₀ t.tier.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*ordK(x,r)+ordK(x,U)):=by
   simp only[a',t.value60 sd x rx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.labels):(ordK(x,r):ℝ)≤k i j:=by
   apply kernel60 t.P t.Q _ W₀ x _ sd.det
   intro l
   rw[capV,t.value60 sd x rx l]
   omega
  have ke:N*N*ordK(x,r)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  have tz:ordK(x,T)=0:=by
    apply rootMultiplicity_eq_zero
    intro tx
    have g:=IsCoprime.map rt μ
    obtain ⟨i,j,h⟩:=g
    have f:=congrArg (eval x) h
    simp only [eval_add,eval_mul,rx,mul_zero,zero_add,eval_one] at f
    rw [show (μ T).eval x=0 from tx, mul_zero] at f
    exact zero_ne_one f
  by_cases he:t.tier.e=14
  ·have tz':tord (μ T) (some x)=0:=tz
   obtain ⟨c',dv,rate⟩:=t.frame.pole65 n he (some x) (ordK(x,r)) (ordK(x,U))
    (by simpa only[tz',mul_zero,pow_zero,one_mul] using t.raw NL (some x)) p px
    (t.value60 sd x rx) ke
   have bound:=rate (smallR aux x dv (by rw[zapply];exact rx))
   unfold excess60
   simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[metric,px] at bound
   rw[tz,Nat.cast_zero,mul_zero,add_zero]
   simp [he] at bound ⊢
   exact bound
  simp only [if_neg he]
  have pay:=earn60 t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke fee
  have e:(if t.tier.e=13 then 1/2 else 31/2)*(c:ℝ)+19*tord (μ T) (some x)+
    (if t.tier.e=13 then 543/25 else 12)*ordK(x,U)-(if t.tier.e=13 then 4459/100 else 44)*ordK(x,r)≤
    (if t.tier.e=13 then 25 else 55/2)*(ordK(x,U):ℝ)+3*ordK(x,T)-(if t.tier.e=13 then 4459/100 else 40)*ordK(x,r):=by
   rw[show tord (μ T) (some x)=ordK(x,T) from rfl]
   have hc:(c:ℝ)≤ordK(x,U):=by exact_mod_cast ch
   have hu:0≤(ordK(x,U):ℝ):=Nat.cast_nonneg _
   have ht:0≤(ordK(x,T):ℝ):=Nat.cast_nonneg _
   rw[tz,Nat.cast_zero]
   split_ifs <;> linarith only[hc,hu,Nat.cast_nonneg (α:=ℝ) (ordK(x,r))]
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,metric,px] at pay
  exact pay.trans e
