import ProximityPrize.SubmissionBinaryLower.FlexFarCard60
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
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
include NL sd in
theorem finiteFarOne60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.excess60 (some x)+(if x∈remote60 D r T then (1:ℝ) else 0)≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   ((if t.tier.e=13 then 25 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=14 then (-15:ℝ) else 3)*ordK(x,T)-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q))+(ordK(x,m.q):ℝ)/3:=by
  have fee:=t.finiteShare60 NL sd m tp rn ur rt aux x hx
  simp only [if_pos he] at fee ⊢
  split
  case isFalse=>exact add_le_add fee (by positivity)
  case isTrue h=>
   obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
   have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
   rcases off with off|⟨j,rfl,kj⟩
   case inr=>
    have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
     change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
     rw[eval_map_apply] at tx
     exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
    have p:=t.finiteOne60 NL m tp rn aux _ hx 1 (.inr ⟨rfl,vx,he,div,j,rfl,kj,cl⟩)
    have ze:ordK(point j,r)=0:=rootMultiplicity_eq_zero rx
    have zt:ordK(point j,T)=0:=rootMultiplicity_eq_zero tx
    have zu:=clearAux64 ur rx
    simp only[ze,zt,zu,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
    linarith only[p,Nat.cast_nonneg (α:=ℝ) (ordK(point j,m.q))]
   have ux:(μ U).eval x≠0:=by
     intro u
     have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
     rw[map_pow,eval_pow] at k
     exact pow_ne_zero _ rx k
   by_cases p:(Push.chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
   ·have z:=t.farPoint60 NL he div x off tx vx p
    rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
    refine le_trans (b:=0) (by linarith only[z]) ?_
    rw[Nat.cast_zero,mul_zero,sub_zero]
    rw[he];unfold unit60 lowBase60;norm_num;split_ifs <;>positivity
   have cv:(C (X^1):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x):=by
    rw[pow_one]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) (not_not.mp p)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   have k:=m.finite t.ct tp aux x hx cv
   rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
   have q:(3:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3≤ordK(x,m.q))
   exact add_le_add fee (by linarith only[q])
include NL sd in
theorem finiteFar60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,t.excess60 (some x))+(remote60 D r T).card≤lowBase60 t.tier.e*D.n1+
   (if t.tier.e=13 then 25 else 55/2)*U.natDegree+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+unit60 t.tier.e*(C₁:ℝ)+(C₁:ℝ)/3 ∧
   earmark D T r U+C₁+
   (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.finiteFarOne60 NL sd he div ur rt m tp rn aux x (no x hx))
   rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.remoteSet60 r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
   have b:(∑x∈S₁,if x∈lowSet D then lowBase60 t.tier.e else 0)≤lowBase60 t.tier.e*D.n1:=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by unfold lowBase60;split<;>norm_num)
    have c:S₁.filter (fun x=>x∈lowSet D)⊆lowSet D:=fun _ h=>(Finset.mem_filter.mp h).2
    apply Nat.cast_le.mpr
    refine (Finset.card_le_card c).trans ?_
    unfold lowSet n1
    exact Finset.card_image_le
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Clip.ord_bound S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.mass60 sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.massT67 tp
   split_ifs at a ⊢<;>linarith only[a,b,bound U,tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
