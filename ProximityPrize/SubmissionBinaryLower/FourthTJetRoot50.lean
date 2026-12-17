import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 1200
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)

open Projective47
local notation "L₀" => AlgebraicClosure K

theorem primitive50 (ct:ChartNative47 D) (E:K[X])
    (div:∀B:K[X],E∣liftC D B 1):IsUnit E:=by
  apply isCoprime_zero_right.mp
  apply (zcop _ _).mpr
  intro ξ
  left
  intro ex
  have vanish (B:K[X]):zmap ξ (D.f0.eval B+B.derivative*D.f1.eval B)=0:=by
    obtain ⟨W,h⟩:=div B
    rw [cOne] at h
    rw [h,map_mul,ex,zero_mul]
  have van (B:K[X]):=vanish B
  simp only [map_add,map_mul,←eval_map_apply] at van
  have fz:D.f0.map (zmap ξ)=0:=by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (algebraMap K L₀).injective
    · intro a
      have c:=van (C a)
      rw [derivative_C,map_zero,zero_mul,add_zero] at c
      rwa [show zmap ξ (C a)=algebraMap K L₀ a by simp [zapply]] at c
    · exact lt_of_le_of_lt (natDegree_map_le.trans D.f0_natDegree_le)
        (by rw [BF64.card_ext3];decide)
  apply (nat_prim ct ξ).resolve_left (not_not.mpr fz)
  let f:K→ L₀:=fun a=> zmap ξ X+algebraMap K L₀ a
  have inj:Function.Injective f:=fun a b e=>(algebraMap K L₀).injective (add_left_cancel e)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
  · intro a
    have c:=van (X+C a)
    rw [derivative_add,derivative_X,derivative_C,add_zero,map_one,fz,eval_zero,
      one_mul,zero_add,map_add,show zmap ξ (C a)=algebraMap K L₀ a by simp [zapply]] at c
    exact c
  · exact lt_of_le_of_lt (natDegree_map_le.trans D.f1_natDegree_eq.le)
      (by rw [BF64.card_ext3];decide)

theorem u_dvd50 (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
    {y:K} (a:u.Admit B g y) {U V:K[X]} (hu:j.h u.z=U*V) (ur:U∣p.r u.z^93248):
    U∣p.r u.z:=by
  obtain ⟨c,E,R,cn,hU,hR,cp⟩:=reduce47 U (p.r u.z) (.inr u.hz.rn)
  have pr:IsCoprime U (p.xh y*p.r y^4*v.t^6):=
    ((a.rx.mul_right a.sr.symm.pow_right).mul_right ch.rt.pow_right).pow_left.of_isCoprime_of_dvd_left ur
  have im:IsUnit E:=by
    apply primitive50 (x.chart u.z u.hz.mem)
    intro P
    rw [←x.cform p u.z u.hz.mem]
    have eq:=u.pull y a.mem P 1
    rw [show p.xh u.z=j.h u.z*p.r u.z from rfl] at eq
    have div (h r l m t A W:K[X]) (hn:h≠0) (hh:h=U*V)
        (e:h^2*A=h*r*l*m^4*t^6*W):U∣l*m^4*t^6*(r*W):=by
      have e1:h*A=l*m^4*t^6*(r*W):=by
        apply mul_left_cancel₀ hn
        linear_combination e
      rw [←e1,hh];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have d:U∣p.r u.z*p.con w u.z P 1:=pr.dvd_of_dvd_mul_left
      (div _ _ _ _ _ _ _ (j.hn u.z u.hz.mem) hu eq)
    rw [hU,hR,mul_assoc] at d
    exact cp.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left cn).mp d)
  rw [hU,hR]
  exact mul_dvd_mul_left _ im.dvd

end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
