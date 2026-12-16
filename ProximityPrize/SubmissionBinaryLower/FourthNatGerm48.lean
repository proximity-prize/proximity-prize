import ProximityPrize.SubmissionBinaryLower.FourthNatShape48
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
namespace Charges
variable {t:K[X]} (c:Charges D t)
include c
theorem germ (W:K[X]) : t^2∣D.f1.eval W-D.gj 0 := by
  rw [h0,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_C,add_sub_cancel_right]
  exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow t (show 2≤4 by decide)).trans c.a) _)
    (dvd_mul_of_dvd_left c.b _)

theorem gd (W:K[X]): t^2∣(D.f1.eval W).derivative-(D.gj 0).derivative:=by
  rw [←derivative_sub]
  exact derivative_flat_dvd _ _ 1 (c.germ W)

theorem fg (W:K[X]) : t∣D.f0.eval W-(Mi D 0+(D.gj 0).derivative*W) := by
  rw [Projective47.f0]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  rw [show ∀a b c d e f:K[X],a+b+c+d+e+f-(a+d)=b+c+e+f by intros;ring]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left c.m1 _)
    (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:3≠0)).trans c.m2) _))
    (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:2≠0)).trans c.bd) _))
    (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:4≠0)).trans c.ad) _)

theorem simple_cop {R:K[X]} (rt:R∣t) (rc:R∣D.gj 0) :
    IsCoprime R (D.gj 0).derivative := by
  rw [zcop]
  intro x
  by_cases h:zmap x R=0
  · exact Or.inr (c.simple x (van_dvd h rt) (van_dvd h rc))
  · exact Or.inl h

theorem simple_h {R:K[X]} (rt:R∣t) (rc:R∣D.gj 0) (W:K[X]) :
    IsCoprime R (D.f1.eval W).derivative:= by
  rw [zcop]
  intro x
  by_cases h:zmap x R=0
  · right
    have e:=van_dvd h (rt.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.gd W)))
    rw [map_sub] at e
    rw [sub_eq_zero.mp e]
    exact c.simple x (van_dvd h rt) (van_dvd h rc)
  · exact Or.inl h
end Charges
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
