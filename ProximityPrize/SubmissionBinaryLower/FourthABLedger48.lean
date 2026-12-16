import ProximityPrize.SubmissionBinaryLower.FourthRoofArea49
import ProximityPrize.SubmissionBinaryLower.FourthABForce48
import ProximityPrize.SubmissionBinaryLower.FourthABRoof48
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
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s : KerD45Syzygy D} {t:K[X]}

open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
attribute [local irreducible] HeightSlack47

theorem weighted (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t)
    {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^84573)
    (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
    (d:r^12*U^3∣f.E*f.C0^2) :
    12*(r.natDegree:ℤ)+3*U.natDegree+16*t.natDegree+11*D.n3+
      max 0 (4*(Tloss47 D t:ℤ)-2*t.natDegree) ≤ (f.E.natDegree:ℤ)+2*f.C0.natDegree := by
  obtain ⟨h,ht,sz,vd⟩:=clear_move f fc tp
  have p:=clear_peak r cp
  have q:=clear_peak t (clear_high tp)
  have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
  have r1:IsCoprime (r^12*U^3) t:=rt.pow_left.mul_left
    (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
  have r2:IsCoprime (r^12*U^3) (t^16*h^3):=
    r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right
  have r3:IsCoprime (r^12*U^3*(t^16*h^3)) (loc (peaks D)) :=
    (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
      (q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left)
  have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (peaks_both f)
  have fee:=natDegree_le_of_dvd div (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 3 un)
  have b:=mul_ne_zero (pow_ne_zero 16 tp.tn) (pow_ne_zero 3 nn)
  rw [natDegree_mul (mul_ne_zero a b) (pow_ne_zero _ (loc_nonzero _)),natDegree_mul a b,
    natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
    natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
    natDegree_pow,natDegree_pow,natDegree_pow,loc_deg] at fee
  have pe:(peaks D).card = D.n3 := by unfold peaks n3; congr 1
  rw [pe] at fee
  omega

theorem limit (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t)
    {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^84573)
    (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
    (d:r^12*U^3∣f.E*f.C0^2) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix) :
    12*(r.natDegree:ℤ)+3*U.natDegree+16*t.natDegree+18*ix+2*HeightSlack47 D ix+11*D.n3+
      max 0 (4*(Tloss47 D t:ℤ)-2*t.natDegree) ≤ 7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1) := by
  have a:=weighted f fc tp rn un ur rt cp d
  have b:=roof_sum49 f H M
  omega

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
