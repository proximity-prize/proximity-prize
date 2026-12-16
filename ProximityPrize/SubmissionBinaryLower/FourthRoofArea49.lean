import ProximityPrize.SubmissionBinaryLower.FourthRoofLift49
import ProximityPrize.SubmissionBinaryLower.FourthABHigh48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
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

open Family47.LinearJet.Pencil.Reduced.Roof47 B6407Prefix.Sphere47

private theorem area_num49 (W e L l R O G d P Q R0 A B C x y z C0 E:ℕ)
    (mm:5242874≤ W)
    (k:G+O+l=2097152)
    (a:A+4*e+5242874+L≤ W) (b:B+2*e+3145724+L≤ W) (c:C+1048574≤ W)
    (m0:x≤ W)
    (m1:y+2*(1048575+e)+A+4*(1048575+e)+1048575≤2*W+1)
    (m2:z+4*(1048575+e)+A+4*(1048575+e)+1048575+L≤2*W+1)
    (pb:P≤ max (A+x) (C+z))
    (qb:Q≤ max (A+y) (B+z))
    (rb:R0≤ max (B+x) (C+y))
    (h:d+2*G+4*O+C0+5*e+6*1048575≤2*W+1)
    (hr:R=0 ∨ 2*(d+2*G+4*O+C0)+2*R≤2*d+max (2*P) (Q+R0))
    (he:4*G+E≤2*A+2097152+max (B+2*R) (C+2*d)):
    E+2*C0+18*e+2*L+2097166≤7*(W-5242874)+8*l:=by
  have hp:A+P+8*e+L+10485750≤3*W+2:=by
    clear * - a c m0 m2 pb
    omega
  have hq:A+Q+10*e+L+12582900≤3*W+2:=by
    clear * - a b m1 m2 qb
    omega
  have hr0:A+R0+6*e+8388600≤3*W+2:=by
    clear * - a b c m0 m1 rb
    omega
  have hu:2*A+max (2*P) (Q+R0)+16*e+L+20971500≤6*W+4:=by
    clear * - hp hq hr0
    omega
  clear * - a b c h hr he k mm hu
  omega

private def flip49 (D:KerD45Data) (i j:Fin 3) := D.gj i*Mi D j+D.gj j*Mi D i
private theorem flipdeg49 (D:KerD45Data) (i j:Fin 3) :
    (flip49 D i j).natDegree≤ max ((D.gj i).natDegree+(Mi D j).natDegree)
      ((D.gj j).natDegree+(Mi D i).natDegree) :=
  (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)

private theorem flip_id49 (s:KerD45Syzygy D) (i j:Fin 3) (z:K[X])
    (h:z^2=(D.gj i*D.gj j).derivative) : z^2*s.R=delta s*flip49 D i j:=by
  have g : (D.gj i*s.R).derivative=delta s*Mi D i:=syzygy_derivative s i
  have t : (D.gj j*s.R).derivative=delta s*Mi D j:=syzygy_derivative s j
  rw [h,derivative_mul]
  rw [derivative_mul] at g t
  unfold flip49
  linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])

private theorem roof_det49 (f:Twin s) :
    s.R.natDegree=0 ∨ 2*((delta s).natDegree+2*(highPlaneSites s).card+4*(off s).card+f.C0.natDegree)+
      2*s.R.natDegree≤2*(delta s).natDegree+
        max (2*(flip49 D 2 0).natDegree) ((flip49 D 2 1).natDegree+(flip49 D 1 0).natDegree):=by
  by_cases z:s.R=0
  · exact .inl (by rw [z,natDegree_zero])
  right
  have id:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((flip49 D 2 0)^2+flip49 D 2 1*flip49 D 1 0):=by
    rw [add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
      show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
      show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
      flip_id49 s 2 0 _ f.p2,flip_id49 s 2 1 _ f.q2,flip_id49 s 1 0 _ f.r2]
    ring
  rw [f.ck] at id
  have m:=(congrArg natDegree id).le.trans
    ((natDegree_mul_le).trans (Nat.add_le_add (le_refl _)
      ((natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le))))
  have t:=mul_ne_zero (delta_nonzero s) (pow_ne_zero 2 (loc_nonzero (highPlaneSites s)))
  have o:=mul_ne_zero t (pow_ne_zero 4 (loc_nonzero (off s)))
  rw [natDegree_mul (pow_ne_zero _ (mul_ne_zero o f.cn)) (pow_ne_zero _ z),
    natDegree_pow,natDegree_mul o f.cn,natDegree_mul t (pow_ne_zero _ (loc_nonzero _)),
    natDegree_mul (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _))] at m
  simp only [natDegree_pow,loc_deg] at m
  exact m
theorem roof_sum49 (f:Twin s) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix) :
    (f.E.natDegree:ℤ)+2*f.C0.natDegree +18*ix+2*HeightSlack47 D ix ≤
      7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1) := by
  have n:f.p^2+f.q*f.r≠0:=by
    rw [f.ck]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (delta_nonzero s)
      (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn
  have h:=native_wronskian_sum_cap48 s H n f.p2 f.q2 f.r2
  rw [f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (delta_nonzero s)
    (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn,
    natDegree_mul (mul_ne_zero (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _)))
    (pow_ne_zero _ (loc_nonzero _)),natDegree_mul (delta_nonzero s)
    (pow_ne_zero _ (loc_nonzero _)),natDegree_pow,natDegree_pow,loc_deg,loc_deg] at h

  have ls:=loc_sum s
  rw [low_card] at ls
  let J := Ndom*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
  have dj : J.natDegree ≤ 2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
      ((D.gj 0).natDegree+2*(delta s).natDegree):= by
    refine natDegree_mul_le.trans ?_
    rw [locator_degree]
    apply Nat.add_le_add_left
    apply (natDegree_add_le _ _).trans
    apply max_le_max
    · exact natDegree_mul_le.trans (by rw [natDegree_pow])
    exact natDegree_mul_le.trans (by rw [natDegree_pow])
  have od := op_degree (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
  change (OpSite s f.κ).natDegree ≤ _ at od
  rw [f.oe,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) f.en,natDegree_pow,loc_deg] at od
  have wh:=D.hWF_lo
  have ha:=H.1
  have hb:=H.2.1
  let L:=HeightSlack47 D ix
  have ea:(D.gj 2).natDegree+4*ix+5242874+L≤ D.W_F:=by clear * - ha; unfold L HeightSlack47;omega
  have eb:(D.gj 1).natDegree+2*ix+3145724+L≤ D.W_F:=by clear * - hb; unfold L HeightSlack47;omega
  have ec:=(roofheight48 H 0).1
  have h0:=mf_cap48 D 0
  simp only [wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at ec wh h h0
  have v:=area_num49 D.W_F ix L (D.n0+D.n1) s.R.natDegree
    (off s).card (highPlaneSites s).card (delta s).natDegree
    (flip49 D 2 0).natDegree (flip49 D 2 1).natDegree (flip49 D 1 0).natDegree
    (D.gj 2).natDegree (D.gj 1).natDegree (D.gj 0).natDegree
    (Mi D 0).natDegree (Mi D 1).natDegree (Mi D 2).natDegree
    f.C0.natDegree f.E.natDegree
    (by clear * - wh; omega) (by clear * - ls; omega) ea eb (by clear * - ec; omega) h0 M.1 M.2
    (flipdeg49 D 2 0) (flipdeg49 D 2 1) (flipdeg49 D 1 0) (by clear * - h; omega) (roof_det49 f) (by clear * - od dj; omega)
  clear * - v
  unfold cost wY
  unfold L at v
  omega

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
