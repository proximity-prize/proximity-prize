import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section

theorem LinearJet.Pencil.site_dvd {D:KerD45Data} (_s:KerD45Syzygy D) (A:Finset I)
    (sub:A⊆nativeHighSites D):loc A∣loc (nativeHighSites D):=by
  rw [←pow_one (loc A)]
  apply loc_dvd_pow
  intro i hi
  rw [pow_one]
  exact loc_factor i _ (sub hi)

namespace LinearJet.Pencil.Reduced.Equiv
open Twin
variable (u:v.Equiv w)
variable {U V:K[X]}

theorem op_reverse48 {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ):
    (delta σ*p.r y*v.t)^4*ph σ₀ =
      (p.r u.z*v.t*delta σ₀)^4*(j.h u.z*p.form y σ.R (delta σ)):=by
  have pm:=u.move_ph a hy b
  rw [form_ph p (u.good y hy).mem b] at pm
  rw [form_ph p u.hz.mem a]
  apply mul_left_cancel₀ (j.hn y (u.good y hy).mem)
  linear_combination -(j.h u.z)*pm

theorem op_special48 {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ)
    (d:Twin σ₀) (h:f.H=loc (nativeHighSites D₀))
    (cop:IsCoprime (p.r u.z) (delta σ*p.r y*v.t))
    (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000):
    p.r u.z^12*U^3∣d.E*d.C0^2:=by
  let κ:=d.κ
  have mh:=d.mh
  have e:=congrArg (fun Q:K[X]=>op (D₀.gj 2) κ (Ndom*Q)) (u.op_reverse48 a hy b)
  rw [mul_left_comm Ndom,mul_left_comm Ndom ((p.r u.z*v.t*delta σ₀)^4),
    op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
    op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),ph_op σ₀ _ mh] at e
  have ea:D₀.gj 2=V*j.A*U:=by rw [←a.a,j.ea _ u.hz.mem,hu];ring
  let J:=Ndom*(V*p.form y σ.R (delta σ))
  have p0:op (D₀.gj 2) κ (Ndom*(j.h u.z*p.form y σ.R (delta σ)))=
      U^3*op (V*j.A) κ J:=by
    rw [ea,hu,show Ndom*(U*V*p.form y σ.R (delta σ))=U*J by unfold J;ring,
      Span47.Square.op_scale47]
  rw [p0] at e
  have c:IsCoprime U (delta σ*p.r y*v.t):=cop.pow_left.of_isCoprime_of_dvd_left ur

  have div:p.r u.z^4*U^3*(delta σ₀)^2∣OpSite σ₀ κ*(delta σ*p.r y*v.t)^4:=by
    refine ⟨v.t^4*op (V*j.A) κ J,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 (delta_nonzero σ₀))
    linear_combination e
  have rd:p.r u.z^8∣(delta σ₀*loc (highPlaneSites σ₀)^2*loc (off σ₀)^4*d.C0)^2:=by
    rw [←d.ck,add_pow_char _ _ 2,mul_pow,d.p2,d.q2,d.r2,←a.a,←a.b,←a.c]
    refine dvd_trans ?_ (p.deal_z u.z u.hz.mem)
    rw [mul_pow,←pow_mul]
    exact dvd_mul_left _ _
  have cg:=u.hz.cop
  rw [h] at cg
  have g:IsCoprime (p.r u.z) (loc (highPlaneSites σ₀)):=
    cg.of_isCoprime_of_dvd_right (site_dvd σ₀ _ (fun i hi=>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
  have o:IsCoprime (p.r u.z) (loc (off σ₀)):=
    cg.of_isCoprime_of_dvd_right (site_dvd σ₀ _ (fun i hi=>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
  have co:IsCoprime (p.r u.z) (loc (highPlaneSites σ₀)^8*loc (off σ₀)^8):=
    g.pow_right.mul_right o.pow_right
  have cu:IsCoprime U (loc (highPlaneSites σ₀)^8*loc (off σ₀)^8):=
    co.pow_left.of_isCoprime_of_dvd_left ur
  apply (co.pow_left.mul_left cu.pow_left).dvd_of_dvd_mul_left
  apply (show IsCoprime (p.r u.z^12*U^3) ((delta σ*p.r y*v.t)^4)
    from cop.pow.mul_left c.pow).dvd_of_dvd_mul_right
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 (delta_nonzero σ₀))).mp
  have dm:=mul_dvd_mul div rd
  rw [show OpSite σ₀ κ=loc (highPlaneSites σ₀)^4*d.E from d.oe] at dm
  convert dm using 1 <;> ring
end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
