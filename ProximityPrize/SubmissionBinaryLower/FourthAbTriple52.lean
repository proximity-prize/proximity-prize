import ProximityPrize.SubmissionBinaryLower.FourthAbTriple49
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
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
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
open Family47
variable {F:Type*} [Field F] [CharP F 2] (i:K →+* F) (x:F)

omit [CharP F 2] in
theorem low_zero52 (h:0< v4 i x (loc (triple49 D))):v4 i x (loc (low D))=0:=by
  obtain ⟨j,hj,hx⟩:=vloc i x h
  have := vnn i x (loc (low D))
  by_contra! ne
  obtain ⟨w,hw,hwx⟩:=vloc i x (show 0< v4 i x (loc (low D)) by omega)
  have eq:w=j:=BinaryIRSProfile.domain.injective (i.injective (hwx.symm.trans hx))
  subst w
  exact (not_lt.mpr (le_trans (by decide : (2:ℕ)≤3) (Finset.mem_filter.mp hj).2))
    (Finset.mem_filter.mp hw).2

include f in
theorem triple_q52 (h:0< v4 i x (loc (triple49 D))):
    v4 i x f.Δ+1 ≤ v4 i x f.q:=by
  obtain ⟨j,hj,hx⟩:=vloc i x h
  have hk:3≤D.k j:=(Finset.mem_filter.mp hj).2
  obtain ⟨av,bv,_⟩:=f.v_bound49 i x h
  let π:=X-C (BinaryIRSProfile.domain j)
  have pn:π≠0:=X_sub_C_ne_zero _
  have pv:0<v4 i x π:=by
    apply (vroot i x pn).mpr
    rw [hx,veval];simp [π]
  have dv:π^2∣Mi D 1+(D.gj 1*C (D.y j)).derivative:=
    (jet_at47 D j (by omega) (C (D.y j)) (by simp)).2.1
  have u:At4 i x (Mi D 1+(D.gj 1*C (D.y j)).derivative) 2:=by
    intro n
    have := vdvd i x n dv
    rw [vpow i x pn] at this
    norm_num only [Nat.cast_ofNat] at this
    omega
  have m1:At4 i x (Mi D 1) 2:=by
    have a:=((a4 i x (D.gj 1)).mul (a40 i x (C (D.y j)))).deriv
    have p:=u.add (a.weaken (by omega))
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at p
    exact p
  have eq:f.q^2*S.R=delta S*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
    have h1:=syzygy_derivative S 1
    have h2:=syzygy_derivative S 2
    rw [derivative_mul] at h1 h2
    rw [f.q2,derivative_mul];unfold delta Mi
    linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
  by_cases d:0<v4 i x (delta S)
  · obtain ⟨rn,rp⟩:=dR_mul i x S d
    have ar:=((a4 i x (D.gj 2)).mul m1).weaken (show (3:ℤ)≤_ by omega)
    have br:=((a4 i x (D.gj 1)).mul (a40 i x (Mi D 2))).weaken (show (3:ℤ)≤_ by omega)
    have v:= (a4 i x (delta S)).mul (ar.add br)
    rw [←eq] at v
    have w:=v (mul_ne_zero (pow_ne_zero _ f.qn) rn)
    rw [vmul i x (pow_ne_zero _ f.qn) rn,vpow i x f.qn] at w
    have:=f.vΔ i x
    norm_num at w
    omega
  have qq:=congrArg (v4 i x) f.q2
  rw [vpow i x f.qn] at qq
  have n:(D.gj 2*D.gj 1).derivative≠0:=by rw [←f.q2];exact pow_ne_zero _ f.qn
  have v:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv n
  have:=f.vΔ i x
  norm_num only [Nat.cast_ofNat] at qq
  omega

end Twin
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
