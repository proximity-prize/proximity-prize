import ProximityPrize.SubmissionBinaryLower.FourthABOdd48
import ProximityPrize.SubmissionBinaryLower.FourthABPole48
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

open B6407Prefix.Sphere47

theorem clear_high (tp:TInput47 D t) :
    IsCoprime t (loc (nativeHighSites D)) :=
  loc_coprime t _ (fun i hi=>tp.clear i (Finset.mem_filter.mp hi).2)

theorem clear_peak (a:K[X]) (cp:IsCoprime a (loc (nativeHighSites D))) :
    IsCoprime a (loc (peaks D)) := by
  apply cp.of_isCoprime_of_dvd_right
  rw [←pow_one (loc (peaks D))]
  apply loc_dvd_pow
  intro i hi
  rw [pow_one]
  exact loc_factor i _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide : 2≤3)
    (Finset.mem_filter.mp hi).2⟩)

theorem site_low (f:Twin s) (fc:f.C0.derivative=0) :
    op (D.gj 2) f.κ (Ndom*(D.gj 1*mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)
      +D.gj 0*base (D.gj 2) (D.gj 1) (D.gj 0))) =
      (loc (highPlaneSites s)^8*loc (off s)^8)*(f.E*f.C0^2) := by
  have hh:hasseDeriv 2 ((cap s f)^2)=0:=by rw [hasse2_square,flat_cap f fc,zero_pow (by decide : 2≠0)]
  rw [mix_wit f,base_wit f,←mul_assoc (D.gj 1) (s.R^2),←mul_assoc (D.gj 0) ((delta s)^2),
      ←add_mul,←mul_assoc Ndom,mul_comm _ ((cap s f)^2),
      op_mul_flat _ _ _ _ (derivative_square _) hh]
  change (cap s f)^2*OpSite s f.κ=_
  rw [f.oe]
  unfold cap
  ring

theorem clear_move (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) :
    ∃r:K[X], r∣t ∧ 2*Tloss47 D t ≤ t.natDegree+r.natDegree ∧
      t^16*r^3∣f.E*f.C0^2 := by
  obtain ⟨r,rt,rd,rp⟩:=odd_factor f tp
  refine ⟨r,rt,rd,?_⟩
  have cp:=clear_high tp
  have cg:IsCoprime t (loc (highPlaneSites s)):=cp.of_isCoprime_of_dvd_right
    (LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
  have co:IsCoprime t (loc (off s)):=cp.of_isCoprime_of_dvd_right
    (LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
  have cc:IsCoprime t (loc (highPlaneSites s)^8*loc (off s)^8):=cg.pow_right.mul_right co.pow_right
  have cr:=cc.of_isCoprime_of_dvd_left rt
  apply (cc.pow_left.mul_left cr.pow_left).dvd_of_dvd_mul_left
  rw [←site_low f fc]
  obtain ⟨⟨n,en⟩,⟨m,em⟩,A,B,ha,hb,da,db,dc⟩:=tp.charges
  obtain ⟨X₁,h1⟩:=rp _ da
  obtain ⟨X₂,h2⟩:=rp _ db
  obtain ⟨X₃,h3⟩:=rp _ dc
  rw [ha,hb,h1,h2,h3,em,en]
  exact main_pow _ _ _ _ _ _ _ _ _ _

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
