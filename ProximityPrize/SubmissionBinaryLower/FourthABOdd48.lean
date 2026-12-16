import ProximityPrize.SubmissionBinaryLower.FourthABHigh48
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

theorem loc_coprime (g:K[X]) (A:Finset I) (hn:∀i∈A,g.eval (BinaryIRSProfile.domain i)≠0) :
    IsCoprime g (loc A) := by
  apply IsCoprime.prod_right
  intro i hi
  let x:=BinaryIRSProfile.domain i
  have n:g.eval x≠0:=hn i hi
  refine ⟨C (g.eval x)⁻¹,-C (g.eval x)⁻¹ * (g /ₘ (X-C x)),?_⟩
  have e:=modByMonic_add_div g (X-C x)
  rw [modByMonic_X_sub_C_eq_C_eval] at e
  change C (g.eval x)⁻¹*g+ -C (g.eval x)⁻¹*(g /ₘ (X-C x))*(X-C x)=1
  calc
    _=C (g.eval x)⁻¹*C (g.eval x):=by linear_combination -C (g.eval x)⁻¹*e
    _=1:=by rw [←map_mul,inv_mul_cancel₀ n,map_one]

theorem odd_factor (f:Twin s) (h:TInput47 D t) :
    ∃r:K[X], r∣t ∧ 2*Tloss47 D t ≤ t.natDegree+r.natDegree ∧
      ∀x:K[X],t∣t.derivative*x → r∣x := by
  let A:=Finset.univ.filter fun i=> D.k i=1 ∧ t.eval (BinaryIRSProfile.domain i)=0
  let J:=loc A
  have jn:J≠0:=loc_nonzero _
  have jd:J∣t:=by
    rw [←pow_one J]
    apply loc_dvd_pow
    intro i hi
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2.2
  obtain ⟨b,hb⟩:=show J∣t from jd
  obtain ⟨d,r,u,dn,eq,e,cp⟩:=reduce47 J b (.inl jn)
  have bn:b≠0:=right_ne_zero_of_mul (hb ▸ h.tn:J*b≠0)
  have rn:r≠0:=right_ne_zero_of_mul (eq ▸ jn:d*r≠0)
  have un:u≠0:=right_ne_zero_of_mul (e ▸ bn:d*u≠0)
  refine ⟨r,(show r∣J from eq.symm ▸ dvd_mul_left _ _).trans jd,?_,?_⟩
  · have ja:Tloss47 D t=J.natDegree:=(loc_deg A).symm
    rw [ja,hb,natDegree_mul jn bn,eq,e,natDegree_mul dn rn,natDegree_mul dn un]
    omega
  · intro x dx
    have nd:J∣Ndom:=by
      rw [←pow_one J]
      apply loc_dvd_pow
      exact fun i hi=>by rw [pow_one];exact dvd_iff_isRoot.mpr (locator_root i)
    obtain ⟨M,em⟩:=nd
    have c:J∣J.derivative*(b*x):=by
      rw [hb,derivative_mul,add_mul] at dx
      rw [←mul_assoc]
      obtain ⟨B,hB⟩:=dx
      refine ⟨b*B-b.derivative*x,?_⟩
      linear_combination hB
    have y:J∣C f.μ*(b*x):=by
      rw [←f.md,em,derivative_mul,add_mul]
      exact dvd_add (by rw [mul_right_comm];exact dvd_mul_of_dvd_left c _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have u1:IsUnit (C f.μ):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr f.mn)
    have q:J∣b*x:=((isCoprime_zero_left.mpr u1).of_isCoprime_of_dvd_left (dvd_zero J)).dvd_of_dvd_mul_left y
    rw [eq,e,mul_assoc] at q
    exact cp.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left dn).mp q)

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
