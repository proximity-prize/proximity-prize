import ProximityPrize.SubmissionBinaryLower.FourthPoleMix48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres Tangent47
abbrev Tri (K:Type) [Field K] := BiPoly (Polynomial K)
theorem divider (t:K[X]) (tn:t≠0) :
    ∃f:Tri K →ₗ[K] Tri K,∀Q:Tri K,C (t.map C)∣Q → Q=C (t.map C)*f Q := by
  let L : Tri K:= C (t.map C)
  have ln:L≠0:=C_ne_zero.mpr ((Polynomial.map_eq_zero_iff C_injective).not.mpr tn)
  let m:Tri K →ₗ[K] Tri K:=
    { toFun := fun Q=>L*Q
      map_add' := fun _ _=>mul_add _ _ _
      map_smul' := fun c Q=>mul_smul_comm c L Q }
  have inj:Function.Injective m:=fun _ _ h=>mul_left_cancel₀ ln h
  obtain ⟨f,e⟩:=m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨f,?_⟩
  rintro Q ⟨V,rfl⟩
  have E:=LinearMap.congr_fun e V
  change f (C (t.map C)*V)=V at E
  rw [E]

theorem spec_multiple (Q R:Tri K) (z:K) (t:K[X])
    (e:Q=C (t.map C)*R) : specialize Q z=C t*specialize R z := by
  rw [e,specialize,Polynomial.map_mul,map_C,Polynomial.coe_mapRingHom,Polynomial.map_map]
  have h:(evalRingHom z).comp C=RingHom.id K:=by ext x; simp
  rw [h,Polynomial.map_id]
  rfl

theorem subflow (h f Q:BiPoly K) (t:K[X]) (tn:t≠0) (td:t.derivative=0)
    (fl:flow f h (C t*Q)=0) : flow f h Q=0 := by
  rw [flow,dXBi_mul,dxC,td,map_zero,zero_mul,zero_add,derivative_C_mul] at fl
  rw [flow]
  apply mul_left_cancel₀ (C_ne_zero.mpr tn)
  rw [mul_zero]
  linear_combination fl

theorem reduced_flow (F G:ContactPoly (Polynomial K)) (s:ℕ)
    (hF:F.natDegree≤1) (hG:G.natDegree≤ s)
    (dF:contactDeriv F=0) (dG:contactDeriv G=0) (even:s%2=0)
    (t:K[X]) (tn:t≠0) (R:Tri K) (e:F.resultant G 1 s=C ((t^(4*s)).map C)*R)
    (z:K) : flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize R z)=0 := by
  have E:=spec_flow F G s hF hG dF dG even z
  rw [spec_multiple _ R z _ e] at E
  exact subflow _ _ _ _ (pow_ne_zero _ tn)
    (by rw [show 4*s=2*(2*s) by omega];exact Fixed.even_pow _ _) E


end
end ProximityPrize.SubmissionBinaryLower.Pole48
