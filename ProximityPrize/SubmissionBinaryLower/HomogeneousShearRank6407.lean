import ProximityPrize.SubmissionBinaryLower.HomogeneousShearResultant6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearRank6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6500000
variable {K : Type*} [Field K] [CharP K 2]

private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

noncomputable def nativeBad (a : K[X]) (w W s J : ℕ) (F : ContactPoly K) :
    Submodule K (ShearSlots w W s J a.natDegree→K) :=
  (LinearMap.range (LinearMap.mulLeft K F)).comap (shearedSource a w W s J)

attribute [local irreducible] shearedSource changedOrdinate
theorem nativeBad_inj {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    (w W s J : ℕ) (hw : 1<w) (F : ContactPoly K)
    (fn : F≠0) (lin : F.natDegree=1) (inv : contactDeriv F=0)
    (cap : (changedOrdinate (loc a.derivative / loc a) F).natDegree=4) :
    ∃ f : nativeBad a w W s J F→ₗ[K]
        (ShearSlots w (W-wdeg w F) (s-1) (J-4) a.natDegree→K),
      Function.Injective f := by
  let bad := nativeBad a w W s J F
  let src := shearedSource a w W s J
  let mulF : ContactPoly K→ₗ[K]ContactPoly K := LinearMap.mulLeft K F
  have mi : Function.Injective mulF := fun _ _ e => mul_left_cancel₀ fn e
  let inside : bad→ₗ[K]LinearMap.range mulF :=
    LinearMap.codRestrict (LinearMap.range mulF) (src.comp bad.subtype) fun u => u.property
  let H : bad→ₗ[K]ContactPoly K := (LinearEquiv.ofInjective mulF mi).symm.toLinearMap.comp inside
  have e (u : bad) : src u.val=F*H u := by
    have h := (LinearEquiv.ofInjective mulF mi).apply_symm_apply (inside u)
    exact (congrArg Subtype.val h).symm
  let co := shearedSource a w (W-wdeg w F) (s-1) (J-4)
  have ci : Function.Injective co := shearedSource_injective an ab hw
  have mem (u : bad) : H u∈LinearMap.range co := by
    by_cases hz : H u=0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨gi,gs,gw,gy⟩ := shearedSource_bounds an ab hw u.val
    have gg := (changedOrdinate_cap _ _ _).mpr gy
    have h := bounded_native_multiple _ w W s J fn hz (e u) inv gi gs gw cap gg
    obtain ⟨v,hv⟩ := shearedSource_complete an ab hw h.1 h.2.2.1
      (by simpa only [lin] using h.2.1) ((changedOrdinate_cap _ _ _).mp h.2.2.2)
    exact ⟨v,hv⟩
  let into := LinearMap.codRestrict (LinearMap.range co) H mem
  let out := (LinearEquiv.ofInjective co ci).symm.toLinearMap
  refine ⟨out.comp into,?_⟩
  intro u v h
  have underlying : H u=H v := congrArg Subtype.val ((LinearEquiv.ofInjective co ci).symm.injective h)
  apply Subtype.ext
  exact shearedSource_injective an ab hw ((e u).trans (underlying ▸ (e v).symm))

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
