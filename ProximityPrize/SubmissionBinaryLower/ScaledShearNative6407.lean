import ProximityPrize.SubmissionBinaryLower.ScaledShearMaps6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearRank6407
set_option Elab.async false

-- merged module ScaledShearBad6407
section Merged_ScaledShearBad6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6407RectangularOrdinate
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3900
local notation "K" => BinaryIRSProfile.Field

noncomputable def imageSource (a : K[X]) (w W s J : ℕ) :
    (CappedSlots (w+a.natDegree) W s 0 0 J→K)→ₗ[K]ContactPoly K :=
  (pullbackLM a).comp (scalarSourceLM (w+a.natDegree) W s J)

noncomputable def badSource (a : K[X]) (w W s J : ℕ) (F : ContactPoly K) :
    Submodule K (CappedSlots (w+a.natDegree) W s 0 0 J→K) :=
  (LinearMap.range (LinearMap.mulLeft K F)).comap (imageSource a w W s J)

private theorem weight_mono (w w' : ℕ) (h : w≤w') (G : ContactPoly K) :
    wdeg w G≤wdeg w' G := by
  apply (wdeg_le_iff _ _ _).mpr
  intro k j i nz
  have e := (wdeg_le_iff w' _ G).mp le_rfl k j i nz
  have a := Nat.mul_le_mul_left j h
  have b := Nat.mul_le_mul_left k (Nat.sub_le_sub_right h 1)
  omega

theorem bad_injection (w W s J D : ℕ) (hw : 1<w)
    (a : K[X]) (an : a≠0) (a2 : a.derivative.derivative=0)
    (F : ContactPoly K) (lin : F.natDegree=1)
    (fdeg : (F.coeff 0).natDegree≤5) (hdeg : (F.coeff 1).natDegree=4)
    (log : a*(F.coeff 0).coeff 5=a.derivative*(F.coeff 1).coeff 4)
    (fd : contactDeriv F=0)
    (capD : (W-wdeg w F)/(w-1)≤D) :
    ∃ L : badSource a w W s J F →ₗ[K]
          (CappedSlots w (W-wdeg w F+2*D*a.natDegree) (s-1) 0 0 (J-4)→K),
      Function.Injective L := by
  let U := CappedSlots (w+a.natDegree) W s 0 0 J→K
  let bad := badSource a w W s J F
  let mulF : ContactPoly K→ₗ[K]ContactPoly K := LinearMap.mulLeft K F
  have fn : F≠0 := by intro z; simp [z] at lin
  have inj : Function.Injective mulF := mul_right_injective₀ fn
  let factored : bad→ₗ[K]LinearMap.range mulF :=
    ((imageSource a w W s J).comp bad.subtype).codRestrict _ (fun f => f.property)
  let coef : bad→ₗ[K]ContactPoly K :=
    ((LinearEquiv.ofInjective mulF inj).symm.toLinearMap).comp factored
  let inv := (inverseRectLM a D).comp coef
  let Wc := W-wdeg w F+2*D*a.natDegree
  let reader := scalarReadLM w Wc (s-1) (J-4)
  have fact (u : bad) : pullback a (scalarSource (u.val:U))= F*(coef u) := by
    have h := congrArg Subtype.val ((LinearEquiv.ofInjective mulF inj).apply_symm_apply (factored u))
    exact h.symm
  have Hwt (u : bad) : wdeg w (coef u)≤W-wdeg w F := by
    by_cases zero : coef u=0
    · simp [zero,wdeg]
    have b := scalarSource_bounds (by omega : 0<w+a.natDegree) (u.val:U)
    have h := (weight_pullback w hw.le a (scalarSource (u.val:U))).trans b.2.2.1
    rw [fact u,wdeg_mul w fn zero] at h
    omega
  have clear (u : bad) := support_clear_bound w (W-wdeg w F) D hw capD (coef u) (Hwt u)
  have inv_eq (u : bad) : inv u=inverseCleared a (2*D) (coef u) := inverseRect_eq a D _ (clear u)
  have recov (u : bad) : scalarSource (reader (inv u))=inv u := by
    rw [inv_eq u]
    by_cases zero : coef u=0
    · have hz : inverseCleared a (2*D) (coef u)=0 := by simp [zero,inverseCleared]
      rw [hz, map_zero]
      exact LinearMap.map_zero (scalarSourceLM w Wc (s-1) (J-4))
    have b := scalarSource_bounds (by omega : 0<w+a.natDegree) (u.val:U)
    have hc := bounded_cleared_cofactor w W s J D hw a an a2 F (scalarSource (u.val:U)) (coef u)
      zero lin fdeg hdeg log fd b.1 b.2.2.1 b.2.1 b.2.2.2 capD (fact u)
    exact scalar_right_inverse (by omega : 0<w) _ hc.1 hc.2.1
      ((weight_mono w (w+a.natDegree) (Nat.le_add_right _ _) _).trans hc.2.2.1) hc.2.2.2
  refine ⟨reader.comp inv,?_⟩
  intro u v e
  have h := congrArg scalarSource e
  change scalarSource (reader (inv u))=scalarSource (reader (inv v)) at h
  rw [recov u,recov v,inv_eq u,inv_eq v] at h
  have same := inverseCleared_inj a an (2*D) (coef u) (coef v) (clear u) (clear v) h
  have pulled : pullback a (scalarSource (u.val:U))=pullback a (scalarSource (v.val:U)) := by
    rw [fact u,fact v,same]
  apply Subtype.ext
  have read := congrArg (scalarReadLM (w+a.natDegree) W s J) (injective_pullback a an pulled)
  rw [scalar_left_inverse (by omega : 0<w+a.natDegree),scalar_left_inverse (by omega : 0<w+a.natDegree)] at read
  exact read

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearBad6407

-- merged module ScaledShearNative6407
section Merged_ScaledShearNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6402MixedDegree B6407RectangularOrdinate
open B6402SeedCoordinates B6402QuotientSpace
open B6401FactorBound (cLiftZ)
open scoped BigOperators Classical
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field

noncomputable def nativeLM (a : K[X]) (w W s J : ℕ) :=
  (readLM w W s).comp (liftLM.comp (imageSource a w W s J))

theorem native_source {w W s J : ℕ} (hw : 1<w) (a : K[X])
    (a2 : derivative (derivative a)=0) (u : CappedSlots (w+a.natDegree) W s 0 0 J→K) :
    source 0 0 (nativeLM a w W s J u)=cLiftZ (pullback a (scalarSource u)) := by
  have b := scalarSource_bounds (by omega : 0<w+a.natDegree) u
  let P := pullback a (scalarSource u)
  have inv : contactDeriv P=0 := by
    dsimp [P]
    rw [commutes_contact a a2,b.1,map_zero]
  have sl : P.natDegree≤s := (pullback_slope a _).trans b.2.1
  have wt : wdeg w P≤W := (weight_pullback w hw.le a _).trans b.2.2.1
  obtain ⟨v,e⟩ := scalarSource_spans (by omega : 0<w) P inv sl wt (le_refl (ydeg P))
  let G := source 0 0 (extend w W s 0 0 (ydeg P) v)
  have sz : mixed 0 G≤0 := (source_bounds (by omega : 0<w) _).2.2.2
  have lift : cLiftZ P=G := by rw [←e]; exact seedfree_lift G sz
  change source 0 0 (B6402QuotientSpace.read w W s 0 0 (cLiftZ P))=cLiftZ P
  rw [lift]
  have rd : B6402QuotientSpace.read w W s 0 0 G=extend w W s 0 0 (ydeg P) v :=
    read_source (by omega : 0<w) _
  rw [rd]

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearNative6407
