import ProximityPrize.SubmissionLower.LegacyPart234
import Mathlib.RingTheory.Localization.Algebra
import ProximityPrize.SubmissionLower.LegacyPart237
import ProximityPrize.SubmissionLower.LegacyPart110
import ProximityPrize.SubmissionLower.LegacyPart137
import ProximityPrize.SubmissionLower.CrossingCharts

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart239
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionTameCoefficientLine
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial LaurentPolynomial LineEuler Module
open scoped Polynomial BigOperators
variable (k : Type) [Field k]
abbrev PlaneRing := (Polynomial (Polynomial k))
abbrev PlaneField := FractionRing (PlaneRing k)
abbrev GenericCoefficients := FractionRing (Polynomial k)
abbrev GenericLine := (Polynomial (GenericCoefficients k))
abbrev coeffDenominators : Submonoid (PlaneRing k) := (nonZeroDivisors (Polynomial k)).map Polynomial.C
attribute [local instance] Polynomial.algebra Polynomial.isLocalization
private theorem coeffDenominators_regular : coeffDenominators k≤nonZeroDivisors (PlaneRing k) := by
  rintro _ ⟨a,ha,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (C_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
def genericFinite : GenericLine k→+*PlaneField k :=
  IsLocalization.lift (M:=coeffDenominators k) (g:=algebraMap _ _) fun s=>
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (PlaneRing k) _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (coeffDenominators_regular k s.property)))
theorem genericFinite_on_plane (a : PlaneRing k) :
    genericFinite k (algebraMap (PlaneRing k) (GenericLine k) a)=algebraMap (PlaneRing k) (PlaneField k) a :=
  IsLocalization.lift_eq _ _
theorem genericFinite_fraction :
    let : Algebra (GenericLine k) (PlaneField k) := (genericFinite k).toAlgebra
    IsFractionRing (GenericLine k) (PlaneField k) := by
  let : Algebra (GenericLine k) (PlaneField k) := (genericFinite k).toAlgebra
  let : IsScalarTower (PlaneRing k) (GenericLine k) (PlaneField k) :=
    IsScalarTower.of_algebraMap_eq (fun p=>(genericFinite_on_plane k p).symm)
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (coeffDenominators k) _ _
private theorem genericFinite_injective : Function.Injective (genericFinite k) := by
  let : Algebra (GenericLine k) (PlaneField k) := (genericFinite k).toAlgebra
  let : IsFractionRing (GenericLine k) (PlaneField k) := genericFinite_fraction k
  exact IsFractionRing.injective _ _
private abbrev t : PlaneField k := genericFinite k (Polynomial.X (R:=GenericCoefficients k))
private theorem t_ne : t k≠0 := (map_ne_zero_iff _ (genericFinite_injective k)).mpr Polynomial.X_ne_zero
def genericLaurent : Laurent (GenericCoefficients k)→+*PlaneField k :=
  LaurentPolynomial.eval₂ ((genericFinite k).comp Polynomial.C) (Units.mk0 (t k) (t_ne k))
theorem genericLaurent_finite :
    (genericLaurent k).comp (chartEmbedding false).toRingHom=genericFinite k := by
  apply Polynomial.ringHom_ext
  · intro a
    change genericLaurent k (Polynomial.toLaurent (Polynomial.C a)) = _
    rw [genericLaurent,LaurentPolynomial.eval₂_toLaurent,Polynomial.eval₂_C]
    rfl
  · change genericLaurent k (Polynomial.toLaurent (Polynomial.X (R:=GenericCoefficients k))) = _
    rw [genericLaurent,LaurentPolynomial.eval₂_toLaurent,Polynomial.eval₂_X]
    rfl
abbrev genericInverse : GenericLine k→+*PlaneField k :=
  Polynomial.eval₂RingHom ((genericFinite k).comp Polynomial.C) ((t k)⁻¹)
theorem genericLaurent_inverse :
    (genericLaurent k).comp (chartEmbedding true).toRingHom=genericInverse k := by
  apply Polynomial.ringHom_ext
  · intro a
    change genericLaurent k (invert (Polynomial.toLaurent (Polynomial.C a))) = _
    rw [Polynomial.toLaurent_C,invert_C,genericLaurent,LaurentPolynomial.eval₂_C]
    exact (Polynomial.eval₂_C _ _).symm
  · change genericLaurent k (invert (Polynomial.toLaurent (Polynomial.X (R:=GenericCoefficients k)))) = _
    rw [Polynomial.toLaurent_X,invert_T]
    have val := LaurentPolynomial.eval₂_T_neg_n ((genericFinite k).comp Polynomial.C) (Units.mk0 (t k) (t_ne k)) 1
    simpa only [genericLaurent,genericInverse,Int.natCast_one,pow_one,Units.val_inv_eq_inv_val,
      Units.val_mk0,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X] using val
theorem genericInverse_fractions :
    let : Algebra (GenericLine k) (PlaneField k) := (genericInverse k).toAlgebra
    IsFractionRing (GenericLine k) (PlaneField k) := by
  let J := (genericFinite k).comp Polynomial.C
  let : Algebra (GenericCoefficients k) (PlaneField k) := J.toAlgebra
  have finite_eval : Polynomial.eval₂RingHom J (t k)=genericFinite k :=
    Polynomial.ringHom_ext (fun _=>Polynomial.eval₂_C _ _) (Polynomial.eval₂_X _ _)
  have transcend : Transcendental (GenericCoefficients k) (t k) := by
    apply transcendental_iff_injective.mpr
    change Function.Injective (Polynomial.eval₂RingHom J (t k))
    rw [finite_eval]
    exact genericFinite_injective k
  have inv_transcend : Transcendental (GenericCoefficients k) ((t k)⁻¹) := by
    simpa only [Transcendental,IsAlgebraic.inv_iff] using transcend
  have inj : Function.Injective (genericInverse k) := transcendental_iff_injective.mp inv_transcend
  have repr (a : PlaneField k) : ∃ x y : GenericLine k,genericFinite k x/genericFinite k y=a := by
    let : Algebra (GenericLine k) (PlaneField k) := (genericFinite k).toAlgebra
    let : IsFractionRing (GenericLine k) (PlaneField k) := genericFinite_fraction k
    obtain ⟨x,y,_,eq⟩ := IsFractionRing.div_surjective (GenericLine k) a
    exact ⟨x,y,eq⟩
  let : Algebra (GenericLine k) (PlaneField k) := (genericInverse k).toAlgebra
  let : FaithfulSMul (GenericLine k) (PlaneField k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  apply IsFractionRing.of_field
  intro a
  obtain ⟨x,y,eq⟩ := repr a
  let N := max x.natDegree y.natDegree
  let : Invertible (t k) := invertibleOfNonzero (t_ne k)
  have reflect (p : GenericLine k) (hp : p.natDegree≤N) :
      genericInverse k (p.reflect N)=genericFinite k p*((t k)⁻¹)^N := by
    have h := Polynomial.eval₂_reflect_mul_pow J (t k) N p hp
    rw [invOf_eq_inv] at h
    change genericInverse k (p.reflect N)*(t k)^N=(Polynomial.eval₂RingHom J (t k)) p at h
    rw [finite_eval] at h
    apply mul_right_cancel₀ (pow_ne_zero N (t_ne k))
    rw [h,mul_assoc,←mul_pow,inv_mul_cancel₀ (t_ne k),one_pow,mul_one]
  refine ⟨x.reflect N,y.reflect N,?_⟩
  change a=genericInverse k (x.reflect N)/genericInverse k (y.reflect N)
  rw [reflect x (le_max_left _ _),reflect y (le_max_right _ _),
    mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero (t_ne k)))]
  exact eq.symm
variable {E : Type} [Field E] [Algebra (PlaneRing k) E] [Algebra (PlaneField k) E]
  [IsScalarTower (PlaneRing k) (PlaneField k) E]
  [FiniteDimensional (PlaneField k) E] [Algebra.IsSeparable (PlaneField k) E]
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameCoefficientLine
section Merged_R6960CollisionMarkedGenericFrames
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedRestrictionTorus RetainedSurfaceClass MonicFourChartDescent
open Polynomial Module CollisionTame LineEuler
open scoped Polynomial Lower6960.MonicChartProbes
open Lower6960.CollisionMarked (outerPlane outerField outer_X outer_CC outer_CX outerField_fraction)
open Lower6960.CollisionTame (genericFinite_on_plane genericFinite_fraction genericLaurent_finite genericLaurent_inverse genericInverse_fractions genericInverse coeffDenominators)
attribute [local instance] Polynomial.algebra Polynomial.isLocalization
def genericPlaneField (j:Bool) : FractionRing (Plane L)≃+*ChartField :=
  IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (Plane L)) (L:=ChartField)
    (Lower6960.CollisionMarked.outerPlane j false)
private theorem genericPlaneField_apply (j:Bool) (p:Plane L) :
    genericPlaneField j (algebraMap (Plane L) (FractionRing (Plane L)) p)=
      Lower6960.CollisionMarked.outerField j false p :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
def lineEmbedding (j b:Bool) : GenericLine L→+*ChartField :=
  (genericPlaneField j).toRingHom.comp ((genericLaurent L).comp (chartEmbedding b).toRingHom)
private theorem lineEmbedding_fraction (j b:Bool) :
    let : Algebra (GenericLine L) ChartField := (lineEmbedding j b).toAlgebra
    IsFractionRing (GenericLine L) ChartField := by
  let R := GenericLine L
  let F := FractionRing (Plane L)
  let g := (genericLaurent L).comp (chartEmbedding b).toRingHom
  let : Algebra R F := g.toAlgebra
  let : Algebra R ChartField := (lineEmbedding j b).toAlgebra
  let : IsFractionRing R F := by
    cases b
    · exact ((congrArg (fun h:R→+*F=>@IsFractionRing R _ F _ h.toAlgebra)
        (Lower6960.CollisionTame.genericLaurent_finite L)).symm ▸
          Lower6960.CollisionTame.genericFinite_fraction L)
    · exact ((congrArg (fun h:R→+*F=>@IsFractionRing R _ F _ h.toAlgebra)
        (Lower6960.CollisionTame.genericLaurent_inverse L)).symm ▸
          Lower6960.CollisionTame.genericInverse_fractions L)
  let e : F≃ₐ[R]ChartField := { genericPlaneField j with commutes' := fun _=>rfl }
  exact IsFractionRing.of_algEquiv e
theorem lineEmbedding_on_plane (j b:Bool) (p:Plane L) :
    lineEmbedding j b (algebraMap (Plane L) (GenericLine L) p)=
      Lower6960.CollisionMarked.outerField j b p := by
  let A := Plane L
  let R := GenericLine L
  let F := FractionRing A
  change ((genericPlaneField j).toRingHom.comp
    ((genericLaurent L).comp (chartEmbedding b).toRingHom)) (algebraMap A R p)=_
  cases b with
  | false =>
    rw [Lower6960.CollisionTame.genericLaurent_finite]
    change genericPlaneField j (genericFinite L (algebraMap A R p))=_
    rw [Lower6960.CollisionTame.genericFinite_on_plane,genericPlaneField_apply]
  | true =>
    have map_eq :
        ((genericPlaneField j).toRingHom.comp (Lower6960.CollisionTame.genericInverse L)).comp (algebraMap A R)=
          Lower6960.CollisionMarked.outerField j true := by
      apply Polynomial.ringHom_ext
      · intro a
        have scalar : Lower6960.CollisionMarked.outerField j false (C a)=
            Lower6960.CollisionMarked.outerField j true (C a) := by
          apply DFunLike.congr_fun
            (f:=(Lower6960.CollisionMarked.outerField j false).comp C)
            (g:=(Lower6960.CollisionMarked.outerField j true).comp C)
          apply Polynomial.ringHom_ext
          · exact fun c=>(Lower6960.CollisionMarked.outer_CC j false c).trans
              (Lower6960.CollisionMarked.outer_CC j true c).symm
          · exact (Lower6960.CollisionMarked.outer_CX j false).trans
              (Lower6960.CollisionMarked.outer_CX j true).symm
        change genericPlaneField j (Lower6960.CollisionTame.genericInverse L
          ((C a : A).map (algebraMap (Polynomial L) (GenericCoefficients L))))=_
        rw [map_C]
        change genericPlaneField j ((C (algebraMap (Polynomial L) (GenericCoefficients L) a)).eval₂
          ((genericFinite L).comp C) ((genericFinite L Polynomial.X)⁻¹))=_
        rw [eval₂_C]
        change genericPlaneField j (genericFinite L (C (algebraMap (Polynomial L) (GenericCoefficients L) a)))=_
        rw [show C (algebraMap (Polynomial L) (GenericCoefficients L) a)=algebraMap A R (C a) from
          (map_C (algebraMap (Polynomial L) (GenericCoefficients L))).symm]
        rw [Lower6960.CollisionTame.genericFinite_on_plane,genericPlaneField_apply,scalar]
      · change genericPlaneField j (Lower6960.CollisionTame.genericInverse L
          ((Polynomial.X:A).map (algebraMap (Polynomial L) (GenericCoefficients L))))=_
        rw [map_X]
        change genericPlaneField j (Polynomial.X.eval₂ ((genericFinite L).comp C)
          ((genericFinite L Polynomial.X)⁻¹))=_
        rw [eval₂_X,map_inv₀]
        have rel : genericPlaneField j (genericFinite L Polynomial.X)=coordinate (!j) := by
          have idX : (Polynomial.X:R)=algebraMap A R (Polynomial.X:A) := (map_X _).symm
          rw [idX,Lower6960.CollisionTame.genericFinite_on_plane,genericPlaneField_apply,
            Lower6960.CollisionMarked.outer_X]
          rfl
        rw [rel,Lower6960.CollisionMarked.outer_X]
        rfl
    rw [Lower6960.CollisionTame.genericLaurent_inverse]
    exact DFunLike.congr_fun map_eq p
variable {E:Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
  [Algebra.IsSeparable ChartField E]
@[instance_reducible] def genericLineAlgebra (j:Bool) : Algebra (Laurent (GenericCoefficients L)) E :=
  (((algebraMap ChartField E).comp (genericPlaneField j).toRingHom).comp (genericLaurent L)).toAlgebra
theorem generic_line_basis (j b:Bool) :
    let : Algebra (Laurent (GenericCoefficients L)) E := genericLineAlgebra j
    Nonempty (Basis (Fin (finrank ChartField E)) (GenericLine L)
      (chartOrder (k:=GenericCoefficients L) (E:=E) b)) := by
  let R := GenericLine L
  let : Algebra (Laurent (GenericCoefficients L)) E := genericLineAlgebra j
  let : Algebra R ChartField := (lineEmbedding j b).toAlgebra
  let : SMul R ChartField := (inferInstance : Algebra R ChartField).toSMul
  let : IsFractionRing R ChartField := lineEmbedding_fraction j b
  let : Algebra R E := ((algebraMap ChartField E).comp (lineEmbedding j b)).toAlgebra
  let : IsScalarTower R ChartField E := IsScalarTower.of_algebraMap_eq fun _=>rfl
  let C := integralClosure R E
  have inj : Function.Injective (algebraMap R E) := (algebraMap ChartField E).injective.comp
    (IsFractionRing.injective R ChartField)
  let : Module.IsTorsionFree R E := Module.IsTorsionFree.of_smul_eq_zero fun a x eq=>by
    rw [Algebra.smul_def,mul_eq_zero] at eq
    exact eq.imp (fun h=>inj (h.trans (map_zero _).symm)) id
  let : Module.Finite R C := IsIntegralClosure.finite R ChartField E C
  let : Module.Free R C := IsIntegralClosure.module_free R ChartField E C
  have rank : finrank R C=finrank ChartField E := IsIntegralClosure.rank R ChartField E C
  exact ⟨Module.finBasisOfFinrankEq R C rank⟩
theorem generic_line_trace_associated (j b:Bool) (δ:Plane L)
    (principal:lineDiscriminant (E:=E) j b=Ideal.span {δ}) :
    let : Algebra (Laurent (GenericCoefficients L)) E := genericLineAlgebra j
    ∀ a : Basis (Fin (finrank ChartField E)) (GenericLine L)
        (chartOrder (k:=GenericCoefficients L) (E:=E) b),
      Associated (Algebra.traceMatrix (GenericLine L) a).det
        ((Bivariate.swap δ).map (algebraMap (Polynomial L) (GenericCoefficients L))) := by
  let A := Plane L
  let B := A
  let F := FractionRing A
  let R := GenericLine L
  let : Algebra (Laurent (GenericCoefficients L)) E := genericLineAlgebra j
  let aA : Algebra A E := linePlaneAlgebra j b
  let : Algebra A E := aA
  let : Algebra F E := lineFractionAlgebra j b
  let : SMul A F := (inferInstance : Algebra A F).toSMul
  let tA : IsScalarTower A F E := linePlaneTower j b
  let : FiniteDimensional F E := Module.Finite.of_basis
    (lineFractionBasis (E:=E) j b (Module.finBasis ChartField E)).val
  let : Algebra.IsSeparable F E := lineFraction_separable j b
  let : Algebra B ChartField := (Lower6960.CollisionMarked.outerField j b).toAlgebra
  let : SMul B ChartField := (inferInstance : Algebra B ChartField).toSMul
  let : IsFractionRing B ChartField := Lower6960.CollisionMarked.outerField_fraction j b
  let aB : Algebra B E := ((algebraMap ChartField E).comp (Lower6960.CollisionMarked.outerField j b)).toAlgebra
  let : Algebra B E := aB
  let tB : IsScalarTower B ChartField E := IsScalarTower.of_algebraMap_eq fun _=>rfl
  let : IsScalarTower B ChartField E := tB
  let : Algebra R ChartField := (lineEmbedding j b).toAlgebra
  let : SMul R ChartField := (inferInstance : Algebra R ChartField).toSMul
  let : IsFractionRing R ChartField := lineEmbedding_fraction j b
  let : Algebra R E := ((algebraMap ChartField E).comp (lineEmbedding j b)).toAlgebra
  let : IsScalarTower R ChartField E := IsScalarTower.of_algebraMap_eq fun _=>rfl
  let : IsScalarTower B R ChartField := IsScalarTower.of_algebraMap_eq
    (R:=B) (S:=R) (A:=ChartField) fun p=>(lineEmbedding_on_plane j b p).symm
  let : IsScalarTower B R E := IsScalarTower.of_algebraMap_eq (R:=B) (S:=R) (A:=E) fun p=>by
    change algebraMap ChartField E (Lower6960.CollisionMarked.outerField j b p)=
      algebraMap ChartField E (lineEmbedding j b (algebraMap B R p))
    rw [lineEmbedding_on_plane]
  let e := Bivariate.swap.toRingEquiv (R:=L)
  have coord (p:A) : algebraMap B ChartField (e p)=linePlaneFractionEquiv j b (algebraMap A F p) := by
    rw [linePlaneFractionEquiv_apply]
    change (oriented j b (Bivariate.swap (Bivariate.swap p)):ChartField)=_
    rw [Bivariate.swap_swap_apply]
  have transport :=
    @discriminant_transport A B F ChartField E
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      aA aB inferInstance inferInstance tA tB
      inferInstance inferInstance inferInstance inferInstance
      e (linePlaneFractionEquiv j b) coord (fun _=>rfl)
  change (lineDiscriminant (E:=E) j b).map e.toRingHom=
    normalizationDiscriminant (A:=B) (E:=E) ChartField at transport
  rw [principal,Ideal.map_span,Set.image_singleton] at transport
  have loc := normalizationDiscriminant_map (A:=B) (R:=R) (F:=ChartField) (E:=E)
    (Lower6960.CollisionTame.coeffDenominators L)
  rw [←transport,Ideal.map_span,Set.image_singleton] at loc
  dsimp only
  intro a
  let aa : Basis (Fin (finrank ChartField E)) R (integralClosure R E) := a
  have basisDisc : normalizationDiscriminant (A:=R) (E:=E) ChartField=
      Ideal.span {(Algebra.traceMatrix R aa).det} :=
    normalizationDiscriminant_basis (A:=R) (E:=E) ChartField aa
  rw [basisDisc] at loc
  exact Ideal.span_singleton_eq_span_singleton.mp loc.symm
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedGenericFrames
end
end UnitLegacyPart239

section UnitLegacyPart240
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionMarkedGenericMeasure
section Merged_R6960CollisionMarkedLineTrace
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass RetainedRestrictionTorus LineEuler CollisionTame
open Polynomial Module Algebra Matrix
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial Matrix TensorProduct
open Lower6960.RetainedSurfaceClass (nodeRing eval_subtype vanishing_divides)
open Lower6960.RetainedSurfaceClass (point_polynomial)
variable {E : Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
local instance traceAxisRing (j:Bool) (z:L) : CommRing (Axis E j z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E j z)
local instance traceFibreRing [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (sliceIdeal E z)
abbrev lineChartRing (j b:Bool) (z:L) : Subring (Axis E j z) :=
  (imageAlg E j z b).toSubring
@[instance_reducible] def lineChartAlgebra (j b:Bool) (z:L) (_nz:z≠0) :
    Algebra (Polynomial L) (lineChartRing (E:=E) j b z) :=
  imagePolyAlgebra E j z b
def lineFibreRingEquiv (j b:Bool) (z:L) (nz:z≠0) :
    let : Algebra (Plane L) E := linePlaneAlgebra j b
    let : Algebra (Polynomial L) (lineChartRing (E:=E) j b z) := lineChartAlgebra j b z nz
    Fiber E z ≃ₐ[(Polynomial L)] lineChartRing (E:=E) j b z := by
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  let C := lineChartRing (E:=E) j b z
  let : Algebra (Polynomial L) C := lineChartAlgebra j b z nz
  let d := lineFibreData (E:=E) j b z nz
  let f := d.val.codRestrict C fun x=>(d.property.2.2 _).mp ⟨x,rfl⟩
  let g : Fiber E z→ₐ[(Polynomial L)] C := {
    f with
    commutes' := fun p=>Subtype.ext (lineFibreData_scalar j b z nz p) }
  exact AlgEquiv.ofBijective g
    ⟨fun _ _ h=>d.property.1 (congrArg Subtype.val h),
      fun v=>by
        obtain ⟨u,hu⟩ := (d.property.2.2 _).mpr v.property
        exact ⟨u,Subtype.ext hu⟩⟩
def lineChartLinearEquiv (j b:Bool) (z:L) (nz:z≠0) :
    let : Algebra (Polynomial L) (lineChartRing (E:=E) j b z) := lineChartAlgebra j b z nz
    chartImage E j z b ≃ₗ[(Polynomial L)] lineChartRing (E:=E) j b z := by
  let : Algebra (Polynomial L) (lineChartRing (E:=E) j b z) := lineChartAlgebra j b z nz
  exact {
    toFun := fun v=>⟨v.val,v.property⟩
    invFun := fun v=>⟨v.val,v.property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl
    map_add' := fun _ _=>rfl
    map_smul' := fun _ _=>rfl }
private theorem trace_basis_associated {R S:Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] {m n:ℕ} (a:Basis (Fin m) R S) (b:Basis (Fin n) R S) :
    Associated (traceMatrix R a).det (traceMatrix R b).det := by
  classical
  have eq : m=n := by
    have am := finrank_eq_card_basis a
    have bm := finrank_eq_card_basis b
    simpa only [Fintype.card_fin] using am.symm.trans bm
  subst n
  apply Ideal.span_singleton_eq_span_singleton.mp
  have h := (gramIdeal_basis (traceForm R S) a).symm.trans (gramIdeal_basis (traceForm R S) b)
  exact h
theorem selected_line_trace_associated (j b:Bool) (z:L) (nz:z≠0) {m:ℕ}
    (bf:Basis (Fin m) (Polynomial L) (chartImage E j z b)) (δ:Plane L)
    (principal : let : Algebra (Plane L) E := linePlaneAlgebra j b
      let : Algebra (FractionRing (Plane L)) E := lineFractionAlgebra j b
      let : SMul (Plane L) (FractionRing (Plane L)) :=
        (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
      let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := linePlaneTower j b
      let : FiniteDimensional (FractionRing (Plane L)) E := Module.Finite.of_basis
        (lineFractionBasis (E:=E) j b (Module.finBasis ChartField E)).val
      ∀ [Algebra.IsSeparable (FractionRing (Plane L)) E],
        normalizationDiscriminant (A:=Plane L) (E:=E) (FractionRing (Plane L))=Ideal.span {δ})
    [Algebra.IsSeparable ChartField E] :
    let : Algebra (Polynomial L) (lineChartRing (E:=E) j b z) := lineChartAlgebra j b z nz
    Associated (traceMatrix (Polynomial L) (bf.map (lineChartLinearEquiv j b z nz))).det (δ.eval (C z)) := by
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  let : Algebra (FractionRing (Plane L)) E := lineFractionAlgebra j b
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := linePlaneTower j b
  let : FiniteDimensional (FractionRing (Plane L)) E := Module.Finite.of_basis
    (lineFractionBasis (E:=E) j b (Module.finBasis ChartField E)).val
  let : Algebra.IsSeparable (FractionRing (Plane L)) E := lineFraction_separable j b
  let : Algebra (Polynomial L) (lineChartRing (E:=E) j b z) := lineChartAlgebra j b z nz
  let bf' := bf.map (lineChartLinearEquiv j b z nz)
  let g := lineFibreRingEquiv (E:=E) j b z nz
  obtain ⟨u,assoc⟩ := fibre_trace_det_associated (E:=E) δ principal z
  let v := u.map g.toLinearEquiv
  have same : traceMatrix (Polynomial L) u=traceMatrix (Polynomial L) v := by
    have eq := trace_matrix_map_of_basis (RingHom.id (Polynomial L)) u v g.toRingHom
      (fun a=>g.commutes a) (fun i=>(Basis.map_apply u g.toLinearEquiv i).symm)
    apply Matrix.ext
    intro i l
    exact congrFun (congrFun eq i) l
  change Associated (traceMatrix (Polynomial L) bf').det (δ.eval (C z))
  exact (trace_basis_associated bf' v).trans ((congrArg Matrix.det same) ▸ assoc)
omit [FiniteDimensional ChartField E] in
private theorem subring_localization (j b:Bool) (z:L) (nz:z≠0)
    [Algebra (Polynomial L) (lineChartRing (E:=E) j b z)]
    (f : ChartMap (k:=L) b (lineChartRing (E:=E) j b z) (Axis E j z))
    (value : ∀ u,f u=u.val) : IsChartLocalization b f := by
  apply isChartLocalization_of_clearing b f (fun x y h=>Subtype.ext ((value x).symm.trans (h.trans (value y))))
  intro x
  let S := Submonoid.powers (Polynomial.X:(Polynomial L))
  let : Module (Polynomial L) (Axis E j z) := Module.compHom _ (chartEmbedding (k:=L) b).toRingHom
  let g := nativeMap E j z b
  let : IsLocalizedModule S g := native_localization E j z nz b
  obtain ⟨⟨u,w⟩,eq⟩ := IsLocalizedModule.surj S g x
  obtain ⟨n,hn⟩ := w.property
  refine ⟨n,⟨u.val,u.property⟩,?_⟩
  change (chartEmbedding b (w:(Polynomial L))) • x=u.val at eq
  rw [←hn,map_pow] at eq
  exact eq.trans (value _).symm
omit [FiniteDimensional ChartField E] in
theorem selected_line_trace_transition (j:Bool) (z:L) (nz:z≠0) {m:ℕ}
    (bf:Basis (Fin m) (Polynomial L) (chartImage E j z false))
    (bi:Basis (Fin m) (Polynomial L) (chartImage E j z true)) :
    let : Algebra (Polynomial L) (lineChartRing (E:=E) j false z) := lineChartAlgebra j false z nz
    let : Algebra (Polynomial L) (lineChartRing (E:=E) j true z) := lineChartAlgebra j true z nz
    let df := (traceMatrix (Polynomial L) (bf.map (lineChartLinearEquiv j false z nz))).det
    let di := (traceMatrix (Polynomial L) (bi.map (lineChartLinearEquiv j true z nz))).det
    LaurentPolynomial.invert di.toLaurent =
      (transition E j z nz bf bi).det^2*df.toLaurent := by
  let df := lineChartRing (E:=E) j false z
  let di := lineChartRing (E:=E) j true z
  let : Algebra (Polynomial L) df := lineChartAlgebra j false z nz
  let : Algebra (Polynomial L) di := lineChartAlgebra j true z nz
  let e := lineChartLinearEquiv (E:=E) j false z nz
  let r := lineChartLinearEquiv (E:=E) j true z nz
  let af := bf.map e
  let ai := bi.map r
  let ff : ChartMap (k:=L) false df (Axis E j z) :=
    (nativeMap E j z false).comp e.symm.toLinearMap
  let fi : ChartMap (k:=L) true di (Axis E j z) :=
    (nativeMap E j z true).comp r.symm.toLinearMap
  have of (u:df) : ff u=u.val := rfl
  have oi (u:di) : fi u=u.val := rfl
  let lf := subring_localization j false z nz ff of
  let li := subring_localization j true z nz fi oi
  have cmpf : localFreeBasis false af ff lf =
      localFreeBasis false bf (nativeMap E j z false) (native_localization E j z nz false) := by
    apply DFunLike.ext
    intro i
    rw [localFreeBasis_apply,localFreeBasis_apply]
    change (nativeMap E j z false) (e.symm (af i))=_
    rw [show af i=e (bf i) from Basis.map_apply bf e i,LinearEquiv.symm_apply_apply]
  have cmpi : localFreeBasis true ai fi li =
      localFreeBasis true bi (nativeMap E j z true) (native_localization E j z nz true) := by
    apply DFunLike.ext
    intro i
    rw [localFreeBasis_apply,localFreeBasis_apply]
    change (nativeMap E j z true) (r.symm (ai i))=_
    rw [show ai i=r (bi i) from Basis.map_apply bi r i,LinearEquiv.symm_apply_apply]
  have trans : freeTransition af ai ff fi lf li=transition E j z nz bf bi := by
    unfold transition freeTransition
    rw [cmpf,cmpi]
  have eq := free_trace_transition af ai ff fi lf li df.subtype di.subtype of oi
  rw [trans] at eq
  exact eq
private theorem trace_nonzero_over_actual_point {k U V : Type*} [Field k] [CommRing U]
    [CommRing V] [Algebra (Polynomial k) U] [Algebra k V] [IsReduced V] [FiniteDimensional k V]
    {m:ℕ} (p:ℕ) [CharP k p] (small:finrank k V<p) (x:k)
    (b:Basis (Fin m) (Polynomial k) U) (F:U→+*V) (onto:Function.Surjective F)
    (scalar:∀ r:(Polynomial k),F (algebraMap (Polynomial k) U r)=algebraMap k V (r.eval x))
    (kernel:∀ u:U,F u=0→algebraMap (Polynomial k) U (Polynomial.X-Polynomial.C x)∣u) :
    (traceMatrix (Polynomial k) b).det≠0 := by
  classical
  let basis (i:Fin m) := F (b i)
  have spans : ⊤≤Submodule.span k (Set.range basis) := by
    intro w _
    obtain ⟨u,rfl⟩ := onto w
    rw [←b.sum_repr u,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [Algebra.smul_def,map_mul,scalar,←Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have lin : LinearIndependent k basis := by
    apply Fintype.linearIndependent_iff.mpr
    intro w zero i
    let y : U := ∑ j,Polynomial.C (w j) • b j
    have hz : F y=0 := by
      unfold y
      rw [map_sum]
      apply Eq.trans _ zero
      apply Finset.sum_congr rfl
      intro l _
      rw [Algebra.smul_def,map_mul,scalar,←Algebra.smul_def]
      change (Polynomial.C (w l)).eval x • basis l=w l • basis l
      rw [eval_C]
    obtain ⟨v,clear⟩ := kernel y hz
    have y_eq : y=(Polynomial.X-Polynomial.C x) • v := by
      rwa [Algebra.smul_def]
    have repr := congrArg (fun t:U=>b.repr t i) y_eq
    dsimp only [y] at repr
    rw [b.repr_sum_self,b.repr.map_smul,Finsupp.smul_apply,smul_eq_mul] at repr
    have ev := congrArg (eval x) repr
    rw [eval_C,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] at ev
    exact ev
  let bc : Basis (Fin m) k V := Basis.mk lin spans
  have actual (i:Fin m) : F (b i)=bc i := by
    exact (congrFun (Basis.coe_mk lin spans) i).symm
  let spec := evalRingHom x
  have trace : (traceMatrix (Polynomial k) b).map spec=traceMatrix k bc :=
    trace_matrix_map_of_basis spec b bc F scalar actual
  have nd : (traceForm k V).Nondegenerate := by
    apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
    apply bot_unique
    intro v hv
    change v=0
    exact IsReduced.eq_zero _ ((TraceSpecialization.trace_radical p small v).mp hv)
  have mat : traceMatrix k bc=(traceForm k V).toMatrix bc := by
    apply Matrix.ext
    intro i l
    rw [traceMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
  intro zero
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bc).mp nd
  rw [←mat,←trace]
  change (spec.mapMatrix (traceMatrix (Polynomial k) b)).det=0
  rw [←RingHom.map_det,zero,map_zero]
section
attribute [local irreducible] Module.finrank
omit [FiniteDimensional ChartField E] in
theorem selected_line_trace_nonzero (j:Bool) (x z:L) (nx:x≠0) (nz:z≠0)
    [IsReduced (Crossing E x z)] [FiniteDimensional L (Crossing E x z)]
    {m:ℕ} (p:ℕ) [CharP L p] (small:finrank L (Crossing E x z)<p)
    (bf:Basis (Fin m) (Polynomial L) (chartImage E j (atCoord j x z) false)) :
    let : Algebra (Polynomial L) (lineChartRing (E:=E) j false (atCoord j x z)) :=
      lineChartAlgebra j false (atCoord j x z) (by cases j <;> assumption)
    (traceMatrix (Polynomial L) (bf.map (lineChartLinearEquiv j false (atCoord j x z) (by cases j <;> assumption)))).det≠0 := by
  let c := atCoord j x z
  have nc : c≠0 := by cases j <;> assumption
  let V := Crossing E x z
  let U := lineChartRing (E:=E) j false c
  let : Algebra (Polynomial L) U := lineChartAlgebra j false c nc
  let chart := lineChartLinearEquiv (E:=E) j false c nc
  let b := bf.map chart
  let F : U→+*V := (Lower6960.RetainedSurfaceClass.nodeRing E j x z).toRingHom.comp U.subtype
  have scalar (r:(Polynomial L)) : F (algebraMap (Polynomial L) U r)=algebraMap L V (r.eval (atCoord (!j) x z)) :=
    Lower6960.RetainedSurfaceClass.point_polynomial E j x z r
  have onto : Function.Surjective F := by
    intro w
    obtain ⟨u,hu⟩ := onto_at_node E j x z nx nz w
    refine ⟨chart u,?_⟩
    change Lower6960.RetainedSurfaceClass.nodeRing E j x z u.val=w
    rw [Lower6960.RetainedSurfaceClass.eval_subtype]
    exact hu
  have kernel (u:U) (hu:F u=0) :
      algebraMap (Polynomial L) U (Polynomial.X-Polynomial.C (atCoord (!j) x z))∣u :=
    Lower6960.RetainedSurfaceClass.vanishing_divides E j x z nx nz u hu
  exact trace_nonzero_over_actual_point (k:=L) (U:=U) (V:=V) p small
    (atCoord (!j) x z) b F onto scalar kernel
end
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedLineTrace
section Merged_R6960CollisionMarkedMeasuredSum
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass RetainedRestrictionTorus LineEuler CollisionTame
open Polynomial LaurentPolynomial Module Algebra Matrix Finset
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial Matrix
private theorem laurent_nat_coeff {k:Type} [CommRing k] (P:(Polynomial k)) (n:ℕ) :
    P.toLaurent.coeff (n:ℤ)=P.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _
theorem plane_overlap_height_le {k:Type} [Field k] (A B:(Polynomial (Polynomial k))) (an:A≠0)
    (u:k) (un:u≠0) (m:ℤ)
    (glue : A.toLaurent=LaurentPolynomial.C (Polynomial.C u)*T m*invert B.toLaurent) :
    CurvatureSquares.height B≤CurvatureSquares.height A := by
  obtain ⟨_,bd⟩ := plane_overlap_degree_caps A B an u un m glue
  have cdeg (n:ℕ) : (B.coeff n).natDegree≤CurvatureSquares.height A := by
    by_cases h : (n:ℤ)≤m
    · let j := (m-(n:ℤ)).toNat
      have js : (j:ℤ)=m-(n:ℤ) := Int.toNat_of_nonneg (sub_nonneg.mpr h)
      have r := congrArg (fun P:LaurentPolynomial (Polynomial k)=>P.coeff (j:ℤ)) glue
      rw [laurent_nat_coeff,←single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff ((j:ℤ)-m) (by intro v _; omega),
        invert_apply,show -((j:ℤ)-m)=(n:ℤ) by omega,laurent_nat_coeff] at r
      have eq := congrArg Polynomial.natDegree r
      rw [natDegree_C_mul_of_isUnit (IsUnit.mk0 u un)] at eq
      exact eq ▸ CurvatureSquares.coeff_height A j
    · have s : B.natDegree<n := by omega
      rw [coeff_eq_zero_of_natDegree_lt s,natDegree_zero]
      exact Nat.zero_le _
  change (Bivariate.swap B).natDegree≤CurvatureSquares.height A
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n high
  apply Polynomial.ext
  intro i
  rw [CurvatureSquares.coeff_swap,coeff_eq_zero_of_natDegree_lt ((cdeg i).trans_lt high),coeff_zero]
variable {E:Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
  [Algebra.IsSeparable ChartField E]
local instance measuredCrossRing (x z:L) : CommRing (Crossing E x z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E false x⊔axisIdeal E true z)
theorem line_principal_discriminant (j b:Bool) :
    ∃ δ:Plane L, δ≠0 ∧ lineDiscriminant (E:=E) j b=Ideal.span {δ} := by
  let A := Plane L
  let F := FractionRing A
  let : Algebra A E := linePlaneAlgebra j b
  let : Algebra F E := lineFractionAlgebra j b
  let : SMul A F := (inferInstance : Algebra A F).toSMul
  let : IsScalarTower A F E := linePlaneTower j b
  let : FiniteDimensional F E := Module.Finite.of_basis
    (lineFractionBasis (E:=E) j b (Module.finBasis ChartField E)).val
  let : Algebra.IsSeparable F E := lineFraction_separable j b
  have hn := normalizationDiscriminant_ne_bot (A:=A) (E:=E) (F:=F)
  obtain ⟨δ,hδ⟩ := plane_discriminant_principal (k:=L) (E:=E)
  refine ⟨δ,?_,hδ⟩
  intro zero
  apply hn
  rw [hδ,zero]
  change Ideal.span ({0}:Set A)=⊥
  exact Ideal.span_singleton_zero
theorem original_line_degree_cap (j:Bool) (x z:L) (nx:x≠0) (nz:z≠0)
    [IsReduced (Crossing E x z)] [FiniteDimensional L (Crossing E x z)]
    (p:ℕ) [CharP L p] (small:finrank L (Crossing E x z)<p) {n:ℕ}
    (bf:Basis (Fin n) (Polynomial L) (chartImage E j (atCoord j x z) false))
    (bi:Basis (Fin n) (Polynomial L) (chartImage E j (atCoord j x z) true))
    (s:ℕ) (measure:(transition E j (atCoord j x z) (by cases j <;> assumption) bf bi).det.degree=
      ((-(s:ℤ):ℤ):WithBot ℤ))
    (δf δi:Plane L) (nf:δf≠0)
    (df:lineDiscriminant (E:=E) j false=Ideal.span {δf})
    (di:lineDiscriminant (E:=E) j true=Ideal.span {δi}) :
    (CurvatureSquares.height δf≤2*s ∧ CurvatureSquares.height δi≤2*s) ∧
    ∃ u:L,u≠0 ∧ (Bivariate.swap δf).toLaurent=
      LaurentPolynomial.C (Polynomial.C u)*T (2*(s:ℤ))*invert (Bivariate.swap δi).toLaurent := by
  let c := atCoord j x z
  have nc : c≠0 := by cases j <;> assumption
  let : Algebra (Polynomial L) (lineChartRing (E:=E) j false c) := lineChartAlgebra j false c nc
  let : Algebra (Polynomial L) (lineChartRing (E:=E) j true c) := lineChartAlgebra j true c nc
  let f := (traceMatrix (Polynomial L) (bf.map (lineChartLinearEquiv (E:=E) j false c nc))).det
  let i := (traceMatrix (Polynomial L) (bi.map (lineChartLinearEquiv (E:=E) j true c nc))).det
  let A := Bivariate.swap δf
  let B := Bivariate.swap δi
  have an : A≠0 := (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nf
  have af' : Associated f (δf.eval (Polynomial.C c)) :=
    selected_line_trace_associated j false c nc bf δf (by intro _; exact df)
  have ai' : Associated i (δi.eval (Polynomial.C c)) :=
    selected_line_trace_associated j true c nc bi δi (by intro _; exact di)
  have hswap (δ:Plane L) : δ.eval (Polynomial.C c)=(Bivariate.swap δ).map (evalRingHom c) := by
    simpa only [Bivariate.swap_swap_apply] using RetainedCompression.eval_swap (Bivariate.swap δ) c
  have af : Associated f (A.map (evalRingHom c)) := hswap δf ▸ af'
  have ai : Associated i (B.map (evalRingHom c)) := hswap δi ▸ ai'
  have fn : f≠0 := selected_line_trace_nonzero j x z nx nz p small bf
  have good : A.map (evalRingHom c)≠0 := fun z=>fn (zero_dvd_iff.mp (z ▸ af.dvd'))
  obtain ⟨u,m,un,glue⟩ := line_overlap_unit j δf δi df di
  let G := (transition E j c nc bf bi).det
  have unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mp
    (freeTransition_unit bf bi (nativeMap E j c false) (nativeMap E j c true)
      (native_localization E j c nc false) (native_localization E j c nc true))
  have trace : invert i.toLaurent=G^2*f.toLaurent := selected_line_trace_transition j c nc bf bi
  have caps := plane_degree_from_line_transition A B an u un m glue c good f i af ai G unit trace s measure
  obtain ⟨d,dd,eq⟩ := overlap_transition_exponent A B u un m glue (evalRingHom c)
    good f i af ai G unit trace
  have de := WithBot.coe_injective (dd.symm.trans measure)
  have mx : m=2*(s:ℤ) := by omega
  exact ⟨caps,u,un,mx ▸ glue⟩
theorem actual_measured_discriminants (x z:L) (nx:x≠0) (nz:z≠0)
    [IsReduced (Crossing E x z)] [FiniteDimensional L (Crossing E x z)]
    (p:ℕ) [CharP L p] (small:finrank L (Crossing E x z)<p)
    {m n:ℕ} (xf:Basis (Fin m) (Polynomial L) (chartImage E false x false))
    (xi:Basis (Fin m) (Polynomial L) (chartImage E false x true))
    (zf:Basis (Fin n) (Polynomial L) (chartImage E true z false))
    (zi:Basis (Fin n) (Polynomial L) (chartImage E true z true))
    (s t:ℕ)
    (ds:(transition E true z nz zf zi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ))
    (dt:(transition E false x nx xf xi).det.degree=((-(t:ℤ):ℤ):WithBot ℤ)) :
    ∃ δf δi:Plane L, δf≠0 ∧ δi≠0 ∧
      axisDiscriminant (E:=E) false=Ideal.span {δf} ∧
      axisDiscriminant (E:=E) true=Ideal.span {δi} ∧
      CurvatureSquares.height δf≤2*s ∧ δf.natDegree≤2*t ∧
      ((Bivariate.swap δi).trailingCoeff).natDegree≤2*t := by
  classical
  obtain ⟨δf,nf,df⟩ := line_principal_discriminant (E:=E) true false
  obtain ⟨δi,ni,di⟩ := line_principal_discriminant (E:=E) true true
  obtain ⟨δt,_,dti⟩ := line_principal_discriminant (E:=E) false true
  have swap : lineDiscriminant (E:=E) false false=Ideal.span {Bivariate.swap δf} := by
    rw [←line_discriminant_swap,df,Ideal.map_span,Set.image_singleton]
    rfl
  have xcap := (original_line_degree_cap true x z nx nz p small zf zi s ds δf δi nf df di).1.1
  have nzswap : Bivariate.swap δf≠0 :=
    (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nf
  have zcap := (original_line_degree_cap false x z nx nz p small xf xi t dt _ δt nzswap swap dti).1.1
  change (Bivariate.swap (Bivariate.swap δf)).natDegree≤2*t at zcap
  rw [Bivariate.swap_swap_apply] at zcap
  obtain ⟨u,l,un,glue⟩ := line_overlap_unit true δf δi df di
  have zi_le := plane_overlap_height_le _ _ nzswap u un l glue
  change (Bivariate.swap (Bivariate.swap δi)).natDegree≤(Bivariate.swap (Bivariate.swap δf)).natDegree at zi_le
  rw [Bivariate.swap_swap_apply,Bivariate.swap_swap_apply] at zi_le
  have cap := (boundary_seed_polynomial δi ni).2.1
  exact ⟨δf,δi,nf,ni,(line_discriminant_axis false).symm.trans df,
    (line_discriminant_axis true).symm.trans di,xcap,zcap,(cap.trans zi_le).trans zcap⟩
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedMeasuredSum
section Merged_R6960CollisionMarkedGenericMeasure
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler CollisionTame
open LaurentPolynomial Polynomial Module Matrix
open scoped Polynomial Lower6960.RetainedSurfaceClass Matrix
variable {E:Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
  [Algebra.IsSeparable ChartField E]
local instance genericMeasureNodeRing (x z:L) : CommRing (Crossing E x z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E false x⊔axisIdeal E true z)
theorem generic_measure_eq_native (j:Bool) (x z:L) (nx:x≠0) (nz:z≠0)
    [IsReduced (Crossing E x z)] [FiniteDimensional L (Crossing E x z)]
    (p:ℕ) [CharP L p] (small:finrank L (Crossing E x z)<p) {n:ℕ}
    (bf:Basis (Fin n) (Polynomial L) (chartImage E j (atCoord j x z) false))
    (bi:Basis (Fin n) (Polynomial L) (chartImage E j (atCoord j x z) true))
    (s:ℕ) (measure:(transition E j (atCoord j x z) (by cases j <;> assumption) bf bi).det.degree=
      ((-(s:ℤ):ℤ):WithBot ℤ)) :
    let : Algebra (Laurent (GenericCoefficients L)) E := genericLineAlgebra j
    ∃ (f : Basis (Fin (finrank ChartField E)) (GenericLine L)
        (chartOrder (k:=GenericCoefficients L) (E:=E) false))
      (i : Basis (Fin (finrank ChartField E)) (GenericLine L)
        (chartOrder (k:=GenericCoefficients L) (E:=E) true)),
      (normalizedTransition f i).det.degree=((-(s:ℤ):ℤ):WithBot ℤ) := by
  let : Algebra (Laurent (GenericCoefficients L)) E := genericLineAlgebra j
  obtain ⟨δf,nf,pf⟩ := line_principal_discriminant (E:=E) j false
  obtain ⟨δi,_,pi⟩ := line_principal_discriminant (E:=E) j true
  obtain ⟨_,u,un,glue⟩ := original_line_degree_cap j x z nx nz p small bf bi s measure δf δi nf pf pi
  obtain ⟨f⟩ := generic_line_basis (E:=E) j false
  obtain ⟨i⟩ := generic_line_basis (E:=E) j true
  let R := GenericLine L
  let K := GenericCoefficients L
  let A := Bivariate.swap δf
  let B := Bivariate.swap δi
  let spec := algebraMap (Polynomial L) K
  have an : A≠0 := (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nf
  have nonzero : A.map spec≠0 :=
    (map_ne_zero_iff (Polynomial.mapRingHom spec)
      (Polynomial.map_injective _ (IsFractionRing.injective _ _))).mpr an
  have af := generic_line_trace_associated j false δf pf f
  have ai := generic_line_trace_associated j true δi pi i
  let G := (normalizedTransition f i).det
  have unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mp (normalizedTransition_unit f i)
  have trace := normalized_trace_transition f i
  obtain ⟨d,dd,eq⟩ := overlap_transition_exponent A B u un (2*(s:ℤ)) glue
    spec nonzero _ _ af ai G unit trace
  have de : d=-(s:ℤ) := by omega
  exact ⟨f,i,de ▸ dd⟩
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedGenericMeasure
end Merged_R6960CollisionMarkedGenericMeasure
section Merged_R6960HornerScalar
section Merged_R6960HornerIntegral
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.Horner
noncomputable section
open Polynomial
open scoped Polynomial BigOperators
variable {A E : Type*} [CommRing A] [Field E]
def hornerPolynomial (p : (Polynomial A)) (d : ℕ) : (Polynomial A) := Polynomial.X * (p /ₘ (Polynomial.X ^ d))
def horner (ι : A →+* E) (p : (Polynomial A)) (d : ℕ) (y : E) : E :=
  (hornerPolynomial p d).eval₂ ι y
theorem horner_eq (ι : A →+* E) (p : (Polynomial A)) (d : ℕ) (y : E) :
    horner ι p d y=y*(p /ₘ (Polynomial.X ^ d)).eval₂ ι y := by
  rw [horner,hornerPolynomial,eval₂_mul,eval₂_X]
private theorem remainder_degree [Nontrivial A] (p : (Polynomial A)) {d : ℕ} (pos : 0<d) :
    (p %ₘ (Polynomial.X ^ d)).natDegree<d := by
  have nz : (Polynomial.X : (Polynomial A))^d≠1 := by
    intro h
    have deg := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_one] at deg
    omega
  simpa only [natDegree_X_pow] using natDegree_modByMonic_lt p (monic_X_pow d) nz
private theorem backward_eval (ι : A →+* E) (p : (Polynomial A)) {d : ℕ} (pos : 0<d) (y : E)
    (yn : y≠0) (root : p.eval₂ ι y=0) :
    horner ι p d y=-((p %ₘ (Polynomial.X ^ d)).reflect (d-1)).eval₂ ι y⁻¹ := by
  let : Nontrivial A := ι.domain_nontrivial
  let r := p %ₘ (Polynomial.X ^ d)
  let q := p /ₘ (Polynomial.X ^ d)
  have qr : r.eval₂ ι y + y^d*q.eval₂ ι y=0 := by
    have h := congrArg (fun f : (Polynomial A)=>f.eval₂ ι y) (modByMonic_add_div p (Polynomial.X ^ d))
    rw [eval₂_add,eval₂_mul,eval₂_X_pow,root] at h
    exact h
  let : Invertible y := invertibleOfNonzero yn
  have rd : r.natDegree≤d-1 := by
    change (p %ₘ (Polynomial.X ^ d)).natDegree≤d-1
    have lt := remainder_degree p pos
    omega
  have ref := eval₂_reflect_mul_pow ι y (d-1) r rd
  rw [invOf_eq_inv] at ref
  have split : y^d=y^(d-1)*y := by
    rw [←pow_succ,Nat.sub_add_cancel pos]
  apply mul_right_cancel₀ (pow_ne_zero (d-1) yn)
  calc
    horner ι p d y*y^(d-1)=y^d*q.eval₂ ι y := by
      rw [horner_eq,split]
      change y*q.eval₂ ι y*y^(d-1)=_
      ring
    _ = -r.eval₂ ι y := by linear_combination qr
    _ = -((r.reflect (d-1)).eval₂ ι y⁻¹)*y^(d-1) := by rw [neg_mul,ref]
private theorem eval_in_valuation (V : ValuationSubring E) (ι : A →+* E)
    (coeffs : ∀ a,ι a∈V) {y : E} (hy : y∈V) (p : (Polynomial A)) : p.eval₂ ι y∈V := by
  rw [eval₂_eq_sum]
  exact V.toSubring.sum_mem fun i _=>V.toSubring.mul_mem (coeffs (p.coeff i)) (V.toSubring.pow_mem hy i)
theorem horner_integral [Algebra A E] (p : (Polynomial A)) {d : ℕ} (pos : 0<d) (y : E)
    (root : p.eval₂ (algebraMap A E) y=0) :
    IsIntegral A (horner (algebraMap A E) p d y) := by
  change horner (algebraMap A E) p d y∈(integralClosure A E).toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R:=(integralClosure A E).toSubring),Subring.mem_iInf]
  rintro ⟨V,contains⟩
  have coeffs (a : A) : algebraMap A E a∈V := contains (show IsIntegral A (algebraMap A E a) from isIntegral_algebraMap)
  by_cases yn : y=0
  · simp only [horner_eq,yn,zero_mul]
    exact V.zero_mem
  rcases V.mem_or_inv_mem y with hy|hy
  · exact eval_in_valuation V (algebraMap A E) coeffs hy _
  · rw [backward_eval (algebraMap A E) p pos y yn root]
    exact V.toSubring.neg_mem (eval_in_valuation V (algebraMap A E) coeffs hy _)
theorem coeff_tail [Nontrivial A] (p : (Polynomial A)) {d : ℕ} (pos : 0<d) (j : ℕ) :
    (p /ₘ (Polynomial.X ^ d)).coeff j=p.coeff (d+j) := by
  have rzero : (p %ₘ (Polynomial.X ^ d)).coeff (d+j)=0 :=
    coeff_eq_zero_of_natDegree_lt ((remainder_degree p pos).trans_le (Nat.le_add_right _ _))
  have eq := congrArg (fun f : (Polynomial A)=>f.coeff (d+j)) (modByMonic_add_div p (Polynomial.X ^ d))
  rw [coeff_add,rzero,zero_add,Nat.add_comm d j,coeff_X_pow_mul] at eq
  simpa only [Nat.add_comm j d] using eq
end
end Lower6960.Horner
end Merged_R6960HornerIntegral
section Merged_R6960HornerScalar
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.Horner
noncomputable section
open Polynomial
open scoped Polynomial BigOperators
section TwoCharts
variable {k E : Type*} [Field k] [Field E] [Algebra (RatFunc k) E]
def IntegralOver (ι : (Polynomial k) →+* E) (u : E) : Prop := @IsIntegral (Polynomial k) E _ _ ι.toAlgebra u
abbrev finiteScalar : (Polynomial k) →+* E := (algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k))
abbrev infinityScalar : (Polynomial k) →+* E := (algebraMap (RatFunc k) E).comp (MonicChart.AtInfinity k)
private theorem horner_map_scale {A F : Type*} [CommRing A] [Nontrivial A] [CommRing F]
    (p q : (Polynomial A)) (j qj : A→+* F) (s : F)
    (scale : ∀ n,qj (q.coeff n)=s*j (p.coeff n)) {d : ℕ} (pos : 0<d) :
    (hornerPolynomial q d).map qj=C s*(hornerPolynomial p d).map j := by
  apply Polynomial.ext
  intro n
  cases n with
  | zero => simp only [coeff_C_mul,coeff_map,hornerPolynomial,coeff_X_mul_zero,map_zero,mul_zero]
  | succ n =>
    simp only [coeff_C_mul,coeff_map,hornerPolynomial,coeff_X_mul,coeff_tail _ pos]
    exact scale (d+n)
private theorem eval_scalar {A F : Type*} [CommRing A] [CommRing F] [Algebra F E]
    (p : (Polynomial A)) (j : A→+* F) (y : E) :
    aeval y (p.map j)=p.eval₂ ((algebraMap F E).comp j) y := by
  rw [aeval_def,eval₂_map]
theorem scalar_horner_charts (p : (Polynomial (Polynomial k))) (v : ℕ)
    (width : ∀ j,(p.coeff j).natDegree≤v) {d : ℕ} (pos : 0<d) (y : E)
    (root : aeval y (p.map (algebraMap (Polynomial k) (RatFunc k)))=0) :
    IntegralOver (finiteScalar (k:=k) (E:=E)) (horner finiteScalar p d y) ∧
    IntegralOver (infinityScalar (k:=k) (E:=E))
      ((algebraMap (RatFunc k) E (RatFunc.X⁻¹))^v*horner finiteScalar p d y) := by
  let j := algebraMap (Polynomial k) (RatFunc k)
  let j' := MonicChart.AtInfinity k
  let s : RatFunc k := (RatFunc.X⁻¹)^v
  let q := MonicChart.weightedInfinity p v 0
  have scale (n : ℕ) : j' (q.coeff n)=s*j (p.coeff n) := by
    unfold q
    rw [MonicChart.coeff_weightedInfinity,zero_mul,Nat.sub_zero,MonicChart.reverse_atInfinity _ _ (width n)]
    exact mul_comm _ _
  have mapQ : q.map j'=C s*p.map j := by
    ext n
    rw [coeff_map,coeff_C_mul,coeff_map,scale]
  have qroot : q.eval₂ (infinityScalar (k:=k) (E:=E)) y=0 := by
    rw [←eval_scalar q j',mapQ,map_mul,root,mul_zero]
  have relation : horner infinityScalar q d y=(algebraMap (RatFunc k) E s)*horner finiteScalar p d y := by
    rw [horner,horner,←eval_scalar _ j',←eval_scalar _ j,
      horner_map_scale p q j j' s scale pos,map_mul,aeval_C]
  refine ⟨?_,?_⟩
  · let : Algebra (Polynomial k) E := (finiteScalar (k:=k) (E:=E)).toAlgebra
    exact horner_integral p pos y (by rw [eval_scalar p j] at root; exact root)
  · let : Algebra (Polynomial k) E := (infinityScalar (k:=k) (E:=E)).toAlgebra
    rw [show (algebraMap (RatFunc k) E (RatFunc.X⁻¹))^v=algebraMap (RatFunc k) E s from (map_pow _ _ _).symm,
      ←relation]
    exact horner_integral q pos y qroot
end TwoCharts
section Independence
variable {A F E : Type*} [CommRing A] [Nontrivial A] [Field F] [Field E] [Algebra F E]
def sectionPoly (p : (Polynomial A)) (i : Fin p.natDegree) : (Polynomial A) :=
  if i.val=0 then 1 else hornerPolynomial p (p.natDegree-i.val+1)
private theorem sectionPoly_degree (p : (Polynomial A)) (i : Fin p.natDegree) :
    (sectionPoly p i).natDegree=i.val ∧ sectionPoly p i≠0 := by
  by_cases zero : i.val=0
  · simp [sectionPoly,zero]
  have ne : p≠0 := by
    intro h
    have small := i.isLt
    have hz : p.natDegree=0 := (congrArg natDegree h).trans natDegree_zero
    omega
  let d := p.natDegree-i.val+1
  have pos : 0<d := by change 0<_+1; omega
  have form : sectionPoly p i=hornerPolynomial p d := by simp only [sectionPoly,zero,ite_false,d]
  have lead : (sectionPoly p i).coeff i.val≠0 := by
    obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero zero
    rw [form,hornerPolynomial,eq,coeff_X_mul,coeff_tail _ pos]
    have sum : d+j=p.natDegree := by
      change p.natDegree-i.val+1+j=p.natDegree
      have hi := i.isLt
      omega
    rw [sum,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ne
  refine ⟨le_antisymm ?_ (le_natDegree_of_ne_zero lead),?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n nbig
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [form,hornerPolynomial,coeff_X_mul,coeff_tail _ pos]
    apply coeff_eq_zero_of_natDegree_lt
    have hi := i.isLt
    change p.natDegree<p.natDegree-i.val+1+j
    omega
  · exact fun eq=>lead (by rw [eq,coeff_zero])
theorem sections_independent (ι : A→+* F) (inj : Function.Injective ι) (p : (Polynomial A))
    (y : E) (degree : (minpoly F y).natDegree=p.natDegree) :
    LinearIndependent F (fun i : Fin p.natDegree=>aeval y ((sectionPoly p i).map ι)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g zero i
  by_contra ni
  let Q := ∑ j, g j • (sectionPoly p j).map ι
  have qeval : aeval y Q=0 := by simpa only [Q,map_sum,map_smul] using zero
  have epos : 0<p.natDegree := i.isLt.pos
  have mapdegree (j : Fin p.natDegree) : ((sectionPoly p j).map ι).natDegree=j.val := by
    rw [natDegree_map_eq_of_injective inj,(sectionPoly_degree p j).1]
  have qb : Q.natDegree≤p.natDegree-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_smul_le _ _).trans (by rw [mapdegree]; have hj := j.isLt; omega)
  have qzero : Q=0 := by
    by_contra nq
    have dq := natDegree_le_of_dvd (minpoly.dvd F y qeval) nq
    omega
  let S := Finset.univ.filter fun j : Fin p.natDegree=>g j≠0
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ni⟩⟩
  let m := S.max' hS
  have hm : m∈S := Finset.max'_mem _ _
  have cm : g m≠0 := (Finset.mem_filter.mp hm).2
  have lead : (((sectionPoly p m).map ι).coeff m.val)≠0 := by
    rw [←mapdegree m,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ((Polynomial.map_ne_zero_iff inj).mpr (sectionPoly_degree p m).2)
  have bad := congrArg (fun f : (Polynomial F)=>f.coeff m.val) qzero
  unfold Q at bad
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single m,Polynomial.coeff_smul,smul_eq_mul,coeff_zero] at bad
  · exact (mul_ne_zero cm lead) bad
  · intro j _ jm
    by_cases h : g j=0
    · rw [h,zero_smul,coeff_zero]
    · have jle : j≤m := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have jlt : j.val<m.val := lt_of_le_of_ne jle (Fin.val_injective.ne jm)
      rw [Polynomial.coeff_smul,coeff_eq_zero_of_natDegree_lt (mapdegree j |>.trans_lt jlt),smul_zero]
  · simp
end Independence
end
end Lower6960.Horner
end Merged_R6960HornerScalar
end Merged_R6960HornerScalar
section Merged_R6960HornerNative
section Merged_R6960HornerDeterminant
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.Horner
noncomputable section
open Polynomial LaurentPolynomial
open LineEuler (Laurent infinityEmbedding)
open scoped Polynomial BigOperators
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
private theorem prod_T (s : Finset ι) (n : ι→ℤ) :
    (∏ i∈s,(T (n i):Laurent k))=T (∑ i∈s,n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,T_add]
private theorem coeff_C_product (c : k) (p : Laurent k) (i : ℤ) :
    (LaurentPolynomial.C c*p).coeff i=c*p.coeff i := by
  rw [←single_eq_C,AddMonoidAlgebra.coeff_single_zero_mul]
theorem determinant_budget (G : Matrix ι ι (Laurent k)) (unit : IsUnit G)
    (P Q : Matrix ι ι (Polynomial k)) (width : ι→ℕ) (independent : P.det≠0)
    (join : P.map (Polynomial.toLaurent (R:=k)) = G * (Q.map (infinityEmbedding (k:=k))) *
      Matrix.diagonal (fun i=>T (R:=k) (width i : ℤ))) :
    ∃ d : ℤ, G.det.degree=(d:WithBot ℤ) ∧ -d≤∑ i,(width i : ℤ) := by
  let D : ℤ := ∑ i,(width i : ℤ)
  obtain ⟨c,d,cn,dc⟩ := LineEuler.unit_monomial G.det ((Matrix.isUnit_iff_isUnit_det G).mp unit)
  have lhs : (P.map (Polynomial.toLaurent (R:=k))).det=P.det.toLaurent :=
    (RingHom.map_det (Polynomial.toLaurent (R:=k)) P).symm
  have rhs : (Q.map (infinityEmbedding (k:=k))).det=infinityEmbedding Q.det :=
    ((infinityEmbedding (k:=k)).toRingHom.map_det Q).symm
  have det := congrArg Matrix.det join
  rw [lhs,Matrix.det_mul,Matrix.det_mul,rhs,Matrix.det_diagonal,prod_T,dc] at det
  have eq : P.det.toLaurent=LaurentPolynomial.C c*(T (d+D)*infinityEmbedding Q.det) := calc
    _ = (LaurentPolynomial.C c*T d)*infinityEmbedding Q.det*T D := det
    _ = _ := by rw [T_add]; ring
  let n : ℤ := P.det.natDegree
  have coeff : P.det.toLaurent.coeff n≠0 := Finsupp.mem_support_iff.mp (by
    rw [support_coeff_toLaurent]
    exact Finset.mem_map.mpr ⟨_,natDegree_mem_support_of_nonzero independent,rfl⟩)
  have bounded : infinityEmbedding Q.det∈AddMonoidAlgebra.supported k k (Set.Iic (0:ℤ)) := by
    change infinityEmbedding Q.det∈AddMonoidAlgebra.supported k k (Set.Iic ((0:ℕ):ℤ))
    rw [←LineEuler.range_shiftPolynomial 0]
    exact ⟨Q.det,by rw [LineEuler.shiftPolynomial_apply,Nat.cast_zero,T_zero,one_mul]⟩
  refine ⟨d,by rw [dc,degree_C_mul_T _ _ cn],?_⟩
  change -d≤D
  by_contra bad
  have near : ¬n-(d+D)∈Set.Iic (0:ℤ) := by
    change ¬n-(d+D)≤0
    have nn : 0≤n := Int.natCast_nonneg _
    omega
  have outside := AddMonoidAlgebra.mem_supported'.mp bounded _ near
  rw [eq,coeff_C_product,LineEuler.coeff_shift,outside,mul_zero] at coeff
  exact coeff rfl
end
end Lower6960.Horner
end Merged_R6960HornerDeterminant
section Merged_R6960HornerNative
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.Horner
noncomputable section
open Polynomial LaurentPolynomial Module
open LineEuler
open scoped Polynomial BigOperators Matrix
variable {k : Type*} [Field k]
def rationalLaurent : Laurent k →+* RatFunc k :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
@[simp] theorem rationalLaurent_T (n : ℕ) :
    rationalLaurent (T (n:ℤ) : Laurent k)=(RatFunc.X:RatFunc k)^n :=
  LaurentPolynomial.eval₂_T_n _ _ n
theorem rationalLaurent_finite :
    (rationalLaurent (k:=k)).comp (chartEmbedding false).toRingHom=algebraMap (Polynomial k) (RatFunc k) := by
  apply RingHom.ext
  intro p
  change rationalLaurent p.toLaurent=algebraMap (Polynomial k) (RatFunc k) p
  rw [rationalLaurent,LaurentPolynomial.eval₂_toLaurent]
  exact RatFunc.aeval_X_left_eq_algebraMap p
theorem rationalLaurent_infinity :
    (rationalLaurent (k:=k)).comp (chartEmbedding true).toRingHom=MonicChart.AtInfinity k := by
  apply Polynomial.ringHom_ext
  · intro c
    change rationalLaurent (infinityEmbedding (Polynomial.C c))=MonicChart.AtInfinity k (Polynomial.C c)
    rw [infinityEmbedding_apply,Polynomial.toLaurent_C,invert_C,rationalLaurent,LaurentPolynomial.eval₂_C]
    exact (Polynomial.aeval_C _ _).symm
  · change rationalLaurent (infinityEmbedding (Polynomial.X : (Polynomial k)))=MonicChart.AtInfinity k (Polynomial.X : (Polynomial k))
    rw [infinityEmbedding_apply,Polynomial.toLaurent_X,invert_T]
    have neg := LaurentPolynomial.eval₂_T_neg_n (RatFunc.C : k→+*RatFunc k)
      (Units.mk0 (RatFunc.X:RatFunc k) RatFunc.X_ne_zero) 1
    have atNeg : rationalLaurent (T (R:=k) (-1))=(RatFunc.X:RatFunc k)⁻¹ := by
      simpa only [rationalLaurent, Int.natCast_one, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] using neg
    rw [atNeg]
    exact (Polynomial.aeval_X _).symm
variable {E : Type*} [Field E] [Algebra (RatFunc k) E]
scoped instance rationalLaurentAlgebra : Algebra (Laurent k) E :=
  ((algebraMap (RatFunc k) E).comp rationalLaurent).toAlgebra
private theorem chart_finite_eq (q : (Polynomial k)) :
    algebraMap (Laurent k) E (chartEmbedding false q)=finiteScalar q :=
  congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun rationalLaurent_finite q)
private theorem chart_infinity_eq (q : (Polynomial k)) :
    algebraMap (Laurent k) E (chartEmbedding true q)=infinityScalar q :=
  congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun rationalLaurent_infinity q)
theorem finite_chart_algebra :
    ((algebraMap (Laurent k) E).comp (chartEmbedding false).toRingHom).toAlgebra =
      (finiteScalar (k:=k) (E:=E)).toAlgebra :=
  congrArg RingHom.toAlgebra (RingHom.ext chart_finite_eq)
private theorem infinity_chart_algebra :
    ((algebraMap (Laurent k) E).comp (chartEmbedding true).toRingHom).toAlgebra =
      (infinityScalar (k:=k) (E:=E)).toAlgebra :=
  congrArg RingHom.toAlgebra (RingHom.ext chart_infinity_eq)
private theorem sectionDet_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (x : ι→chartOrder (k:=k) (E:=E) false)
    (independent : LinearIndependent (RatFunc k) (fun i=>(x i:E))) : (chartMatrix bf x).det≠0 := by
  let j := algebraMap (Polynomial k) (RatFunc k)
  let P := chartMatrix bf x
  let M := P.map j
  let B := Pi.basisFun (RatFunc k) ι
  let synth := B.constr (RatFunc k) (fun i=>(bf i:E))
  let sections := B.constr (RatFunc k) (fun i=>(x i:E))
  let A := (chartOrder (k:=k) (E:=E) false)
  let : Algebra (Polynomial k) E := ((algebraMap (Laurent k) E).comp (chartEmbedding false).toRingHom).toAlgebra
  have expansion (i : ι) : (∑ u, j (P u i) • (bf u:E))=(x i:E) := by
    have eq := bf.equivFun.symm_apply_apply (x i)
    rw [Basis.equivFun_symm_apply,Basis.equivFun_apply] at eq
    have mapEq := congrArg (A.val.toRingHom) eq
    rw [map_sum] at mapEq
    refine (Finset.sum_congr rfl fun u _=>?_).trans mapEq
    change j (P u i) • (bf u:E)=(↑(bf.repr (x i) u • bf u):E)
    rw [Algebra.smul_def,Algebra.smul_def]
    change finiteScalar (bf.repr (x i) u)*(bf u:E)=
      algebraMap (Laurent k) E (chartEmbedding false (bf.repr (x i) u))*(bf u:E)
    rw [chart_finite_eq]
  have composition : synth.comp (Matrix.toLin' M)=sections := by
    apply B.ext
    intro i
    change synth (Matrix.toLin' M (B i))=sections (B i)
    rw [show B i=Pi.single i 1 from Pi.basisFun_apply _ _ i,Matrix.toLin'_apply,Matrix.mulVec_single_one]
    rw [show Pi.single i (1:RatFunc k)=B i from (Pi.basisFun_apply _ _ i).symm]
    change B.constr (RatFunc k) (fun j=>(bf j:E)) (M.col i)=_
    rw [Basis.constr_basis,Basis.constr_apply_fintype]
    exact expansion i
  have inv : Function.Injective (Matrix.toLin' M) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h := congrArg synth hv
    rw [map_zero,←LinearMap.comp_apply,composition] at h
    change B.constr (RatFunc k) (fun i=>(x i:E)) v=0 at h
    rw [Basis.constr_apply_fintype] at h
    have sum : (∑ i,v i • (x i:E))=0 := h
    exact funext fun i=>Fintype.linearIndependent_iff.mp independent v sum i
  have nonzero := ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp inv)).ne_zero
  intro z
  apply nonzero
  rw [show M.det=j P.det from (RingHom.map_det j P).symm,z,map_zero]
theorem actual_horner_budget (p : (Polynomial (Polynomial k))) (v : ℕ) (ep : 0<p.natDegree)
    (width : ∀ j,(p.coeff j).natDegree≤v) (y : E)
    (root : aeval y (p.map (algebraMap (Polynomial k) (RatFunc k)))=0)
    (degree : (minpoly (RatFunc k) y).natDegree=p.natDegree)
    (bf : Basis (Fin p.natDegree) (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis (Fin p.natDegree) (Polynomial k) (chartOrder (k:=k) (E:=E) true)) :
    ∃ d : ℤ,(normalizedTransition bf bi).det.degree=(d:WithBot ℤ) ∧
      -d≤((p.natDegree-1:ℕ):ℤ)*(v:ℤ) := by
  classical
  let j := algebraMap (Polynomial k) (RatFunc k)
  let Xinf := algebraMap (RatFunc k) E (RatFunc.X⁻¹)
  let sec (i : Fin p.natDegree) := aeval y ((sectionPoly p i).map j)
  let w (i : Fin p.natDegree) : ℕ := if i.val=0 then 0 else v
  have intf (i : Fin p.natDegree) : IntegralOver (finiteScalar (k:=k) (E:=E)) (sec i) := by
    by_cases h0 : i.val=0
    · have eq1 : sec i=1 := by simp [sec,sectionPoly,h0]
      rw [eq1]
      let : Algebra (Polynomial k) E := (finiteScalar (k:=k) (E:=E)).toAlgebra
      exact isIntegral_one
    · let d := p.natDegree-i.val+1
      have dpos : 0<d := by dsimp [d]; omega
      have eq : sec i=horner finiteScalar p d y := by
        simp [sec,sectionPoly,h0,d,horner,aeval_def,eval₂_map,j]
      rw [eq]
      exact (scalar_horner_charts p v width dpos y root).1
  have inti (i : Fin p.natDegree) : IntegralOver (infinityScalar (k:=k) (E:=E)) (Xinf^(w i)*sec i) := by
    by_cases h0 : i.val=0
    · have eq1 : Xinf^(w i)*sec i=1 := by simp [sec,w,sectionPoly,h0]
      rw [eq1]
      let : Algebra (Polynomial k) E := (infinityScalar (k:=k) (E:=E)).toAlgebra
      exact isIntegral_one
    · let d := p.natDegree-i.val+1
      have dpos : 0<d := by dsimp [d]; omega
      have eq : sec i=horner finiteScalar p d y := by
        simp [sec,sectionPoly,h0,d,horner,aeval_def,eval₂_map,j]
      rw [eq,show w i=v by simp [w,h0]]
      exact (scalar_horner_charts p v width dpos y root).2
  let x (i : Fin p.natDegree) : chartOrder (k:=k) (E:=E) false := ⟨sec i,by
    change @IsIntegral (Polynomial k) E _ _ (((algebraMap (Laurent k) E).comp (chartEmbedding false).toRingHom).toAlgebra) _
    rw [finite_chart_algebra]
    exact intf i⟩
  let z (i : Fin p.natDegree) : chartOrder (k:=k) (E:=E) true := ⟨Xinf^(w i)*sec i,by
    change @IsIntegral (Polynomial k) E _ _ (((algebraMap (Laurent k) E).comp (chartEmbedding true).toRingHom).toAlgebra) _
    rw [infinity_chart_algebra]
    exact inti i⟩
  have agree (i : Fin p.natDegree) : (x i:E)=algebraMap (Laurent k) E (T (w i:ℤ))*(z i:E) := by
    change sec i=algebraMap (RatFunc k) E (rationalLaurent (T (w i:ℤ)))*(Xinf^(w i)*sec i)
    rw [rationalLaurent_T,map_pow,←mul_assoc,←mul_pow]
    change sec i=(algebraMap (RatFunc k) E (RatFunc.X:RatFunc k)*algebraMap (RatFunc k) E (RatFunc.X⁻¹))^(w i)*sec i
    rw [←map_mul,mul_inv_cancel₀ RatFunc.X_ne_zero,map_one,one_pow,one_mul]
  have det : (chartMatrix bf x).det≠0 := sectionDet_ne_zero bf x
    (sections_independent j (IsFractionRing.injective (Polynomial k) (RatFunc k)) p y degree)
  obtain ⟨d,hd,bd⟩ := determinant_budget _ (normalizedTransition_unit bf bi) _ _ w det
    (normalized_join bf bi x z w agree)
  let j0 : Fin p.natDegree := ⟨0,ep⟩
  have sum : ∑ i : Fin p.natDegree,(w i:ℤ)=((p.natDegree-1:ℕ):ℤ)*(v:ℤ) := by
    have subtract : (∑ i : Fin p.natDegree,(w i:ℤ))=
        (∑ _ : Fin p.natDegree,(v:ℤ))-(∑ i : Fin p.natDegree,if i=j0 then (v:ℤ) else 0) := by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have eq : i=j0 ↔ i.val=0 := Fin.ext_iff
      by_cases h : i.val=0 <;> simp [w,h,eq]
    rw [subtract,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Int.natCast_sub (by omega : 1≤p.natDegree)]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Int.natCast_one]
    ring
  exact ⟨d,hd,by rwa [sum] at bd⟩
end
end Lower6960.Horner
end Merged_R6960HornerNative
end Merged_R6960HornerNative
section Merged_R6960MarkedGenericRuling
section Merged_R6960LineEulerCrossing
set_option maxHeartbeats 4300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.LineEuler
noncomputable section
open LaurentPolynomial Module
open scoped Polynomial BigOperators
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
def crossingEval (G : Matrix ι ι (Laurent k)) : H0 G →ₗ[k] (ι→k) :=
  LinearMap.pi fun i=>(Finsupp.lapply (0:ℤ)).comp ((AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap.comp
    ((LinearMap.proj i).comp (finiteLattice k ι⊓transitionLattice G).subtype))
@[simp] theorem crossingEval_apply (G : Matrix ι ι (Laurent k)) (v : H0 G) (i : ι) :
    crossingEval G v i=(v.1 i).coeff 0 := rfl
def negativeTwist (G : Matrix ι ι (Laurent k)) : Matrix ι ι (Laurent k) :=
  (T (R:=k) (-1)) • G
private def shiftLaurent (m : ℤ) : (ι→Laurent k) →ₗ[k] ι→Laurent k :=
  LinearMap.pi fun i=>(LinearMap.mul k (Laurent k) (T m)).comp (LinearMap.proj i)
omit [Fintype ι] [DecidableEq ι] in
private theorem shiftLaurent_apply (m : ℤ) (w : ι→Laurent k) (i : ι) :
    shiftLaurent m w i=T m*w i := rfl
omit [Fintype ι] [DecidableEq ι] in
private theorem shift_inverse (m : ℤ) (w : ι→Laurent k) :
    shiftLaurent (-m) (shiftLaurent m w)=w := by
  funext i
  rw [shiftLaurent_apply,shiftLaurent_apply,←mul_assoc,←T_add,neg_add_cancel,T_zero,one_mul]
private theorem shift_transition (m : ℤ) (G : Matrix ι ι (Laurent k)) :
    transitionLattice ((T (R:=k) m) • G)=(transitionLattice G).map (shiftLaurent m) := by
  have eval (x : ι→Laurent k) : Matrix.toLin' ((T (R:=k) m) • G) x = shiftLaurent m (Matrix.toLin' G x) := by
    funext i
    rw [Matrix.toLin'_apply,shiftLaurent_apply,Matrix.toLin'_apply]
    change (∑ j,((T (R:=k) m) • G) i j * x j) = T m * ∑ j,G i j*x j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>by simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc]
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Matrix.toLin' G x,⟨x,hx,rfl⟩,(eval x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,eval x⟩
omit [Fintype ι] [DecidableEq ι] in
private theorem shift_one_finite {w : ι→Laurent k} (hw : w∈finiteLattice k ι) :
    shiftLaurent 1 w∈finiteLattice k ι := by
  intro i hi
  apply AddMonoidAlgebra.mem_supported'.mpr
  intro n hn
  rw [shiftLaurent_apply,coeff_shift]
  apply (AddMonoidAlgebra.mem_supported'.mp (hw i hi))
  change ¬0≤n at hn
  change ¬0≤n-1
  omega
omit [Fintype ι] [DecidableEq ι] in
private theorem shift_minus_one_finite {w : ι→Laurent k} (hw : w∈finiteLattice k ι)
    (zero : ∀ i,(w i).coeff 0=0) : shiftLaurent (-1) w∈finiteLattice k ι := by
  intro i hi
  apply AddMonoidAlgebra.mem_supported'.mpr
  intro n hn
  rw [shiftLaurent_apply,coeff_shift]
  change ¬0≤n at hn
  by_cases eq : n=-1
  · simpa only [eq,sub_self] using zero i
  · exact (AddMonoidAlgebra.mem_supported'.mp (hw i hi)) _ (by change ¬0≤n-(-1); omega)
def crossingKernel (G : Matrix ι ι (Laurent k)) : H0 (negativeTwist G) ≃ₗ[k] (crossingEval G).ker := by
  have shift : transitionLattice (negativeTwist G)=(transitionLattice G).map (shiftLaurent (-1)) :=
    shift_transition (-1) G
  let mapIn : H0 (negativeTwist G) →ₗ[k] (ι→Laurent k) :=
    (shiftLaurent 1).comp (finiteLattice k ι⊓transitionLattice (negativeTwist G)).subtype
  have inH0 (w : H0 (negativeTwist G)) : mapIn w∈finiteLattice k ι⊓transitionLattice G := by
    refine ⟨shift_one_finite w.property.1,?_⟩
    have hw : (w:ι→Laurent k)∈(transitionLattice G).map (shiftLaurent (-1)) := shift ▸ w.property.2
    obtain ⟨v,hv,h⟩ := hw
    have inverse := shift_inverse (-1) v
    change shiftLaurent 1 (shiftLaurent (-1) v)=v at inverse
    change shiftLaurent 1 (w:ι→Laurent k)∈transitionLattice G
    rw [←h,inverse]
    exact hv
  let toH0 := mapIn.codRestrict (finiteLattice k ι⊓transitionLattice G) inH0
  have toKer (w : H0 (negativeTwist G)) : toH0 w∈(crossingEval G).ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    change (shiftLaurent 1 (w:ι→Laurent k) i).coeff 0=0
    rw [shiftLaurent_apply,coeff_shift]
    exact (AddMonoidAlgebra.mem_supported'.mp (w.property.1 i (Set.mem_univ _))) _ (by decide)
  let toKernel := toH0.codRestrict (crossingEval G).ker toKer
  refine LinearEquiv.ofBijective toKernel ⟨?_,?_⟩
  · intro x y eq
    have same : shiftLaurent 1 (x:ι→Laurent k)=shiftLaurent 1 (y:ι→Laurent k) :=
      congrArg (fun w : (crossingEval G).ker=>(w.1:ι→Laurent k)) eq
    exact Subtype.ext (by simpa only [shift_inverse] using congrArg (shiftLaurent (-1)) same)
  · intro x
    let w : ι→Laurent k := shiftLaurent (-1) (x.1:ι→Laurent k)
    have zero (i : ι) : ((x.1:ι→Laurent k) i).coeff 0=0 :=
      congrFun (LinearMap.mem_ker.mp x.property) i
    have h : w∈finiteLattice k ι⊓transitionLattice (negativeTwist G) := by
      refine ⟨shift_minus_one_finite x.1.property.1 zero,?_⟩
      rw [shift]
      exact ⟨_,x.1.property.2,rfl⟩
    refine ⟨⟨w,h⟩,Subtype.ext (Subtype.ext ?_)⟩
    exact shift_inverse (-1) (x.1:ι→Laurent k)
private theorem negative_degree (G : Matrix ι ι (Laurent k)) (unit : IsUnit G) :
    IsUnit (negativeTwist G) ∧ ∃ d : ℤ,G.det.degree=(d:WithBot ℤ) ∧
      (negativeTwist G).det.degree=((d-Fintype.card ι:ℤ):WithBot ℤ) := by
  have ud := (Matrix.isUnit_iff_isUnit_det G).mp unit
  have ut : IsUnit (T (R:=k) (-1)) := isUnit_of_invertible _
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr ?_,?_⟩
  · rw [negativeTwist,Matrix.det_smul]
    exact (ut.pow _).mul ud
  · obtain ⟨c,d,nonzero,eq⟩ := unit_monomial G.det ud
    have twist : (negativeTwist G).det=LaurentPolynomial.C c*T (d-Fintype.card ι) := by
      rw [negativeTwist,Matrix.det_smul,eq,T_pow,mul_left_comm,←T_add]
      congr 2
      omega
    exact ⟨d,by rw [eq,degree_C_mul_T _ _ nonzero],by rw [twist,degree_C_mul_T _ _ nonzero]⟩
theorem crossing_rank (G : Matrix ι ι (Laurent k)) (unit : IsUnit G) :
    (finrank k (H1 (negativeTwist G)):ℤ)-(finrank k (H1 G):ℤ)=
      (Fintype.card ι:ℤ)-(finrank k (crossingEval G).range:ℤ) := by
  obtain ⟨twist_unit,d,deg,ddeg⟩ := negative_degree G unit
  obtain ⟨finite,_,m,hm,chi⟩ := euler_index G unit
  obtain ⟨_,_,n,hn,chi'⟩ := euler_index (negativeTwist G) twist_unit
  have meq : m=d := WithBot.coe_inj.mp (hm.symm.trans deg)
  have neq : n=d-Fintype.card ι := WithBot.coe_inj.mp (hn.symm.trans ddeg)
  have rank := LinearMap.finrank_range_add_finrank_ker (crossingEval G)
  rw [←(crossingKernel G).finrank_eq] at rank
  omega
end
end Lower6960.LineEuler
end Merged_R6960LineEulerCrossing
section Merged_R6960MarkedVerticalRank
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
namespace Lower6960.MarkedEvaluation
open LineEuler LaurentPolynomial Module Matrix Submodule Polynomial
open scoped Polynomial Matrix BigOperators
variable {k J:Type*} [Field k] [Fintype J] [DecidableEq J]
def twist (i:ℤ) (G:Matrix J J (Laurent k)) := (T (R:=k) i) • G
private theorem unit_twist (i:ℤ) {G:Matrix J J (Laurent k)} (unit:IsUnit G) : IsUnit (twist i G) := by
  rw [Matrix.isUnit_iff_isUnit_det,twist,Matrix.det_smul]
  exact ((isUnit_T i).pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp unit)
private theorem neg_twist (i:ℤ) (G:Matrix J J (Laurent k)) : negativeTwist (twist i G)=twist (i-1) G := by
  rw [negativeTwist,twist,smul_smul,←T_add]
  rw [show -1+i=i-1 by omega];rfl
private theorem upper_map (A:Matrix J J (Polynomial k)) {v:J→Laurent k} (hv:v∈upperLattice k J 0) :
    (A.map (infinityEmbedding (k:=k)))*ᵥv ∈ upperLattice k J 0 := by
  rw [←range_shiftVector] at hv ⊢
  obtain ⟨p,rfl⟩:=hv
  refine ⟨A*ᵥp,funext (fun i=>?_)⟩
  simp only [shiftVector_apply,Nat.cast_zero,T_zero,one_mul,Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]
private theorem inclusion (G:Matrix J J (Laurent k)) :
    transitionLattice (negativeTwist G)≤transitionLattice G := by
  rintro _ ⟨v,hv,rfl⟩
  let A:Matrix J J (Polynomial k):=(Polynomial.X : (Polynomial k)) • (1:Matrix J J (Polynomial k))
  have mat : A.map (infinityEmbedding (k:=k))=T (R:=k) (-1) • (1:Matrix J J (Laurent k)) := by
    ext i j; by_cases eq:i=j <;> simp [A,Matrix.map_apply,Matrix.one_apply,eq,infinityEmbedding_apply,invert_T,smul_eq_mul]
  have trans : negativeTwist G=G*(A.map (infinityEmbedding (k:=k))) := by rw [mat,mul_smul_comm,mul_one]; rfl
  refine ⟨_,upper_map A hv,?_⟩
  change G*ᵥ(_*ᵥv)=(negativeTwist G)*ᵥv
  rw [Matrix.mulVec_mulVec,trans]
private theorem rank_mono (G:Matrix J J (Laurent k)) :
    finrank k (crossingEval (negativeTwist G)).range ≤ finrank k (crossingEval G).range := by
  have le:(crossingEval (negativeTwist G)).range≤(crossingEval G).range := by
    rintro _ ⟨v,rfl⟩; exact ⟨⟨v,⟨v.property.1,inclusion G v.property.2⟩⟩,rfl⟩
  exact Submodule.finrank_mono le
private theorem high_zero (G:Matrix J J (Laurent k)) (unit:IsUnit G) :
    ∃ N:ℕ,finrank k (H1 (twist (N:ℤ) G))=0 := by
  obtain ⟨g,hg⟩:=unit
  obtain ⟨N,A,clear⟩:=clear_transition (↑g⁻¹:Matrix J J (Laurent k))
  have prod : twist N G * A.map (infinityEmbedding (k:=k))=1 := by
    rw [twist,smul_mul_assoc,←mul_smul_comm,←clear,←hg,Units.mul_inv]
  have le:upperLattice k J 0≤transitionLattice (twist N G) := by
    intro v hv
    refine ⟨_,upper_map A hv,?_⟩
    change (twist (N:ℤ) G)*ᵥ(_*ᵥv)=v
    rw [Matrix.mulVec_mulVec,prod,Matrix.one_mulVec]
  have top:finiteLattice k J⊔transitionLattice (twist N G)=⊤ :=
    top_unique ((finite_sup_upper (k:=k) (ι:=J) 0) ▸ sup_le_sup_left le _)
  refine ⟨N,?_⟩
  change finrank k ((J→Laurent k) ⧸ (finiteLattice k J⊔transitionLattice _))=0
  rw [top];exact Module.finrank_zero_of_subsingleton
private theorem countdown (h q:ℕ→ℕ) (step:∀n,h n=h (n+1)+q n) (decrease:Antitone q)
    (last:∃N,h N=0) : h (h 0)=0 := by
  have mono:Antitone h:=antitone_nat_of_succ_le (fun n=>by have :=step n; omega)
  have positive (n) (hn:0<h n) : 0<q n := by
    by_contra! no
    have stable (m): h (n+m)=h n := by
      induction m with
      | zero=>simp
      | succ m ih=>
        have s:=step (n+m)
        have cut:=decrease (show n≤n+m by omega)
        change h (n+m+1)=h n
        omega
    obtain ⟨N,zero⟩:=last
    have z:=mono (show N≤n+N by omega)
    rw [zero,stable] at z;omega
  have bound (n):h n≤h 0-n := by
    induction n with
    | zero=>simp
    | succ n ih=>
      have st:=step n
      by_cases nz:0<h n
      · have:=positive n nz; omega
      · omega
  have:=bound (h 0);omega
theorem vertical_rank (G:Matrix J J (Laurent k)) (unit:IsUnit G) (s:ℕ)
    (deg:G.det.degree=((-(s:ℤ):ℤ):WithBot ℤ)) (inj:Function.Injective (crossingEval G)) :
    finrank k (H1 (twist ((s:ℤ)-1) G))=0 ∧
      finrank k (H0 (twist ((s:ℤ)-1) G))+s=Fintype.card J*s := by
  let h (n:ℕ):=finrank k (H1 (twist ((n:ℤ)-1) G))
  let q (n:ℕ):=Fintype.card J-finrank k (crossingEval (twist (n:ℤ) G)).range
  have st (n:ℕ) : h n=h (n+1)+q n := by
    have r:=crossing_rank (twist (n:ℤ) G) (unit_twist _ unit)
    rw [neg_twist] at r
    have le:=Submodule.finrank_le (crossingEval (twist (n:ℤ) G)).range
    rw [Module.finrank_pi] at le
    dsimp only [h,q]
    rw [show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega]
    omega
  have decr:Antitone q:=antitone_nat_of_succ_le (by
    intro (n:ℕ)
    have r:=rank_mono (twist ((n+1:ℕ):ℤ) G)
    rw [neg_twist,show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega] at r
    exact Nat.sub_le_sub_left r _)
  obtain ⟨N,last⟩:=high_zero G unit
  have z:=countdown h q st decr ⟨N+1,by dsimp only [h]; rwa [show ((N+1:ℕ):ℤ)-1=(N:ℤ) by omega]⟩
  obtain ⟨f0,f1,d,ed,chi⟩:=euler_index G unit
  have old:=crossing_rank G unit
  have rank := LinearMap.finrank_range_of_inj inj
  have g0:twist 0 G=G := by simp [twist]
  have neg:twist (-1) G=negativeTwist G := rfl
  have nd:=WithBot.coe_injective (ed.symm.trans deg)
  have start : h 0=s := by
    change finrank k (H1 (negativeTwist G))=s
    omega
  rw [start] at z
  change finrank k (H1 (twist ((s:ℤ)-1) G))=0 at z
  refine ⟨z,?_⟩
  obtain ⟨_,_,v,ev,idx⟩:=euler_index (twist ((s:ℤ)-1) G) (unit_twist _ unit)
  obtain ⟨c,p,cn,repr⟩:=unit_monomial G.det ((Matrix.isUnit_iff_isUnit_det G).mp unit)
  have pval:p= -(s:ℤ) := WithBot.coe_injective ((degree_C_mul_T _ _ cn).symm.trans (repr ▸ deg))
  have dt:(twist ((s:ℤ)-1) G).det=LaurentPolynomial.C c*T (((s:ℤ)-1)*Fintype.card J+p) := by
    rw [twist,Matrix.det_smul,repr,T_pow,mul_left_comm,←T_add];congr 2 <;> ring
  rw [dt,degree_C_mul_T _ _ cn] at ev
  have ev':((s:ℤ)-1)*Fintype.card J+p=v := WithBot.coe_injective ev
  rw [z,Nat.cast_zero,sub_zero,←ev',pval] at idx
  exact_mod_cast (show (finrank k (H0 (twist ((s:ℤ)-1) G)):ℤ)+s=(Fintype.card J:ℤ)*s by rw [idx];ring)
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedVerticalRank
section Merged_R6960MarkedVerticalCharts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Lower6960.MarkedEvaluation
open LineEuler Horner LaurentPolynomial Polynomial Module Matrix Algebra
open scoped Polynomial Matrix BigOperators Lower6960.Horner
open Lower6960.LineEuler (chartLattice chartLattice_iff)
open Lower6960.Horner (finite_chart_algebra)
variable {k E J:Type} [Field k] [Field E] [Algebra (RatFunc k) E] [Fintype J] [DecidableEq J]
local notation "jF" => algebraMap (RatFunc k) E
local notation "Tr" => torusOrder (k:=k) (E:=E)
local notation "Ord" => chartOrder (k:=k) (E:=E)
private theorem chart_range (s:Bool) (b:Basis J (Polynomial k) (Ord s)) (v:J→Laurent k) :
    v∈Lower6960.LineEuler.chartLattice s ↔ ∃ x:Ord s, (localBasis s b).equivFun (chartOrderMap s x)=v := by
  rw [Lower6960.LineEuler.chartLattice_iff];constructor
  · rintro ⟨p,hp⟩;refine ⟨b.equivFun.symm p,funext fun i=>?_⟩
    rw [Basis.equivFun_apply,localBasis_repr,←Basis.equivFun_apply,LinearEquiv.apply_symm_apply,hp]
  · rintro ⟨x,rfl⟩;exact ⟨b.equivFun x,fun i=>by rw [Basis.equivFun_apply,Basis.equivFun_apply,localBasis_repr]⟩
variable (bf:Basis J (Polynomial k) (chartOrder (k:=k) (E:=E) false)) (bi:Basis J (Polynomial k) (chartOrder (k:=k) (E:=E) true))
def decode (bf:Basis J (Polynomial k) (chartOrder (k:=k) (E:=E) false)) (v:J→Laurent k):E:=
  ((localBasis (k:=k) (E:=E) false bf).equivFun.symm v).val
theorem decode_injective : Function.Injective (decode bf) := Subtype.val_injective.comp (localBasis false bf).equivFun.symm.injective
theorem decode_finite (v:J→Laurent k) : v∈finiteLattice k J ↔ decode bf v∈Ord false := by
  rw [show finiteLattice k J=Lower6960.LineEuler.chartLattice false from rfl,chart_range false bf]
  constructor
  · rintro ⟨x,rfl⟩;unfold decode;rw [LinearEquiv.symm_apply_apply];exact x.property
  · intro h
    refine ⟨⟨decode bf v,h⟩,?_⟩
    exact (congrArg (localBasis false bf).equivFun
      (show chartOrderMap false ⟨decode bf v,h⟩=(localBasis false bf).equivFun.symm v from Subtype.ext rfl)).trans
      ((localBasis false bf).equivFun.apply_symm_apply v)
private theorem signed_T (a:ℤ) : algebraMap (Laurent k) E (T a)=(jF RatFunc.X)^a := by
  change jF (LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (T a))=_
  rw [LaurentPolynomial.eval₂_T,Units.val_zpow_eq_zpow_val,map_zpow₀];rfl
theorem decode_infinity (a:ℤ) (v:J→Laurent k) :
    v∈transitionLattice (twist a (normalizedTransition bf bi)) ↔
    (jF RatFunc.X)^(-a)*decode bf v∈Ord true := by
  let bf':=(localBasis false bf).equivFun
  let bi':=(localBasis true bi).equivFun
  let G:=normalizedTransition bf bi
  have Xn:(jF RatFunc.X:E)≠0:=(map_ne_zero_iff _ (algebraMap (RatFunc k) E).injective).mpr RatFunc.X_ne_zero
  have trans (w:J→Laurent k) : decode bf (twist a G *ᵥw)=(jF RatFunc.X)^a*((bi'.symm w:Tr):E) := by
    rw [twist,Matrix.smul_mulVec,normalizedTransition_mulVec]
    change ((bf'.symm (T a • bf' (bi'.symm w)):Tr):E)=_
    rw [map_smul,LinearEquiv.symm_apply_apply,Subalgebra.coe_smul,Algebra.smul_def,signed_T]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨u,eq⟩:=(chart_range true bi w).mp hw
    change (jF RatFunc.X)^(-a)*decode bf (twist a G *ᵥ w)∈_
    rw [trans,←mul_assoc,←zpow_add₀ Xn,neg_add_cancel,zpow_zero,one_mul]
    change ((bi'.symm w:Tr):E)∈_
    rw [←eq,show bi'.symm ((localBasis true bi).equivFun (chartOrderMap true u))=chartOrderMap true u from bi'.symm_apply_apply _]
    exact u.property
  · intro h
    let u:Ord true:=⟨_,h⟩
    let w:=bi' (chartOrderMap true u)
    refine ⟨w,(chart_range true bi w).mpr ⟨u,rfl⟩,decode_injective bf ?_⟩
    change decode bf (twist a G *ᵥw)=_
    rw [trans,show bi'.symm w=chartOrderMap true u from bi'.symm_apply_apply _]
    change (jF RatFunc.X)^a*((jF RatFunc.X)^(-a)*decode bf v)=_
    rw [←mul_assoc,←zpow_add₀ Xn,add_neg_cancel,zpow_zero,one_mul]
theorem negative_section_zero [DecidableEq (RatFunc k)] [FiniteDimensional (RatFunc k) E]
    (v:H0 (negativeTwist (normalizedTransition bf bi))) : v=0 := by
  letI : Algebra (Polynomial k) E := ((algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
  letI : IsScalarTower (Polynomial k) (RatFunc k) E := IsScalarTower.of_algebraMap_eq (fun _=>rfl)
  let V:=SheetNorm.Infinity k
  letI : Algebra V E:=((algebraMap (RatFunc k) E).comp V.subtype).toAlgebra
  letI : IsScalarTower V (RatFunc k) E:=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
  have fin:decode bf v.val∈Ord false := (decode_finite bf _).mp v.property.1
  have inf:= (decode_infinity bf bi (-1) v.val).mp v.property.2
  simp only [neg_neg,zpow_one] at inf
  have ifin:IsIntegral (Polynomial k) (decode bf v.val) := by
    obtain ⟨p,mon,eq⟩:=fin
    refine ⟨p,mon,?_⟩
    change p.eval₂ ((algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k))) _=0
    change p.eval₂ ((algebraMap (Laurent k) E).comp (chartEmbedding false).toRingHom) _=0 at eq
    exact (show ((algebraMap (Laurent k) E).comp (chartEmbedding false).toRingHom)=
        ((algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k))) from
      RingHom.ext (fun r=>congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun Horner.rationalLaurent_finite r))) ▸ eq
  have iinf:IsIntegral V (jF RatFunc.X*decode bf v.val) := by
    obtain ⟨p,mon,root⟩:=inf
    refine ⟨p.map (MonicChart.inftyRingEval k),mon.map _,?_⟩
    rw [eval₂_map]
    change p.eval₂ ((algebraMap V E).comp (MonicChart.inftyRingEval k)) _=0
    have eq : (algebraMap V E).comp (MonicChart.inftyRingEval k)=
        (algebraMap (Laurent k) E).comp (chartEmbedding true).toRingHom :=
      RingHom.ext (fun r=>(congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun Horner.rationalLaurent_infinity r)).symm)
    rw [eq];exact root
  have zero:=DifferentialPoles.negative_twist _ ifin iinf
  apply Subtype.ext;apply decode_injective bf
  simpa [decode] using zero
set_option synthInstance.maxHeartbeats 200000 in
theorem normalized_rank [DecidableEq (RatFunc k)] [FiniteDimensional (RatFunc k) E]
    (s:ℕ) (deg:(normalizedTransition bf bi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ)) :
    finrank k (H0 (twist ((s:ℤ)-1) (normalizedTransition bf bi)))+s=Fintype.card J*s := by
  apply (vertical_rank _ (normalizedTransition_unit bf bi) s deg _).2
  apply LinearMap.ker_eq_bot.mp;apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  let w:(crossingEval (normalizedTransition bf bi)).ker:=⟨u,hu⟩
  have e:=crossingKernel (normalizedTransition bf bi)
  have zero:=negative_section_zero bf bi (e.symm w)
  have iz:=congrArg e zero
  rw [LinearEquiv.apply_symm_apply,map_zero] at iz
  exact congrArg Subtype.val iz
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedVerticalCharts
section Merged_R6960MarkedVerticalFunctions
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
namespace Lower6960.MarkedEvaluation
open LineEuler Horner LaurentPolynomial Polynomial Module Matrix Algebra Submodule
open scoped Polynomial Matrix BigOperators Lower6960.Horner
variable {k E J:Type} [Field k] [Field E] [Algebra (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E]
  [Fintype J] [DecidableEq J]
local notation "Ord" => chartOrder (k:=k) (E:=E)
local notation "jF" => algebraMap (RatFunc k) E
def decodeLinear (bf:Basis J (Polynomial k) (Ord false)) : (J→Laurent k)→ₗ[k]E where
  toFun:=decode bf
  map_add' x y:=congrArg Subtype.val ((localBasis false bf).equivFun.symm.map_add x y)
  map_smul' a v:=by
    rw [show a • v=(LaurentPolynomial.C a) • v from funext (fun i=>LaurentPolynomial.smul_eq_C_mul a (v i))]
    change ((localBasis false bf).equivFun.symm ((LaurentPolynomial.C a) • v)).val=_
    rw [map_smul,Subalgebra.coe_smul,Algebra.smul_def,Algebra.smul_def]
    change jF (rationalLaurent (LaurentPolynomial.C a))*_=(algebraMap k E a)*_
    rw [rationalLaurent,LaurentPolynomial.eval₂_C,IsScalarTower.algebraMap_apply k (RatFunc k) E]
    rfl
theorem decode_range (bf:Basis J (Polynomial k) (Ord false)) (bi:Basis J (Polynomial k) (Ord true))
    (a:ℤ) (v:E) :
    (∃u:H0 (twist a (normalizedTransition bf bi)),decode bf u.val=v) ↔
      v∈Ord false ∧ (jF RatFunc.X)^(-a)*v∈Ord true := by
  constructor
  · rintro ⟨u,rfl⟩;exact ⟨(decode_finite bf _).mp u.property.1,(decode_infinity bf bi a _).mp u.property.2⟩
  · rintro ⟨hf,hi⟩
    let w:Ord false:=⟨v,hf⟩
    let u:=(localBasis false bf).equivFun (chartOrderMap false w)
    have value:decode bf u=v := by unfold decode;rw [show (localBasis false bf).equivFun.symm u=chartOrderMap false w
      from (localBasis false bf).equivFun.symm_apply_apply _];rfl
    exact ⟨⟨u,(decode_finite bf u).mpr (value.symm ▸ hf),(decode_infinity bf bi a u).mpr (value.symm ▸ hi)⟩,value⟩
theorem span_le_global (bf:Basis J (Polynomial k) (Ord false)) (bi:Basis J (Polynomial k) (Ord true))
    (a:ℤ) {I:Type} (v:I→E) (h:∀i,v i∈Ord false ∧ (jF RatFunc.X)^(-a)*v i∈Ord true) :
    finrank k (span k (Set.range v))≤finrank k (H0 (twist a (normalizedTransition bf bi))) := by
  let G:=twist a (normalizedTransition bf bi)
  let U:=finiteLattice k J⊓transitionLattice G
  let d:= (decodeLinear bf).domRestrict U
  have fd:= (euler_index G (by
    rw [Matrix.isUnit_iff_isUnit_det,show G.det=(T (R:=k) a)^Fintype.card J*(normalizedTransition bf bi).det from Matrix.det_smul ..]
    exact ((isUnit_T a).pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp (normalizedTransition_unit bf bi)))).1
  have : FiniteDimensional k U := fd
  have le:span k (Set.range v)≤d.range := span_le.mpr (fun _ ⟨i,eq⟩=>eq ▸ (decode_range bf bi a _).mpr (h i))
  exact (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le d)
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedVerticalFunctions
section Merged_R6960MarkedGenericRuling
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (Scalar ChartField)
open LineEuler Horner MonicFourChartDescent RetainedSurfaceClass RetainedRestrictionTorus RetainedTwistedRestriction
open Polynomial LaurentPolynomial Algebra Module Submodule Finset
open scoped Polynomial BigOperators Lower6960.Horner Lower6960.MarkedEvaluation
local instance rulingScalarDecidable : DecidableEq Scalar := Classical.decEq _
local instance rulingFieldDecidable : DecidableEq ChartField := Classical.decEq _
local instance (priority:=2300) rulingScalarBase : Algebra Scalar ChartField := RatFunc.instAlgebraOfPolynomial Scalar Scalar
variable {E J:Type} [Field E] [Algebra ChartField E]
local notation "λx" => (algebraMap (Laurent Scalar) E)
local notation "aE" => algebraMap ChartField E
local notation "Ord" => chartOrder (k:=Scalar) (E:=E)
private theorem chart_constant_integral (b:Bool) (c:Scalar) :
    aE (RatFunc.C c)∈Ord b := by

  let j:(Polynomial Scalar)→+*E:= (algebraMap (Laurent Scalar) E).comp (chartEmbedding b).toRingHom
  have co : j (Polynomial.C c)=aE (RatFunc.C c) := by
    have cc:chartEmbedding b (Polynomial.C c)=LaurentPolynomial.C c := by
      cases b <;> simp [chartEmbedding,infinityEmbedding_apply,Polynomial.toLaurent_C,invert_C]
    change aE (rationalLaurent (chartEmbedding b (Polynomial.C c)))=_
    rw [cc,rationalLaurent,LaurentPolynomial.eval₂_C]
  letI := j.toAlgebra
  exact co ▸ (isIntegral_algebraMap (A:=E) (x:=Polynomial.C c))
private theorem chart_generators (b:Bool) (p:baseChart (b,false)) :
    aE (p:ChartField)∈Ord b := by
  letI : Algebra (Polynomial Scalar) E:=((algebraMap (Laurent Scalar) E).comp (chartEmbedding b).toRingHom).toAlgebra
  let A:Subring ChartField:=(Ord b).toSubring.comap (algebraMap ChartField E)
  have le:baseChart (b,false)≤A := by
    apply Subring.closure_le.mpr
    rintro _ (⟨r,rfl⟩ | eq | eq)
    · exact chart_constant_integral (E:=E) b (inner r)
    · change _=chartCoordinate b RatFunc.X at eq;subst_vars
      let j:(Polynomial Scalar)→+*E:= (algebraMap (Laurent Scalar) E).comp (chartEmbedding b).toRingHom
      letI := j.toAlgebra
      have x : j Polynomial.X=aE (chartCoordinate b RatFunc.X) := by
        change aE (rationalLaurent (chartEmbedding b Polynomial.X))=_
        apply congrArg (algebraMap ChartField E)
        cases b
        · exact (RingHom.congr_fun Horner.rationalLaurent_finite _).trans RatFunc.algebraMap_X
        · exact (RingHom.congr_fun Horner.rationalLaurent_infinity _).trans (aeval_X _)
      change aE (chartCoordinate b RatFunc.X)∈Ord b
      rw [←x];exact isIntegral_algebraMap (A:=E) (x:=(Polynomial.X:(Polynomial Scalar)))
    · change _=chartCoordinate false scalarCoordinate at eq;subst_vars
      exact chart_constant_integral (E:=E) b _
  exact le p.property
private theorem enlarge_chart (b:Bool) {v:E} (reg:IsIntegral (baseChart (b,false)) v) :
    v∈Ord b := by
  let j:(Polynomial Scalar)→+*E:=(algebraMap (Laurent Scalar) E).comp (chartEmbedding b).toRingHom
  letI := j.toAlgebra
  let R:=Ord b
  let l:(baseChart (b,false))→+*R:=((algebraMap (baseChart (b,false)) E).codRestrict R.toSubring (chart_generators b))
  obtain ⟨p,mon,root⟩:=reg
  have overR:IsIntegral R v:=⟨p.map l,mon.map _,by rw [eval₂_map];exact root⟩
  exact isIntegral_trans _ overR
private theorem seed_denom (T:Finset L) (b:Bool) :
    chartDenom E T (b,false)=aE (RatFunc.C ((algebraMap (Polynomial L) Scalar) (∏z∈T,(Polynomial.X-Polynomial.C z)))) := by
  classical
  rw [chartDenom,map_prod,map_prod,map_prod]
  apply Finset.prod_congr rfl;intro z _
  change aE (zcut (b,false) z:ChartField)=_
  rw [zcut_value,show localFrame (b,false) true=1 from rfl,div_one]
  change aE (scalarCoordinate-constants z)=_
  simp only [map_sub];rfl
theorem generic_membership (i:ℕ) (T:Finset L) (v:E) (regular:controlled E i T v) :
    v∈Ord false ∧ (aE RatFunc.X)^(-(i:ℤ))*v∈Ord true := by
  classical
  let d:=(algebraMap (Polynomial L) Scalar) (∏z∈T,(Polynomial.X-Polynomial.C z))
  have dn:d≠0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) Scalar)).mpr
    (Finset.prod_ne_zero_iff.mpr (fun z _=>X_sub_C_ne_zero z))
  have both (b:Bool) : (fr (b,false):E)⁻¹^i*v∈Ord b := by
    letI : Algebra (Polynomial Scalar) E:=((algebraMap (Laurent Scalar) E).comp (chartEmbedding b).toRingHom).toAlgebra
    have h:=regular (b,false)
    change IsIntegral _ ((fr (b,false):E)⁻¹^i*(chartDenom E T (b,false)*v)) at h
    rw [seed_denom,mul_left_comm] at h
    have src:=enlarge_chart b h
    have result:=(Ord b).mul_mem (chart_constant_integral b d⁻¹) src
    change aE (RatFunc.C d⁻¹)*(aE (RatFunc.C d)*_ )∈_ at result
    rwa [←mul_assoc,←map_mul,←map_mul,inv_mul_cancel₀ dn,map_one,map_one,one_mul] at result
  constructor
  · simpa [fr,localFrame,axisBit] using both false
  · rw [zpow_neg,zpow_natCast,←inv_pow];exact both true
theorem actual_vertical_rank [FiniteDimensional ChartField E] [Fintype J] [DecidableEq J]
    (bf:Basis J (Polynomial Scalar) (Ord false)) (bi:Basis J (Polynomial Scalar) (Ord true))
    (s:ℕ) (positive:0<s) (deg:(normalizedTransition bf bi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ))
    (U:Finset L) (m:ℕ) (v:Fin m→E) (regular:∀j,controlled E (s-1) U (v j)) :
    finrank Scalar (span Scalar (Set.range v))+s≤Fintype.card J*s := by
  have sub:=span_le_global bf bi ((s-1:ℕ):ℤ) v (fun j=>generic_membership (s-1) U _ (regular j))
  rw [show ((s-1:ℕ):ℤ)=(s:ℤ)-1 by omega] at sub
  exact (Nat.add_le_add_right sub s).trans_eq (normalized_rank bf bi s deg)
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedGenericRuling
end Merged_R6960MarkedGenericRuling
section Merged_R6960MarkedZeroDegree
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
namespace Lower6960.MarkedEvaluation
open LineEuler Horner LaurentPolynomial Polynomial Module Matrix Algebra Submodule
open scoped Polynomial Matrix BigOperators Lower6960.Horner
variable {k E J:Type} [Field k] [Field E] [Algebra (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E]
  [Fintype J] [DecidableEq J] [FiniteDimensional (RatFunc k) E] [DecidableEq (RatFunc k)]
local notation "Ord" => chartOrder (k:=k) (E:=E)
private theorem global_is_integral (bf:Basis J (Polynomial k) (Ord false)) (bi:Basis J (Polynomial k) (Ord true))
    {v:E} (f:v∈Ord false) (h:v∈Ord true) : IsIntegral k v := by
  by_contra no
  have tr:Transcendental k v:=fun alg=>no alg.isIntegral
  let G:=twist 0 (normalizedTransition bf bi)
  let N:=finrank k (H0 G)+1
  let powers (n:Fin N):E:=v^n.val
  have poly:LinearIndependent k (fun n:Fin N=>(Polynomial.X:(Polynomial k))^n.val) := by
    have t:LinearIndependent k (fun a:ℕ=>(Polynomial.X:(Polynomial k))^a) :=by
      simpa only [Polynomial.coe_basisMonomials,Polynomial.X_pow_eq_monomial] using (Polynomial.basisMonomials k).linearIndependent
    exact t.comp Fin.val Fin.val_injective
  have inds : LinearIndependent k powers := by
    have I:=poly.map' (aeval v).toLinearMap (LinearMap.ker_eq_bot_of_injective (transcendental_iff_injective.mp tr))
    simpa only [Function.comp_def,AlgHom.toLinearMap_apply,map_pow,aeval_X,powers] using I
  have count:=span_le_global bf bi 0 powers (by
    intro j
    refine ⟨?_,?_⟩
    · letI : Algebra (Polynomial k) E:=((algebraMap (Laurent k) E).comp (chartEmbedding false).toRingHom).toAlgebra
      exact (Ord false).pow_mem f _
    · letI : Algebra (Polynomial k) E:=((algebraMap (Laurent k) E).comp (chartEmbedding true).toRingHom).toAlgebra
      rw [neg_zero,zpow_zero,one_mul];exact (Ord true).pow_mem h _)
  rw [finrank_span_eq_card inds,Fintype.card_fin] at count
  exact Nat.not_succ_le_self _ count
private theorem zero_coeff (f:(Polynomial k)) : f.toLaurent.coeff (0:ℤ)=f.eval 0 := by
  rw [←Polynomial.coeff_zero_eq_eval_zero,LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ 0
theorem constant_frame (bf:Basis J (Polynomial k) (Ord false)) (bi:Basis J (Polynomial k) (Ord true))
    (deg:(normalizedTransition bf bi).det.degree=(0:WithBot ℤ)) :
    ∃ w:J→E,LinearIndependent (RatFunc k) w ∧ ∀j,IsIntegral k (w j) := by
  classical
  let G:=normalizedTransition bf bi
  obtain ⟨fd,_,d,ed,chi⟩:=normalized_euler bf bi
  have dz:d=0:=WithBot.coe_injective (ed.symm.trans deg)
  have inj:Function.Injective (crossingEval G) := by
    apply LinearMap.ker_eq_bot.mp;apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    let ker:(crossingEval G).ker:=⟨u,hu⟩
    let eq:=crossingKernel G
    have z:=congrArg eq (negative_section_zero bf bi (eq.symm ker))
    rw [LinearEquiv.apply_symm_apply,map_zero] at z;exact congrArg Subtype.val z
  have bound:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi] at bound
  have size:finrank k (H0 G)=Fintype.card J := by
    change (finrank k (H0 G):ℤ)-(finrank k (H1 G):ℤ)=_ at chi;omega
  let B:Basis J k (H0 G):=(Module.finBasisOfFinrankEq k _ size).reindex (Fintype.equivFin J).symm
  let u (i:J):Ord false:=⟨decode bf (B i).val,(decode_finite bf _).mp (B i).property.1⟩
  let M:=chartMatrix bf u
  have coord (i j:J) : (M i j).toLaurent=(B j).val i := by
    have eq: chartOrderMap false (u j)=(localBasis false bf).equivFun.symm (B j).val:=Subtype.ext rfl
    rw [show (M i j).toLaurent=(localBasis false bf).equivFun (chartOrderMap false (u j)) i from
      (localBasis_repr false bf (u j) i).symm,eq,LinearEquiv.apply_symm_apply]
  have cmp:(M.map (evalRingHom 0)).col=(crossingEval G)∘B := by
    funext i j;change (M j i).eval 0=((B i).val j).coeff 0
    rw [←zero_coeff,coord]
  have indep:LinearIndependent k (M.map (evalRingHom 0)).col :=
    cmp ▸ B.linearIndependent.map' _ (LinearMap.ker_eq_bot_of_injective inj)
  have mn:M.det≠0 := by
    have n:=((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp indep)).ne_zero
    intro z;apply n;rw [←show (evalRingHom (0:k)) M.det=(M.map (evalRingHom 0)).det from RingHom.map_det _ _,z,map_zero]
  let jpoly: (Polynomial k)→+*E:=(algebraMap (Laurent k) E).comp (chartEmbedding false).toRingHom
  letI := jpoly.toAlgebra
  letI : IsScalarTower (Polynomial k) (RatFunc k) E:=IsScalarTower.of_algebraMap_eq (fun r=>
    congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun Horner.rationalLaurent_finite r))
  have iu:LinearIndependent (Polynomial k) u := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h i
    have eq:M*ᵥa=0 := by
      funext t
      have st:=congrArg (fun x:Ord false=>bf.repr x t) h
      simpa only [map_sum,map_smul,map_zero,Finsupp.finsetSum_apply,Finsupp.smul_apply,
        smul_eq_mul,Finsupp.zero_apply,Matrix.mulVec,dotProduct,M,chartMatrix,mul_comm,Pi.zero_apply] using st
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero mn eq) i
  let w (j:J):E:=(u j:E)
  have iw:LinearIndependent (Polynomial k) w:=iu.map' (Ord false).val.toLinearMap
    (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
  refine ⟨w,(LinearIndependent.iff_fractionRing (Polynomial k) (RatFunc k)).mp iw,fun i=>?_⟩
  have g0:twist 0 G=G:=by simp [twist]
  have hi: (B i).val∈transitionLattice (twist 0 G):=g0.symm ▸ (B i).property.2
  apply global_is_integral bf bi (u i).property
  simpa only [neg_zero,zpow_zero,one_mul] using (decode_infinity bf bi 0 _).mp hi
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedZeroDegree
section Merged_R6960MarkedConstantDescent
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
namespace Lower6960.MarkedEvaluation
open Polynomial Algebra Module Finset
open scoped Polynomial BigOperators
theorem splits_of_constant_basis {k F A H E I:Type} [Field k] [Field F] [Field A] [Field H]
    [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [IsAlgClosed A] [Fintype I]
    (j:F→+*H) (t:k→+*A) (n:A→+*H) (co:∀a,j (algebraMap k F a)=n (t a))
    (q:(Polynomial F)) (ir:Irreducible q) (b:PowerBasis F E) (root:aeval b.gen q=0)
    (w:Basis I F E) (ints:∀i,IsIntegral k (w i)) : (q.map j).Splits := by
  classical
  let p:=q.map j
  let Ω:=p.SplittingField
  let inc:=algebraMap H Ω
  let h:=inc.comp j
  letI : Algebra F Ω:=h.toAlgebra
  apply Polynomial.Splits.of_splits_map_of_injective inc.injective (SplittingField.splits p)
  intro r hr
  have qr:(q.map j).eval₂ inc r=0 := by
    have hroot:=(Polynomial.mem_roots'.mp hr).2
    rwa [Polynomial.IsRoot,Polynomial.eval_map] at hroot
  have py:q.eval₂ h r=0 := by rwa [eval₂_map] at qr
  have sm : aeval r (minpoly F b.gen)=0 := by
    rw [←minpoly.eq_of_irreducible ir root,aeval_def,eval₂_mul]
    exact mul_eq_zero_of_left py _
  let ψ:=b.lift r sm
  have cf: (inc.comp n).comp t=ψ.toRingHom.comp (algebraMap k E) := by
    ext a
    change inc (n (t a))=ψ (algebraMap k E a)
    rw [IsScalarTower.algebraMap_apply k F E,ψ.commutes,←co];rfl
  have member (i:I):ψ (w i)∈inc.range := by
    obtain ⟨u,um,uz⟩:=ints i
    have rt : ((u.map t).map (inc.comp n)).IsRoot (ψ (w i)) := by
      rw [Polynomial.IsRoot,Polynomial.eval_map,eval₂_map,cf]
      exact (Polynomial.hom_eval₂ u (algebraMap k E) ψ.toRingHom (w i)).symm.trans
        ((congrArg ψ.toRingHom uz).trans (map_zero _))
    obtain ⟨a,eq⟩:=(IsAlgClosed.splits (u.map t)).mem_range_of_isRoot ((um.map _).ne_zero) rt
    exact ⟨n a,eq⟩
  rw [←b.lift_gen r sm,←w.sum_repr b.gen,map_sum]
  apply inc.range.sum_mem;intro i _
  rw [Algebra.smul_def,map_mul,ψ.commutes]
  exact inc.range.mul_mem ⟨j (w.repr b.gen i),rfl⟩ (member i)
open K1_14 (L)
open MonicChart (Scalar ChartField)
open RetainedLinear (Fn Seed toSeed GeometricallyLinear)
open RetainedCompression (view ordinate Curve)
open scoped Lower6960.MarkedEvaluation
local instance (priority:=2200) descentScalarBase : Algebra Scalar ChartField:=RatFunc.instAlgebraOfPolynomial Scalar Scalar
def genericToFraction : ChartField≃+*Fn Scalar:=(IsLocalization.algEquiv (nonZeroDivisors (Polynomial Scalar)) ChartField (Fn Scalar)).toRingEquiv
theorem actual_geometric_of_constants {E I:Type} [Field E] [Algebra ChartField E] [Fintype I] [Nonempty I]
    (P:CurvatureSquares.Ordinate) (ir:Irreducible P) (pos:0<P.natDegree) (b:PowerBasis ChartField E)
    (root:aeval b.gen ((toSeed P).map (algebraMap (Polynomial Scalar) ChartField))=0)
    (w:I→E) (li:LinearIndependent ChartField w) (size:Fintype.card I=finrank ChartField E)
    (ints:∀i,IsIntegral Scalar (w i)) : GeometricallyLinear P := by
  let A:=AlgebraicClosure Scalar
  let c:=RetainedLinear.rationalConstants (F:=Scalar) (E:=A)
  let j:=c.comp genericToFraction.toRingHom
  let n: A→+*Fn A:=(RetainedLinear.incl A).comp Polynomial.C
  let B:=basisOfLinearIndependentOfCardEqFinrank li size
  have bEq (i:I):B i=w i:=congrFun (coe_basisOfLinearIndependentOfCardEqFinrank li size) i
  have fieldMap (p:(Polynomial Scalar)):genericToFraction (algebraMap (Polynomial Scalar) ChartField p)=RetainedLinear.incl Scalar p :=
    (IsLocalization.algEquiv (nonZeroDivisors (Polynomial Scalar)) ChartField (Fn Scalar)).commutes p
  have mapEq:j.comp (algebraMap (Polynomial Scalar) ChartField)=RetainedLinear.base (F:=Scalar) (E:=A) := by
    apply RingHom.ext;intro p
    change c (genericToFraction ((algebraMap (Polynomial Scalar) ChartField) p))=_
    rw [fieldMap];exact RetainedLinear.rationalConstants_incl p
  have co (a:Scalar):j (algebraMap Scalar ChartField a)=n (algebraMap Scalar A a) := by
    change j (RatFunc.C a)=_
    rw [←RatFunc.algebraMap_C]
    have eq:=DFunLike.congr_fun mapEq (Polynomial.C a)
    exact eq.trans (congrArg (RetainedLinear.incl A) (Polynomial.map_C (algebraMap Scalar A)))
  have pi:=RetainedLinear.toSeed_irreducible ir pos
  have qp:Irreducible ((toSeed P).map (algebraMap (Polynomial Scalar) ChartField)) :=
    (pi.isPrimitive (by rw [RetainedLinear.toSeed_degree];omega)).irreducible_iff_irreducible_map_fraction_map.mp pi
  have split:=splits_of_constant_basis j (algebraMap Scalar A) n co _ qp b root B (fun i=>bEq i ▸ ints i)
  rw [Polynomial.map_map,mapEq] at split
  exact split
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedConstantDescent
section Merged_R6960MarkedVerticalProfile
section Merged_R6960CollisionMarkedGenericCoordinates
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (Scalar ChartField)
open MonicFourChartDescent RetainedRestrictionTorus
open MarkedEvaluation (swapBase swap_x swap_z swap_constant)
open Polynomial CollisionTame LineEuler
open scoped Polynomial
open Lower6960.LineEuler (chartLocalization)
open Lower6960.CollisionMarked (lineEmbedding lineEmbedding_on_plane)
open Lower6960.CollisionMarked (outerField outer_CC outer_X outer_CX)
private def orientField (j:Bool) : ChartField→+*ChartField :=
  if j then RingHom.id _ else swapBase.toRingHom
private theorem orient_const (j:Bool) (r:L) :
    orientField j (constants r)=constants r := by
  cases j
  · exact swap_constant r
  · rfl
private theorem orient_seed (j:Bool) : orientField j scalarCoordinate=coordinate j := by
  cases j
  · exact swap_z
  · rfl
private theorem orient_line (j:Bool) : orientField j RatFunc.X=coordinate (!j) := by
  cases j
  · exact swap_x
  · rfl
private theorem embedding_coefficients (j:Bool) :
    (Lower6960.CollisionMarked.lineEmbedding j false).comp Polynomial.C=
      (orientField j).comp RatFunc.C := by
  let U := (Polynomial L)
  let A := PlaneRing L
  let R := GenericLine L
  let d := algebraMap U Scalar
  have poly : (Lower6960.CollisionMarked.outerField j false).comp Polynomial.C=
      ((orientField j).comp RatFunc.C).comp d := by
    apply Polynomial.ringHom_ext
    · intro r
      change Lower6960.CollisionMarked.outerField j false (Polynomial.C (Polynomial.C r))=
        orientField j (constants r)
      rw [Lower6960.CollisionMarked.outer_CC,orient_const]
    · change Lower6960.CollisionMarked.outerField j false (Polynomial.C Polynomial.X)=
        orientField j scalarCoordinate
      rw [Lower6960.CollisionMarked.outer_CX,orient_seed]
  apply IsFractionRing.ringHom_ext (A:=U)
  intro a
  change Lower6960.CollisionMarked.lineEmbedding j false (Polynomial.C (d a))=
    orientField j (RatFunc.C (d a))
  have h : (Polynomial.C (d a):R)=(Polynomial.C a:A).map d := (map_C d).symm
  rw [h]
  have q := Lower6960.CollisionMarked.lineEmbedding_on_plane j false (Polynomial.C a)
  have e := DFunLike.congr_fun poly a
  exact q.trans e
theorem genericLaurent_coordinates (j:Bool) :
    (genericPlaneField j).toRingHom.comp (genericLaurent L)=
      (orientField j).comp (Horner.rationalLaurent (k:=Scalar)) := by
  let A := GenericLine L
  let R := Laurent Scalar
  let S := Submonoid.powers (Polynomial.X:A)
  let : Algebra A R := (chartEmbedding (k:=Scalar) false).toRingHom.toAlgebra
  let : IsLocalization S R := Lower6960.LineEuler.chartLocalization false
  apply IsLocalization.ringHom_ext S
  apply Polynomial.ringHom_ext
  · intro r
    change (Lower6960.CollisionMarked.lineEmbedding j false) (Polynomial.C r)=
      orientField j (Horner.rationalLaurent (chartEmbedding false (Polynomial.C r)))
    rw [show Horner.rationalLaurent (chartEmbedding false (Polynomial.C r))=
      algebraMap (Polynomial Scalar) ChartField (Polynomial.C r) from
        DFunLike.congr_fun Horner.rationalLaurent_finite _,RatFunc.algebraMap_C]
    exact DFunLike.congr_fun (embedding_coefficients j) r
  · change (Lower6960.CollisionMarked.lineEmbedding j false) (Polynomial.X:A)=
      orientField j (Horner.rationalLaurent (chartEmbedding false (Polynomial.X:A)))
    rw [show Horner.rationalLaurent (chartEmbedding false (Polynomial.X:A))=
      algebraMap (Polynomial Scalar) ChartField Polynomial.X from
        DFunLike.congr_fun Horner.rationalLaurent_finite _,RatFunc.algebraMap_X,orient_line]
    have hx := Lower6960.CollisionMarked.lineEmbedding_on_plane j false (Polynomial.X:PlaneRing L)
    change Lower6960.CollisionMarked.lineEmbedding j false
      ((Polynomial.X:PlaneRing L).map (algebraMap (Polynomial L) Scalar))=_ at hx
    rw [map_X,Lower6960.CollisionMarked.outer_X] at hx
    exact hx
variable {E:Type} [Field E] [Algebra ChartField E]
theorem generic_algebra_vertical :
    genericLineAlgebra (E:=E) true=Horner.rationalLaurentAlgebra (k:=Scalar) (E:=E) := by
  unfold genericLineAlgebra Horner.rationalLaurentAlgebra
  apply congrArg RingHom.toAlgebra
  apply RingHom.ext
  intro r
  exact congrArg (algebraMap ChartField E) (DFunLike.congr_fun (genericLaurent_coordinates true) r)
theorem generic_algebra_horizontal :
    genericLineAlgebra (E:=E) false=
      (((algebraMap ChartField E).comp swapBase.toRingHom).comp
        (Horner.rationalLaurent (k:=Scalar))).toAlgebra := by
  unfold genericLineAlgebra
  apply congrArg RingHom.toAlgebra
  apply RingHom.ext
  intro r
  exact congrArg (algebraMap ChartField E) (DFunLike.congr_fun (genericLaurent_coordinates false) r)
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedGenericCoordinates
end Merged_R6960MarkedVerticalProfile
section Merged_R6960MarkedAllLabels
section Merged_R6960MarkedAllLabels
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open RetainedTwistedRestriction RetainedSurfaceClass CollisionMarked NormalizedFiber Polynomial Finset Module Submodule
open scoped Polynomial BigOperators Lower6960.MarkedEvaluation Lower6960.RetainedSurfaceClass
variable {E:Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
theorem all_labels [DecidableEq L] (p:ℕ) [CharP L p] [CharP Scalar p] (P:CurvatureSquares.Ordinate)
    (pn:projectedRaw P≠0) (lo:3≤P.natDegree) (hi:P.natDegree<p) (v:ℕ) (vp:0<v)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root:let : Algebra (Plane L) E:=axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (s t:ℕ) (positive:0<s) (tame:2*s<p) (tariff:t≤(P.natDegree-1)*v) (surface:Budget E (s-1) (s+s*t))
    (δf δi:Plane L) (nf:δf≠0) (ni:δi≠0)
    (df:axisDiscriminant (E:=E) false=Ideal.span {δf}) (di:axisDiscriminant (E:=E) true=Ideal.span {δi})
    (xc:CurvatureSquares.height δf≤2*s) (zc:δf.natDegree≤2*t) (tail:((Bivariate.swap δi).trailingCoeff).natDegree≤2*t)
    (S:Finset L) (word:L → Polynomial L) (mark:∀z∈S,RetainedCompression.MarkedFiber P z (word z))
    (vertical:∀(U:Finset L)(m:ℕ)(v:Fin m→E),(∀j,controlled E (s-1) U (v j))→
      finrank Scalar (span Scalar (Set.range v))+s≤P.natDegree*s) :
    S.card≤rate P.natDegree*v+(P.natDegree-1)*P.natDegree := by
  classical
  let B:=(Bivariate.swap δi).trailingCoeff
  have bn:B≠0 := trailingCoeff_nonzero_iff_nonzero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr ni)
  let D:=(Polynomial.X:(Polynomial L))*B
  have dn:D≠0:=mul_ne_zero Polynomial.X_ne_zero bn
  let bad:=D.roots.toFinset
  let U:=S\bad
  have valid (z:L) (hz:z∈U) : z≠0 ∧ B.eval z≠0 := by
    have no:= (Finset.mem_sdiff.mp hz).2
    have noeval:D.eval z≠0:=fun h=>no (Multiset.mem_toFinset.mpr ((mem_roots dn).mpr h))
    rw [show D=Polynomial.X*B from rfl,eval_mul,eval_X] at noeval
    exact mul_ne_zero_iff.mp noeval
  have good:=actual_good_count (E:=E) p P pn (by omega) hi b dim root s t positive tame surface δf δi nf ni df di xc zc U
    (fun z hz=>(valid z hz).1) word (fun z hz=>mark z (Finset.mem_sdiff.mp hz).1)
    (fun z hz=>(valid z hz).2) (vertical U)
  have exceptions:bad.card≤1+2*t :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by
      rw [show D=Polynomial.X*B from rfl,natDegree_mul Polynomial.X_ne_zero bn,natDegree_X]
      exact Nat.add_le_add_left tail 1))
  have combined : S.card≤9*P.natDegree*t+P.natDegree*(P.natDegree-1)+(1+2*t) :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add good exceptions)
  let e:=P.natDegree
  have base:1≤(2*e-1)*v:=Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by dsimp [e];omega) vp.ne')
  have rate_eq:rate e=(9*e+2)*(e-1)+(2*e-1) := by unfold rate;omega
  have charge:9*e*t+e*(e-1)+(1+2*t)=(9*e+2)*t+1+(e-1)*e := by ring
  change S.card≤rate e*v+(e-1)*e
  change S.card≤9*e*t+e*(e-1)+(1+2*t) at combined
  rw [charge] at combined
  rw [rate_eq,Nat.add_mul,Nat.mul_assoc]
  exact combined.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ tariff) base) _)
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedAllLabels
end Merged_R6960MarkedAllLabels
section Merged_R6960MarkedProtocol
section Merged_R6960CollisionMarkedRootTransport
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (Scalar ChartField)
open NormalizedFiber RetainedSurfaceClass MonicChartProbes Polynomial
open scoped Polynomial Lower6960.MonicChart
open Lower6960.MonicChartProbes (planeMap_finite)
variable {E:Type} [Field E] [Algebra ChartField E]
theorem projected_root_of_seed (P:CurvatureSquares.Ordinate) (α:E)
    (root : aeval α ((RetainedLinear.toSeed P).map (algebraMap (Polynomial Scalar) ChartField))=0) :
    let : Algebra (Plane L) E := axisPlaneAlgebra false
    aeval α (projectedRaw P)=0 := by
  let A := Plane L
  let : Algebra A E := axisPlaneAlgebra false
  let i := Polynomial.mapRingHom (algebraMap (Polynomial L) Scalar)
  let j := algebraMap (Polynomial Scalar) ChartField
  let k := algebraMap ChartField E
  have co : (algebraMap A E).comp (Bivariate.swap (R:=L)).toRingHom=
      (k.comp j).comp i := by
    apply RingHom.ext
    intro p
    change k ((oriented true false (Bivariate.swap p)):ChartField)=k (j (i p))
    have x : ((oriented true false (Bivariate.swap p)):ChartField)=
        planeMap (false,false) p := by
      change planeMap (false,false) (Bivariate.swap (Bivariate.swap p))=_
      rw [Bivariate.swap_swap_apply]
    rw [x,Lower6960.MonicChartProbes.planeMap_finite]
    rfl
  change (P.map Bivariate.swap.toRingHom).eval₂ (algebraMap A E) α=0
  rw [eval₂_map,co]
  change ((P.map i).map j).eval₂ k α=0 at root
  rw [eval₂_map,eval₂_map] at root
  exact root
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedRootTransport
end Merged_R6960MarkedProtocol
end
end UnitLegacyPart240

section UnitLegacyPart246
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

/- The quotient multiplication and global Hilbert function step in
   VolumeStep73 (LegacyPart002) are adapted from Jet4_Bezout5D. -/
/- Chart lemmas for the expanded horizontal degree interval.
Adapted from the inherited chart proofs in Z6969Pack0422. -/
-- Adapted from the promoted lower-track proof at 2a99570fe043b6dabeac1e52f807826c8859d717.

section
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace Lower6960.MonicChartProbes
noncomputable section
open K1_14 (L)
open Polynomial
open MonicChart (ChartField Scalar)
open MonicFourChartDescent (constants)
open RetainedCompression (Curve ordinate view)
open scoped Polynomial Lower6960.MonicChart
set_option backward.isDefEq.respectTransparency.types false
variable {E:Type*} [Field E] [Algebra ChartField E]
theorem actual_separable_dense
    (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate) (hi : f.degreeOf ordinate<74)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0) :
    Algebra.IsSeparable ChartField E := by
  classical
  let : FiniteDimensional ChartField E := basis.finite
  let : Algebra (Polynomial Scalar) E := ((algebraMap ChartField E).comp (algebraMap (Polynomial Scalar) ChartField)).toAlgebra
  let : IsScalarTower (Polynomial Scalar) ChartField E :=
    IsScalarTower.of_algebraMap_eq (R:=(Polynomial Scalar)) (S:=ChartField) (A:=E) fun _=>rfl
  have root_in_tower : aeval basis.gen (RetainedLinear.toSeed (view f))=0 := by
    rw [aeval_map_algebraMap] at root
    exact root
  have small : Module.finrank ChartField E<K1.p := by
    rw [Lower6960.MonicChart.root_finrank f ir lo basis root_in_tower]
    exact hi.trans (by decide +kernel)
  constructor
  intro x
  have integ : IsIntegral ChartField x := Algebra.IsIntegral.isIntegral x
  let : CharP ChartField K1.p := charP_of_injective_ringHom constants.injective K1.p
  exact (separable_iff_derivative_ne_zero (minpoly.irreducible integ)).mpr
    (CurvatureSquares.derivative_ne_zero_of_natDegree_pos_lt_char K1.p _ (minpoly.natDegree_pos integ)
      ((minpoly.natDegree_le x).trans_lt small))
end
end Lower6960.MonicChartProbes
section Z6969Source0422
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MonicChartProbes
noncomputable section
open Polynomial Algebra
open K1_14 (L)
open MonicChart (ChartField Scalar)
open ChartSections (Chart)
open MonicFourChartDescent (baseChart constants)
open RetainedCompression (Curve ordinate view)
open scoped Polynomial Lower6960.MonicChart Lower6960.MonicChartProbes
variable {E:Type*} [Field E] [Algebra ChartField E]
theorem actual_integral_iff_finite_traces_dense
    (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate) (hi : f.degreeOf ordinate<74)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0) :
    ∃ probes : Chart → Finset E, ∀ s (x : E), IsIntegral (baseChart s) x ↔
      ∀ d∈probes s, Algebra.trace ChartField E (d*x) ∈ baseChart s := by
  classical
  let : FiniteDimensional ChartField E := basis.finite
  have : Algebra.IsSeparable ChartField E := actual_separable_dense f ir lo hi basis root
  have test (s : Chart) : ∃ probes : Finset E, ∀ x : E, IsIntegral (baseChart s) x ↔
      ∀ d∈probes, Algebra.trace ChartField E (d*x) ∈ baseChart s := by
    obtain ⟨probes,h⟩ := ChartTraceTests.integral_iff_finite_traces (baseChart s) ChartField E
    refine ⟨probes,?_⟩
    intro x
    rw [h]
    have mem (t : ChartField) : t ∈ (1 : Submodule (baseChart s) ChartField) ↔ t ∈ baseChart s := by
      rw [Submodule.mem_one]
      exact ⟨fun ⟨v,eq⟩=>eq ▸ v.property,fun inside=>⟨⟨t,inside⟩,rfl⟩⟩
    simp only [mem,mul_comm x]
  choose probes ok using test
  exact ⟨probes,ok⟩
end
end Lower6960.MonicChartProbes
end
section Merged_R6960ChartGlobalTests
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.ChartGlobalTests
open MonicChart MonicFourChartDescent ChartSections ChartOverlapTests Algebra
open scoped Lower6960.MonicChartProbes
open Polynomial
open K1_14 (L)
open RetainedCompression (Curve ordinate view)
variable {E : Type*} [Field E] [Algebra ChartField E]
theorem simultaneous_tests_dense (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (hi : f.degreeOf ordinate<74) (b : PowerBasis ChartField E)
    (root : aeval b.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0) :
    ∃ n D : ℕ, ∃ P : E →ₗ[ChartField] (Fin n → ChartField), ∀ s (x : E),
      IsIntegral (baseChart s) x ↔ ∀ j, P x j / frame D D s ∈ baseChart s := by
  classical
  let : FiniteDimensional ChartField E := b.finite
  have : Algebra.IsSeparable ChartField E := MonicChartProbes.actual_separable_dense f ir lo hi b root
  obtain ⟨T,tests⟩ := MonicChartProbes.actual_integral_iff_finite_traces_dense f ir lo hi b root
  let J := (s : Chart) × ↥(T s)
  let ell (j:J) := traceForm ChartField E j.2.val
  have regular (j:J) (x:E) (h:IsIntegral (baseChart j.1) x) : ell j x∈baseChart j.1 :=
    (tests j.1 x).mp h j.2 j.2.property
  have existsBound (a : Chart×J) : ∃ N : ℕ, ∀ x : E, IsIntegral (baseChart a.1) x →
      boundary a.1 a.2.1^N*ell a.2 x∈baseChart a.1 := by
    let := IsIntegralClosure.finite (baseChart a.1) ChartField E (integralClosure (baseChart a.1) E)
    exact uniform_transfer a.2.1 a.1 (ell a.2) (regular a.2)
  choose bound works using existsBound
  let D:=Finset.univ.sup bound
  let reindex := (Fintype.equivFin J).symm
  let P := LinearMap.pi (fun j : Fin (Fintype.card J) =>
    frame D D (reindex j).1 • ell (reindex j))
  refine ⟨Fintype.card J,D,P,fun s x => ⟨?_,?_⟩⟩
  · intro int i
    let j:=reindex i
    have le : bound (s,j)≤D := Finset.le_sup (f:=bound) (Finset.mem_univ _)
    change frame D D j.1 * ell j x / frame D D s∈baseChart s
    rw [mul_div_right_comm,frame_ratio,←Nat.sub_add_cancel le,pow_add,mul_assoc]
    exact (baseChart s).mul_mem ((baseChart s).pow_mem (boundary_mem s j.1) _) (works (s,j) x int)
  · intro hx
    apply (tests s x).mpr
    intro d hd
    let j : J:=⟨s,⟨d,hd⟩⟩
    obtain ⟨i,eq⟩:= reindex.surjective j
    have val:=hx i
    change frame D D (reindex i).1*ell (reindex i) x / frame D D s∈baseChart s at val
    rw [eq] at val
    simpa only [j,mul_div_right_comm,div_self (frame_ne D D s),one_mul,ell,traceForm_apply] using val
end Lower6960.ChartGlobalTests
end
end Merged_R6960ChartGlobalTests
section Merged_R6960RetainedChartGluing
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedChartGluing
open ChartSections (Chart)
open MonicChart MonicFourChartDescent MonicScalarCorrection ChartGlobalTests
open RetainedCompression (Curve ordinate view height)
open Polynomial
open K1_14 (L)
open Lower6960.MonicFourChartDescent (finite_inclusion infinity_inclusion)
private theorem frame_add (a b D : ℕ) (s : Chart) :
    frame (a+D) (b+D) s=frame a b s*frame D D s := by
  simp only [frame,pow_add]; ring
variable {E : Type*} [Field E] [Algebra ChartField E]
theorem high_twist_dense (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (hi : f.degreeOf ordinate<74) (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0) :
    ∃ H : ℕ, ∀ a b, H<a → H<b →
      ∀ u : Chart→E, Compatible a b u → ∃ c, Correction a b u c := by
  classical
  obtain ⟨n,D,P,tests⟩:=simultaneous_tests_dense f ir lo hi basis root
  let deq : DecidableEq ChartField := Classical.decEq _
  let : DecidableEq (RatFunc Scalar) := deq
  obtain ⟨k,image⟩:=@ChartImage.eventually_in_subspace Scalar (Fin n) _ _ deq (LinearMap.range P)
  refine ⟨k+D,fun a b ha hb u compatible => ?_⟩
  let i:=a-D
  let j:=b-D
  have ia : i+D=a := Nat.sub_add_cancel (by omega)
  have jb : j+D=b := Nat.sub_add_cancel (by omega)
  have ik : k < i := by dsimp [i]; omega
  have jpos : 0<j := by dsimp [j]; omega
  have frames (s) : frame a b s=frame i j s*frame D D s := by
    simpa only [ia,jb] using frame_add i j D s
  have transport (r : Fin n) : ScalarCompatible i j (fun s=>P (u s) r) := by
    intro s t
    let proj:= (LinearMap.proj r).comp P
    let test:= (frame D D s)⁻¹ • proj
    have regular (x:E) (hx:IsIntegral (baseChart s) x) : test x∈baseChart s := by
      simpa only [test,proj,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
        smul_eq_mul,div_eq_mul_inv,mul_comm] using (tests s x).mp hx r
    have m:=overlap_test s t test regular _ (compatible s t)
    change test (algebraMap ChartField E (frame a b s)*(u s-u t))∈_ at m
    rw [←Algebra.smul_def,map_smul,smul_eq_mul] at m
    change frame a b s*((frame D D s)⁻¹ * P (u s-u t) r)∈_ at m
    rw [frames,mul_assoc,←mul_assoc (frame D D s),mul_inv_cancel₀ (frame_ne _ _ _),one_mul,
      map_sub,Pi.sub_apply] at m
    exact m
  choose c sol using fun r => scalar_correction i j (by omega) jpos _ (transport r)
  have inField : c∈LinearMap.range P := by
    apply image i ik c (P (u (false,false))) (P (u (true,false))) ⟨_,rfl⟩ ⟨_,rfl⟩
    · intro r
      have h:=Lower6960.MonicFourChartDescent.finite_inclusion (sol r (false,false))
      simpa [frame] using (algebraMap (Polynomial Scalar) ChartField).range.neg_mem h
    · intro r
      have h:=@Lower6960.MonicFourChartDescent.infinity_inclusion deq _ (sol r (true,false))
      obtain ⟨v,eq⟩:=h
      have val : (v:ChartField)=RatFunc.X^i*(P (u (true,false)) r-c r) := by simpa [frame] using eq
      have vin : -(v:ChartField) ∈ @Infinity Scalar _ deq :=
        (@Infinity Scalar _ deq).toSubring.neg_mem v.property
      rw [val] at vin
      simpa only [←mul_neg,neg_sub] using vin
  obtain ⟨v,pv⟩:=inField
  refine ⟨v,fun s => (tests s _).mpr (fun r => ?_)⟩
  rw [←Algebra.smul_def,map_smul,map_sub,pv,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,frames,
    mul_right_comm,mul_div_cancel_right₀ _ (frame_ne D D s)]
  exact sol r s
end Lower6960.RetainedChartGluing
end
end Merged_R6960RetainedChartGluing
section Merged_R6960RetainedGoodCrossing
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedCrossingBasis
open Module Algebra Matrix Polynomial
open scoped TensorProduct BigOperators Polynomial
open K1_14 (L)
open MonicChart (ChartField Scalar)
open MonicFourChartDescent (baseChart)
open MonicChartProbes (planeEquiv)
open scoped Lower6960.MonicChartProbes
open RetainedCompression (Curve ordinate view)
open Lower6960.MonicChart (root_finrank)
private theorem away_coordinate (P : (Polynomial L)) (pn : P≠0) :
    ∃ a:L, a≠0 ∧ P.eval a≠0 := by
  classical
  obtain ⟨a,ha⟩:=Infinite.exists_notMem_finset (insert 0 P.roots.toFinset)
  exact ⟨a,fun z=>ha (z ▸ Finset.mem_insert_self ..),
    fun v=>ha (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((mem_roots pn).mpr v)))⟩
theorem actual_good_lines_dense {E : Type} [Field E] [Algebra ChartField E]
    (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate) (hi : f.degreeOf ordinate<74)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0) :
    let A:=baseChart (false,false)
    let eqv:= (planeEquiv (false,false)).symm.toRingHom
    ∃ x z:L, x≠0 ∧ z≠0 ∧ ∀ (k : Type) [Field k] (φ : A →+* k),
      ((RingHom.ker φ) ≤ RingHom.ker (((evalRingHom x).comp (mapRingHom (evalRingHom z))).comp eqv)) →
      letI := φ.toAlgebra
      Nonempty (Basis (Fin (f.degreeOf ordinate)) k (k ⊗[A] Order A E)) ∧
        IsReduced (k ⊗[A] Order A E) := by
  classical
  let A:=baseChart (false,false)
  let : FiniteDimensional ChartField E := basis.finite
  have : Algebra.IsSeparable ChartField E := MonicChartProbes.actual_separable_dense f ir lo hi basis root
  let : Algebra (Polynomial Scalar) E := ((algebraMap ChartField E).comp (algebraMap (Polynomial Scalar) ChartField)).toAlgebra
  let : IsScalarTower (Polynomial Scalar) ChartField E := IsScalarTower.of_algebraMap_eq
    (R:=(Polynomial Scalar)) (S:=ChartField) (A:=E) fun _=>rfl
  have deg : finrank ChartField E=f.degreeOf ordinate := Lower6960.MonicChart.root_finrank f ir lo basis
    (by rw [aeval_map_algebraMap] at root; exact root)
  obtain ⟨g,nz,openSet⟩:=good_open A ChartField E
  let P := (planeEquiv (false,false)).symm g
  have pn : P≠0 := (map_ne_zero_iff _ (planeEquiv (false,false)).symm.injective).mpr nz
  obtain ⟨z,zn,goodZ⟩:=away_coordinate P.leadingCoeff (leadingCoeff_ne_zero.mpr pn)
  let Q := P.map (evalRingHom z)
  have qn : Q≠0 := by
    intro zero
    have van:=congrArg (fun h:(Polynomial L)=>h.coeff P.natDegree) zero
    exact goodZ (by simpa only [Q,coeff_map,coeff_natDegree,coeff_zero,coe_evalRingHom] using van)
  obtain ⟨x,xn,goodX⟩:=away_coordinate Q qn
  refine ⟨x,z,xn,zn,fun k _ φ le => ?_⟩
  have pass : φ g≠0 := by
    intro zero
    have bad:=le (RingHom.mem_ker.mpr zero)
    exact goodX bad
  simpa only [deg] using openSet k φ pass
end Lower6960.RetainedCrossingBasis
end
end Merged_R6960RetainedGoodCrossing
section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedSurfaceClass
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent MonicChartProbes ChartOverlapTests RetainedRestrictionTorus
open Polynomial Module Algebra
open RetainedCompression (Curve ordinate view)
open scoped Lower6960.RetainedSurfaceClass Polynomial TensorProduct
variable (E : Type) [Field E] [Algebra ChartField E]
theorem actual_crossing_dense (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (hi : f.degreeOf ordinate<74) (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial MonicChart.Scalar) ChartField))=0) :
    ∃ x z:L,x≠0 ∧ z≠0 ∧ Nonempty (Basis (Fin (f.degreeOf ordinate)) L (Crossing E x z)) ∧
      IsReduced (Crossing E x z) := by
  obtain ⟨x,z,nx,nz,good⟩:=RetainedCrossingBasis.actual_good_lines_dense f ir lo hi basis root
  letI := (point x z).toRingHom.toAlgebra
  obtain ⟨⟨B⟩,reduced⟩:=good L (point x z).toRingHom le_rfl
  let e:=crossingEquiv E x z nx nz
  refine ⟨x,z,nx,nz,⟨B.map e.symm.toLinearEquiv⟩,?_⟩
  constructor
  intro a ha
  exact e.injective ((ha.map e.toRingHom).eq_zero.trans (map_zero e).symm)
end
end Lower6960.RetainedSurfaceClass
end
end Z6969Source0422
section Merged_R6960CollisionMarkedHorizontalHorner
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (Scalar ChartField)
open RetainedCompression (Curve ordinate parameter view view_y view_z)
open RetainedSurfaceClass (Crossing chartImage transition)
open MarkedEvaluation (swapBase)
open Polynomial Module LineEuler
open scoped Polynomial Lower6960.MonicChart Lower6960.RetainedSurfaceClass
open Lower6960.MarkedEvaluation (swap_plane)
open Lower6960.MonicChartProbes (planeMap_finite)
open Lower6960.MonicChart (root_finrank)
variable {E : Type} [Field E] [original : Algebra ChartField E]
@[instance_reducible] private def horizontalFieldAlgebra : Algebra ChartField E :=
  ((algebraMap ChartField E).comp swapBase.toRingHom).toAlgebra
private theorem horizontalSeedRoot (P : CurvatureSquares.Ordinate) (y : E)
    (root : aeval y ((RetainedLinear.toSeed P).map (algebraMap (Polynomial Scalar) ChartField))=0) :
    let : Algebra ChartField E := horizontalFieldAlgebra (E:=E)
    aeval y ((RetainedLinear.toSeed (projectedRaw P)).map (algebraMap (Polynomial Scalar) ChartField))=0 := by
  let k := algebraMap ChartField E
  let j := algebraMap (Polynomial Scalar) ChartField
  let c := Polynomial.mapRingHom (algebraMap (Polynomial L) Scalar)
  let a := horizontalFieldAlgebra (E:=E)
  let : Algebra ChartField E := a
  have coordinate : (((k.comp swapBase.toRingHom).comp j).comp c).comp Bivariate.swap.toRingHom =
      (k.comp j).comp c := by
    apply RingHom.ext
    intro p
    have pmap (q : PlaneConstants.Plane L) :
        MonicChartProbes.planeMap (false,false) q=j (c q) :=
      DFunLike.congr_fun Lower6960.MonicChartProbes.planeMap_finite q
    change k (swapBase (j (c (Bivariate.swap p))))=k (j (c p))
    rw [←pmap,Lower6960.MarkedEvaluation.swap_plane,Bivariate.swap_swap_apply,pmap]
  change (((P.map Bivariate.swap.toRingHom).map c).map j).eval₂ (k.comp swapBase.toRingHom) y=0
  rw [eval₂_map,eval₂_map,eval₂_map,coordinate]
  change ((P.map c).map j).eval₂ k y=0 at root
  rwa [eval₂_map,eval₂_map] at root
private theorem horizontalMinpolyDegree (b : PowerBasis ChartField E) :
    let y := b.gen
    let n := b.dim
    let : Algebra ChartField E := horizontalFieldAlgebra (E:=E)
    (minpoly ChartField y).natDegree=n := by
  let y := b.gen
  let n := b.dim
  have oldInt : Algebra.IsIntegral ChartField E := by
    let : FiniteDimensional ChartField E := b.finite
    infer_instance
  let mp := minpoly ChartField y
  have md : mp.natDegree=n := b.natDegree_minpoly
  let a := horizontalFieldAlgebra (E:=E)
  let : Algebra ChartField E := a
  have co : a.algebraMap.comp swapBase.symm.toRingHom =
      (RingEquiv.refl E).toRingHom.comp original.algebraMap := by
    apply RingHom.ext
    intro x
    change original.algebraMap (swapBase (swapBase.symm x))=original.algebraMap x
    rw [swapBase.apply_symm_apply]
  have eq : mp.map swapBase.symm.toRingHom=minpoly ChartField y :=
    @minpoly.map_eq_of_equiv_equiv ChartField _ ChartField E E _ _ _ _ _ _
      original a oldInt swapBase.symm (RingEquiv.refl E) co y
  change (minpoly ChartField y).natDegree=n
  rw [←eq]
  exact (natDegree_map_eq_of_injective (f:=swapBase.symm.toRingHom) swapBase.symm.injective mp).trans md
private theorem horner_of_degree
    (Q : (Polynomial (Polynomial Scalar))) (v : ℕ) (pos : 0<Q.natDegree)
    (width : ∀ i, (Q.coeff i).natDegree≤v) (y : E)
    (root : aeval y (Q.map (algebraMap (Polynomial Scalar) ChartField))=0)
    (mindeg : (minpoly ChartField y).natDegree=Q.natDegree) {n : ℕ}
    (size : n=Q.natDegree)
    (af : let : Algebra (Laurent Scalar) E := Horner.rationalLaurentAlgebra
          Basis (Fin n) (Polynomial Scalar) (chartOrder (k:=Scalar) (E:=E) false))
    (ai : let : Algebra (Laurent Scalar) E := Horner.rationalLaurentAlgebra
          Basis (Fin n) (Polynomial Scalar) (chartOrder (k:=Scalar) (E:=E) true))
    (t : ℕ)
    (det : let : Algebra (Laurent Scalar) E := Horner.rationalLaurentAlgebra
           (normalizedTransition af ai).det.degree=((-(t:ℤ):ℤ):WithBot ℤ)) :
    t≤(Q.natDegree-1)*v := by
  subst n
  let : Algebra (Laurent Scalar) E := Horner.rationalLaurentAlgebra
  obtain ⟨d,dd,cap⟩ := Horner.actual_horner_budget Q v pos width y root mindeg af ai
  rw [det] at dd
  have de : d=-(t:ℤ) := (WithBot.coe_injective dd).symm
  rw [de,neg_neg,←Int.natCast_mul] at cap
  exact_mod_cast cap
theorem actual_horizontal_horner_dense
    (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate) (hi : f.degreeOf ordinate<74)
    (b : PowerBasis ChartField E)
    (root : aeval b.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0)
    (x z : L) (nx : x≠0) (nz : z≠0)
    [IsReduced (Crossing E x z)] [FiniteDimensional L (Crossing E x z)]
    (p : ℕ) [CharP L p] (small : finrank L (Crossing E x z)<p)
    {m : ℕ} (xf : Basis (Fin m) (Polynomial L) (chartImage E false x false))
    (xi : Basis (Fin m) (Polynomial L) (chartImage E false x true))
    (t : ℕ) (dt : (transition E false x nx xf xi).det.degree=((-(t:ℤ):ℤ):WithBot ℤ)) :
    t≤(f.degreeOf ordinate-1)*f.degreeOf parameter := by
  let : FiniteDimensional ChartField E := b.finite
  let : Algebra.IsSeparable ChartField E := MonicChartProbes.actual_separable_dense f ir lo hi b root
  let : Algebra (Polynomial Scalar) E := ((algebraMap ChartField E).comp (algebraMap (Polynomial Scalar) ChartField)).toAlgebra
  let : IsScalarTower (Polynomial Scalar) ChartField E :=
    IsScalarTower.of_algebraMap_eq (R:=(Polynomial Scalar)) (S:=ChartField) (A:=E) fun _=>rfl
  have root' : aeval b.gen (RetainedLinear.toSeed (view f))=0 := by
    rw [aeval_map_algebraMap] at root
    exact root
  have rank := Lower6960.MonicChart.root_finrank f ir lo b root'
  have dim : b.dim=f.degreeOf ordinate := b.finrank.symm.trans rank
  let Q := RetainedLinear.toSeed (projectedRaw (view f))
  have deg : Q.natDegree=f.degreeOf ordinate :=
    (RetainedLinear.toSeed_degree _).trans ((projectedRaw_degree _).trans (view_y f))
  have pos : 0<Q.natDegree := by rw [deg]; omega
  have width (i : ℕ) : (Q.coeff i).natDegree≤f.degreeOf parameter := by
    change ((((projectedRaw (view f)).map (mapRingHom (RetainedLinear.incl L))).coeff i)).natDegree≤_
    rw [coeff_map]
    change (((projectedRaw (view f)).coeff i).map (RetainedLinear.incl L)).natDegree≤_
    apply natDegree_map_le.trans
    have h := (CurvatureSquares.coeff_caps (view f) i).2
    rw [view_z] at h
    change (Bivariate.swap ((view f).coeff i)).natDegree≤f.degreeOf parameter at h
    rw [projectedRaw,coeff_map]
    change (Bivariate.swap ((view f).coeff i)).natDegree≤f.degreeOf parameter
    exact h
  have fr := generic_measure_eq_native (E:=E) false x z nx nz p small xf xi t dt
  rw [generic_algebra_horizontal] at fr
  have hroot := horizontalSeedRoot (view f) b.gen root
  let y := b.gen
  have md := horizontalMinpolyDegree b
  let : Algebra ChartField E := horizontalFieldAlgebra (E:=E)
  let : Algebra (Laurent Scalar) E := Horner.rationalLaurentAlgebra
  obtain ⟨af,ai,da⟩ := fr
  have mindeg : (minpoly ChartField y).natDegree=Q.natDegree := md.trans (dim.trans deg.symm)
  have cap := horner_of_degree Q (f.degreeOf parameter) pos width y
    hroot mindeg (rank.trans deg.symm) af ai t da
  rwa [deg] at cap
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedHorizontalHorner
end

section
set_option maxHeartbeats 2000000
noncomputable section
namespace Lower6960.ShortOde
open Polynomial Finset K1 K1_14 K1_14_2_2_2_1
def embed : K[X] →ₐ[K] FX where
  toRingHom := (algebraMap (Polynomial L) FX).comp (mapRingHom (algebraMap K L))
  commutes' z := by
    change algebraMap (Polynomial L) FX ((C z).map (algebraMap K L)) = _
    rw [map_C]
    rfl
theorem embed_injective : Function.Injective embed :=
  (IsFractionRing.injective (Polynomial L) FX).comp
    (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective)
theorem view_eval (Q : Seeds) (z : K) :
    (frobeniusGraph p Q).eval (algebraMap K FX z) = graphEval z Q := by
  let t := seedEmbedding z
  have h : (Polynomial.evalRingHom t).comp (frobeniusGraph (F:=FX) p).toRingHom =
      MvPolynomial.eval ![t,t^p] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [frobeniusGraph]
    · intro i
      fin_cases i <;> simp [frobeniusGraph]
  exact RingHom.congr_fun h Q
private theorem linear_form {R : Type} [CommRing R] (P : R[X]) (h : P.natDegree ≤ 1) :
    P = C (P.coeff 0) + C (P.coeff 1) * (Polynomial.X : R[X]) := by
  simpa [Finset.sum_range_succ] using
    (P.as_sum_range_C_mul_X_pow' (n:=2) (by omega))
private theorem slope_form {G : Jet} (jg : jetDegree G ≤ 1) :
    G.coeff 1 = C ((G.coeff 1).coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  apply Nat.eq_zero_of_le_zero
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  by_contra nz
  have h := (jetDegree_le _ _).mp jg 1 r nz
  omega
theorem jet_equation {G : Jet} (jg : jetDegree G ≤ 1) (ng : G.natDegree = 1)
    {P : K[X]} {z : K} (zero : jetAt G z P = 0) :
    equation embed (frobeniusGraph p ((G.coeff 1).coeff 0))
      (frobeniusGraph p ((G.coeff 0).coeff 1))
      (frobeniusGraph p ((G.coeff 0).coeff 0)) z P 1 = 0 := by
  have c0 : (G.coeff 0).natDegree ≤ 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    by_contra nz
    have h := (jetDegree_le _ _).mp jg 0 r nz
    omega
  unfold jetAt at zero
  have hG := linear_form (R:=Equation) G ng.le
  rw [hG,eval₂_add,eval₂_C,eval₂_mul,eval₂_C,eval₂_X] at zero
  change (G.coeff 0).eval₂ (graphEval z) (atX P) +
    (G.coeff 1).eval₂ (graphEval z) (atX P) * atX P.derivative = 0 at zero
  have hc := linear_form (R:=Seeds) (G.coeff 0) c0
  rw [hc, slope_form jg, eval₂_add, eval₂_C, eval₂_C,
    eval₂_mul,eval₂_C,eval₂_X] at zero
  simp only [equation,view_eval,map_one,mul_one]
  change graphEval z ((G.coeff 1).coeff 0) * atX P.derivative +
    graphEval z ((G.coeff 0).coeff 1) * atX P + graphEval z ((G.coeff 0).coeff 0) = 0
  linear_combination zero
def jetCap (a d u : ℕ) := max (u+p*u) (countCap 262144 a d (u+p*u))
theorem jet_count {a d u : ℕ} (da : d < a) (an : a ≤ 262144) (up : u < p)
    {w : I → K} {s : K → K[X]} {T : Finset K}
    (fam : RetainedShortening.Word a d w s T) (label : K → K) (inj : Function.Injective label)
    {G : Jet} (jg : jetDegree G ≤ 1) (ng : G.natDegree = 1) (sg : seedDegree G ≤ u)
    (zero : ∀ γ ∈ T, jetAt G (label γ) (s γ) = 0) :
    T.card ≤ jetCap a d u := by
  classical
  let view (r i : ℕ) := frobeniusGraph p ((G.coeff r).coeff i)
  have width (r i : ℕ) : (view r i).natDegree ≤ u+p*u :=
    frobeniusGraph_degree p u u _ ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans
      ((seedDegree_le _ _).mp sg r i)) ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans
        ((seedDegree_le _ _).mp sg r i))
  have size : Fintype.card I = 262144 := Fintype.card_fin _
  by_cases exists_ref : ∃ z : K, (view 1 0).eval (algebraMap K FX z) ≠ 0
  · obtain ⟨z,hz⟩ := exists_ref
    choose! S sz hit using fam.hits
    have small : d < p := da.trans_le an |>.trans (by decide)
    have main := count embed (view 1 0) (view 0 1) (view 0 0) z node w d
      embed_injective ProximityPrize.Benchmark.IRSProfile.domain.injective small hz da
      (by rw [size];exact an) (width 1 0) (width 0 1) (width 0 0)
      T label inj.injOn s fam.distinct S sz hit fam.degree
      (fun γ h=>jet_equation jg ng (zero γ h))
    rw [size] at main
    exact main.trans (le_max_right _ _)
  · push Not at exists_ref
    have nz : (G.coeff 1).coeff 0 ≠ 0 := by
      intro h
      have eq : G.coeff 1 = 0 := (slope_form jg).trans (by rw [h,map_zero])
      have lead : G.leadingCoeff = 0 := by rw [leadingCoeff,ng,eq]
      simp [leadingCoeff_eq_zero.mp lead] at ng
    have good : view 1 0 ≠ 0 := frobeniusGraph_ne_zero p (by decide) _ nz
      ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans_lt (((seedDegree_le _ _).mp sg 1 0).trans_lt up))
    have distinct : Function.Injective (fun γ => algebraMap K FX (label γ)) :=
      (algebraMap K FX).injective.comp inj
    exact (root_count T distinct.injOn good (fun _ _=>exists_ref _)).trans
      ((width 1 0).trans (le_max_left _ _))
end Lower6960.ShortOde
end
end
end UnitLegacyPart246

section UnitSummitFactor7101
/- Adapted from eylonyogev’s 71.00 proof for the 178324 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangePure71 -/
section
set_option autoImplicit true
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Finset
open K1 (K I node)
open K1_14 (L liftPoly)
open CurvatureSquares (Ordinate zView coeff_caps)
open RetainedShortening (Word)
open scoped Polynomial
open CurvatureSquares (node_eval node_height node_ne root_count)
private abbrev embed := algebraMap K L
private theorem node_coefficient (P : Ordinate) (i : I) (j : ℕ) :
    ((atNode P i).coeff j).natDegree≤(zView P).natDegree := by
  rw [atNode,coeff_map,coe_evalRingHom]
  exact (CurvatureSquares.node_height ..).trans (coeff_caps P j).2
private theorem root_at_node {P : Ordinate} {z : L} {S : (Polynomial K)}
    (mark : MarkedFiber P z (liftPoly S)) (i : I) :
    ((atNode P i).map (evalRingHom z)).eval (embed (S.eval (node i)))=0 := by
  let x := embed (node i)
  have commute : (specialize P z).map (evalRingHom x)=(atNode P i).map (evalRingHom z) := by
    apply Polynomial.ext
    intro n
    simp only [specialize,atNode,x,coeff_map,coe_mapRingHom,coe_evalRingHom]
    exact (CurvatureSquares.node_eval (P.coeff n) (embed (node i)) z).symm
  have value : (liftPoly S).eval x=embed (S.eval (node i)) := by
    rw [liftPoly,show x=embed (node i) from rfl,Polynomial.eval_map_apply]
  have h := congrArg (Polynomial.eval x) mark.root
  have eq := Polynomial.eval_map_apply (f:=evalRingHom x)
    (p:=specialize P z) (x:=liftPoly S)
  rw [commute,coe_evalRingHom,value] at eq
  exact eq.trans (h.trans eval_zero)
theorem pure_node_price_summit8 {w s T} (W : Word 178324 142395 w s T)
    (z : K → L) (inj : Set.InjOn z (T:Set K)) (P : Ordinate) (irr : Irreducible P)
    (pos : 0<P.natDegree) (pure : PureNodes w P)
    (marks : ∀ γ∈T, MarkedFiber P (z γ) (liftPoly (s γ))) :
    T.card≤20*(zView P).natDegree+1 := by
  classical
  apply CurvatureVotes.minority_count W (by decide) (Or.inl (by decide))
  intro i
  let Q := atNode P i
  let a := Q.leadingCoeff
  let g := Q.eval (C (embed (w i)))
  have cn (j : ℕ) : (Q.coeff j).natDegree≤(zView P).natDegree := node_coefficient P i j
  have fits : g.natDegree≤(zView P).natDegree := by
    dsimp only [g]
    rw [eval_eq_sum,Polynomial.sum_def]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    rw [← C_pow]
    exact (natDegree_mul_C_le ..).trans (cn j)
  by_cases nonzero : g≠0
  · left
    apply (CurvatureSquares.root_count (inj.mono (filter_subset _ _)) g nonzero _).trans fits
    intro γ hγ
    obtain ⟨active,hit⟩ := mem_filter.mp hγ
    have hz := root_at_node (marks γ active) i
    have eq := Polynomial.eval_map_apply (f:=evalRingHom (z γ))
      (p:=Q) (x:=C (embed (w i)))
    rw [coe_evalRingHom,eval_C] at eq
    rw [hit] at hz
    exact eq.symm.trans hz
  · right
    have qn : Q≠0 := CurvatureSquares.node_ne P irr pos _
    have an : a≠0 := leadingCoeff_ne_zero.mpr qn
    apply (CurvatureSquares.root_count (inj.mono (filter_subset _ _)) a an _).trans
      (by simpa only [a,coeff_natDegree] using cn Q.natDegree)
    intro γ hγ
    obtain ⟨active,miss⟩ := mem_filter.mp hγ
    have hz := root_at_node (marks γ active) i
    have packed := pure i (not_ne_iff.mp nonzero)
    change Q=C a*(Polynomial.X-C (C (embed (w i))))^P.natDegree at packed
    change (Q.map (evalRingHom (z γ))).eval (embed ((s γ).eval (node i)))=0 at hz
    rw [packed,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
      eval_C,coe_evalRingHom,eval_C] at hz
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr (embed.injective.ne miss)))
end
end Lower6960.RetainedCompression
end

/- RangeFactorPrice71 -/
section
def Lower6960.certifiedHeight (e d : ℕ) : ℕ :=
  if 12 ≤ e then Lower6960.FarHighCompression.heightCap e d
  else Lower6960.FarDenseCompression.heightCap e d
section Z6969Source0430
set_option autoImplicit true
section Merged_R6960MonicChartActual
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open K1_14 (L)
open RetainedCompression (Curve ordinate view view_y height abscissa_coeff_height)
open scoped Polynomial Differential
open Lower6960.RetainedCompression (derivative_weighted_add_le)
theorem actual_coboundary_zero_summit8 {E : Type*} [Field E] [DecidableEq (RatFunc Scalar)]
    [Algebra (RatFunc Scalar) E] [Algebra (Polynomial Scalar) E]
    [IsScalarTower (Polynomial Scalar) (RatFunc Scalar) E]
    [Algebra (Infinity Scalar) E] [IsScalarTower (Infinity Scalar) (RatFunc Scalar) E]
    [Algebra.IsSeparable (RatFunc Scalar) E] [FiniteDimensional (RatFunc Scalar) E]
    [Differential (Polynomial Scalar)] [Differential (Infinity Scalar)] [Differential E]
    [DifferentialAlgebra (Polynomial Scalar) E] [DifferentialAlgebra (Infinity Scalar) E]
    (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate) (hi : f.degreeOf ordinate<74)
    (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (b : PowerBasis (RatFunc Scalar) E) (root : aeval b.gen (RetainedLinear.toSeed (view f))=0)
    (x y z : E) (fx : IsIntegral (Polynomial Scalar) x) (iy : IsIntegral (Infinity Scalar) y)
    (overlap : y=(algebraMap (RatFunc Scalar) E RatFunc.X)^K1.p*x+z^K1.p) :
    x′=0 := by
  let seed : L→+*Scalar := (algebraMap (Polynomial L) Scalar).comp C
  letI : Infinite Scalar := Infinite.of_injective seed seed.injective
  letI : CharP Scalar K1.p := charP_of_injective_ringHom seed.injective K1.p
  let inE : Scalar→+*E := (algebraMap (RatFunc Scalar) E).comp RatFunc.C
  letI : CharP E K1.p := charP_of_injective_ringHom inE.injective K1.p
  let P := RetainedLinear.toSeed (view f)
  let e := f.degreeOf ordinate
  let H := Lower6960.certifiedHeight e 142395
  have deg : P.natDegree=e := (RetainedLinear.toSeed_degree _).trans (view_y _)
  have e2 : 2≤P.natDegree := by omega
  have ep : 0<P.natDegree := by omega
  have pir : Irreducible P := RetainedLinear.toSeed_irreducible
    ((MulEquiv.irreducible_iff view).mpr ir) (by rw [view_y]; omega)
  have tame : (P.natDegree:Scalar)≠0 := by
    intro zero
    have dvd := (CharP.cast_eq_zero_iff Scalar K1.p P.natDegree).mp zero
    exact ep.ne' (Nat.eq_zero_of_dvd_of_lt dvd (deg.symm ▸ hi.trans (by decide)))
  have coefficient (j : ℕ) : (P.coeff j).natDegree=((view f).coeff j).natDegree := by
    unfold P RetainedLinear.toSeed
    simp only [coe_mapRingHom,coeff_map,natDegree_map_eq_of_injective (RetainedLinear.incl_injective L)]
  have weights (j : ℕ) (jle : j≤P.natDegree) :
      (P.coeff j).natDegree+142395*j≤H := by
    rw [coefficient]
    by_cases zero : (view f).coeff j=0
    · rw [zero,natDegree_zero,zero_add,mul_comm 142395]
      unfold H Lower6960.certifiedHeight
      split
      · unfold Lower6960.FarHighCompression.heightCap
        exact Nat.mul_le_mul_right _ (by omega)
      · unfold Lower6960.FarDenseCompression.heightCap
        exact Nat.mul_le_mul_right _ (by omega)
    exact (abscissa_coeff_height f 142395 j zero).trans bounded
  have Hfit : 142395*P.natDegree≤H :=
    (Nat.le_add_left ..).trans (weights _ le_rfl)
  have resBound : (paddedRes P).natDegree≤resultantWidth P.natDegree H 142395 := by
    have h := Lower6960.RetainedCompression.derivative_weighted_add_le P P.natDegree
      H 142395 ep weights
    have eq := resultantWidth_eq (e:=P.natDegree) (d:=142395) (H:=H) ep Hfit
    exact Nat.le_of_add_le_add_right (h.trans_eq eq.symm)
  have room : 2*resultantWidth P.natDegree H 142395<K1.p := by
    rw [deg]
    exact (by decide +kernel : ∀ j : Fin 74,
      2 * resultantWidth j.val (Lower6960.certifiedHeight j.val 142395) 142395 < K1.p) ⟨e, hi⟩
  have tameA : (P.natDegree:(Polynomial Scalar))≠0 := by
    simpa only [map_natCast] using
      (map_ne_zero_iff (Polynomial.C : Scalar→+*(Polynomial Scalar)) Polynomial.C_injective).mpr tame
  have dp := derivative_degree P ep tameA
  have der : P.derivative≠0 := by intro zero; rw [zero,natDegree_zero] at dp; omega
  have resNZ : paddedRes P≠0 := Polynomial.resultant_derivative_ne_zero_of_irreducible P pir der
  have prim := pir.isPrimitive ep.ne'
  let ι := algebraMap (Polynomial Scalar) (RatFunc Scalar)
  let Q := P.map ι
  have iq : Irreducible Q := prim.irreducible_iff_irreducible_map_fraction_map.mp pir
  have rq : aeval b.gen Q=0 := by rw [aeval_map_algebraMap]; exact root
  have dvd : minpoly (RatFunc Scalar) b.gen∣Q := minpoly.dvd _ _ rq
  have associated := (minpoly.irreducible b.isIntegral_gen).associated_of_dvd iq dvd
  have size : Q.natDegree=(minpoly (RatFunc Scalar) b.gen).natDegree :=
    le_antisymm (natDegree_le_of_dvd associated.symm.dvd (minpoly.ne_zero b.isIntegral_gen))
      (natDegree_le_of_dvd dvd iq.ne_zero)
  have dimension : P.natDegree=b.dim :=
    (natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial Scalar) (RatFunc Scalar)) P).symm.trans
      (size.trans b.natDegree_minpoly)
  exact common_coboundary_zero_generic b P H 142395 K1.p prim e2 dimension tame weights
    resBound room resNZ root x y z fx iy overlap
end
end Lower6960.MonicChart
end Merged_R6960MonicChartActual
section Merged_R6960MonicChartFrobenius
set_option maxRecDepth 18000
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MonicChart
noncomputable section
open Polynomial
open K1_14 (L)
open PlaneConstants (Plane)
open RetainedCompression (Curve ordinate view view_y height)
open scoped Polynomial Lower6960.MonicChart
variable {E : Type*} [Field E]
    [Algebra ChartField E] [Algebra (Polynomial Scalar) E] [IsScalarTower (Polynomial Scalar) ChartField E]
variable [DecidableEq ChartField] [Algebra (Infinity Scalar) E] [IsScalarTower (Infinity Scalar) ChartField E]
private theorem overlap_zero [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
    (d : Derivation ℤ ChartField ChartField) (D : Derivation ℤ E E)
    (share : ∀ a,D (algebraMap ChartField E a)=algebraMap ChartField E (d a))
    (on_scalars : ∀ a : Scalar,∃ b : Scalar,d (RatFunc.C a)=RatFunc.C b)
    (on_X : d RatFunc.X=1 ∨ d RatFunc.X=0)
    (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate) (hi : f.degreeOf ordinate<74)
    (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (b : PowerBasis ChartField E) (root : aeval b.gen (RetainedLinear.toSeed (view f))=0)
    (x y z : E) (fx : IsIntegral (Polynomial Scalar) x) (iy : IsIntegral (Infinity Scalar) y)
    (overlap : y=(algebraMap ChartField E RatFunc.X)^K1.p*x+z^K1.p) : D x=0 := by
  obtain ⟨df,hf⟩ := finite_derivation d on_scalars on_X
  obtain ⟨di,hi'⟩ := infinity_derivation d on_scalars on_X
  let : Differential E := ⟨D⟩
  let : Differential (Polynomial Scalar) := ⟨df⟩
  let : Differential (Infinity Scalar) := ⟨di⟩
  let : DifferentialAlgebra (Polynomial Scalar) E := ⟨fun a=>by
    change D (algebraMap (Polynomial Scalar) E a)=algebraMap (Polynomial Scalar) E (df a)
    rw [IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField E,share,hf]
    exact (IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField E (df a)).symm⟩
  let : DifferentialAlgebra (Infinity Scalar) E := ⟨fun a=>by
    change D (algebraMap (Infinity Scalar) E a)=algebraMap (Infinity Scalar) E (di a)
    rw [IsScalarTower.algebraMap_apply (Infinity Scalar) ChartField E,share,hi']
    exact (IsScalarTower.algebraMap_apply (Infinity Scalar) ChartField E (di a)).symm⟩
  exact actual_coboundary_zero_summit8 f ir lo hi bounded b root x y z fx iy overlap
theorem actual_coboundary_pth_root_summit8
    (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate) (hi : f.degreeOf ordinate<74)
    (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (b : PowerBasis ChartField E) (root : aeval b.gen (RetainedLinear.toSeed (view f))=0)
    (x y z : E) (fx : IsIntegral (Polynomial Scalar) x) (iy : IsIntegral (Infinity Scalar) y)
    (overlap : y=(algebraMap ChartField E RatFunc.X)^K1.p*x+z^K1.p) :
    ∃ w : E,w^K1.p=x := by
  let : IsFractionRing (Plane L) ChartField := plane_fractionRing
  let : FiniteDimensional ChartField E := b.finite
  let incl : L→+*ChartField := RatFunc.C.comp ((algebraMap (Polynomial L) Scalar).comp C)
  let : Fact K1.p.Prime := ⟨KoalaBear.is_prime⟩
  let : CharP E K1.p := charP_of_injective_ringHom ((algebraMap ChartField E).comp incl).injective K1.p
  have small : Module.finrank ChartField E<K1.p := by
    rw [root_finrank f ir lo b root]
    exact hi.trans (by decide +kernel)
  have : Algebra.IsSeparable ChartField E := by
    constructor
    intro a
    have integ : IsIntegral ChartField a := Algebra.IsIntegral.isIntegral a
    let : CharP ChartField K1.p := charP_of_injective_ringHom incl.injective K1.p
    exact (separable_iff_derivative_ne_zero (minpoly.irreducible integ)).mpr
      (CurvatureSquares.derivative_ne_zero_of_natDegree_pos_lt_char K1.p _ (minpoly.natDegree_pos integ)
        ((minpoly.natDegree_le a).trans_lt small))
  have : Algebra.FormallyEtale ChartField E := Algebra.FormallyEtale.of_isSeparable ChartField E
  obtain ⟨dx,dz,hx,hz,xx,zx,xs,zs⟩ := base_coordinates
  obtain ⟨Dx,ex⟩ := ChartDerivations.extend (B:=E) dx
  obtain ⟨Dz,ez⟩ := ChartDerivations.extend (B:=E) dz
  exact PlaneConstants.root_field_constant K1.p dx dz Dx Dz hx hz ex ez small x
    (overlap_zero dx Dx ex xs (Or.inl xx) f ir lo hi bounded b root x y z fx iy overlap)
    (overlap_zero dz Dz ez zs (Or.inr zx) f ir lo hi bounded b root x y z fx iy overlap)
end
end Lower6960.MonicChart
end Merged_R6960MonicChartFrobenius
section Merged_R6960MonicFourChartDescent
set_option maxRecDepth 18000
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MonicFourChartDescent
noncomputable section
open Polynomial
open K1_14 (L)
open MonicChart (ChartField Scalar Infinity)
open ChartSections (Chart)
open RetainedCompression (Curve ordinate view height)
open scoped Polynomial
variable {E : Type*} [Field E] [Algebra ChartField E]
theorem descend_summit8 (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate) (hi : f.degreeOf ordinate<74)
    (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0)
    (a b : ℕ) (ha : 0<a) (u : Chart → E) (c : E)
    (h : Correction (a*K1.p) (b*K1.p) (fun s=>u s ^ K1.p) c) :
    ∃ d : E, d^K1.p=c ∧ Correction a b u d := by
  classical
  let : Algebra (Polynomial Scalar) E := ((algebraMap ChartField E).comp (algebraMap (Polynomial Scalar) ChartField)).toAlgebra
  let : IsScalarTower (Polynomial Scalar) ChartField E :=
    IsScalarTower.of_algebraMap_eq (R:=(Polynomial Scalar)) (S:=ChartField) (A:=E) fun _=>rfl
  let : Algebra (Infinity Scalar) E :=
    ((algebraMap ChartField E).comp (algebraMap (Infinity Scalar) ChartField)).toAlgebra
  let : IsScalarTower (Infinity Scalar) ChartField E :=
    IsScalarTower.of_algebraMap_eq (R:=Infinity Scalar) (S:=ChartField) (A:=E) fun _=>rfl
  let p := K1.p
  let : Fact p.Prime := ⟨KoalaBear.is_prime⟩
  let : CharP E p := charP_of_injective_ringHom ((algebraMap ChartField E).comp constants).injective p
  let Fr := frobenius E p
  have subpow (r s : E) : (r-s)^p=r^p-s^p := map_sub Fr r s
  let Xval := algebraMap ChartField E RatFunc.X
  have Xnz : Xval≠0 :=
    (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr RatFunc.X_ne_zero
  let x := u (false,false)^p-c
  let y := Xval^p*(u (true,false)^p-c)
  have finite : IsIntegral (Polynomial Scalar) x := by
    apply integral_of_inclusion (false,false) (IsFractionRing.injective _ _) finite_inclusion
    simpa only [frame,Bool.false_eq_true,ite_false,one_pow,one_mul,map_one] using h (false,false)
  have infinity_high : IsIntegral (Infinity Scalar) (Xval^(a*p)*(u (true,false)^p-c)) := by
    apply integral_of_inclusion (true,false)
      (ValuationSubring.algebraMap_injective _ ChartField) infinity_inclusion
    simpa only [frame,ite_true,Bool.false_eq_true,ite_false,one_pow,mul_one,map_pow] using h (true,false)
  have inv_coord : IsIntegral (Infinity Scalar) (Xval⁻¹) := by
    let t := MonicChart.inftyRingEval Scalar (Polynomial.X (R:=Scalar))
    have integral : IsIntegral (Infinity Scalar) (algebraMap (Infinity Scalar) E t) := isIntegral_algebraMap
    rw [IsScalarTower.algebraMap_apply (Infinity Scalar) ChartField E] at integral
    change IsIntegral (Infinity Scalar) (algebraMap ChartField E ((t:Infinity Scalar):ChartField)) at integral
    rwa [MonicChart.mapped_X_infty,map_inv₀] at integral
  have cancel : (Xval⁻¹)^((a-1)*p)*Xval^(a*p)=Xval^p := by
    have split : (a-1)*p+p=a*p := calc
      _ = (a-1)*p+1*p := by rw [Nat.one_mul]
      _ = a*p := by rw [←Nat.add_mul,Nat.sub_add_cancel ha]
    rw [←split,pow_add,←mul_assoc,←mul_pow,inv_mul_cancel₀ Xnz,one_pow,one_mul]
  have infinity : IsIntegral (Infinity Scalar) y := by
    have m := (inv_coord.pow ((a-1)*p)).mul infinity_high
    rwa [←mul_assoc,cancel] at m
  have overlap : y=Xval^p*x+(Xval*(u (true,false)-u (false,false)))^p := by
    rw [mul_pow,subpow]
    dsimp only [x,y]
    ring
  have root_in_tower : aeval basis.gen (RetainedLinear.toSeed (view f))=0 := by
    rw [aeval_map_algebraMap] at root
    exact root
  obtain ⟨w,hw⟩ := MonicChart.actual_coboundary_pth_root_summit8 f ir lo hi bounded basis root_in_tower
    x y (Xval*(u (true,false)-u (false,false))) finite infinity overlap
  let d := u (false,false)-w
  have dp : d^p=c := by
    rw [show d=u (false,false)-w from rfl,subpow,hw]
    dsimp only [x]
    ring
  refine ⟨d,dp,?_⟩
  intro s
  apply IsIntegral.of_pow KoalaBear.is_prime.pos (n:=p)
  rw [mul_pow,subpow,dp,←map_pow,←frame_scale]
  exact h s
theorem descend_iterate_summit8 (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (hi : f.degreeOf ordinate<74) (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0)
    (a b : ℕ) (ha : 0<a) (u : Chart → E) (n : ℕ) (c : E)
    (h : Correction (a*K1.p^n) (b*K1.p^n) (fun s=>u s ^ (K1.p^n)) c) :
    ∃ d : E, d^(K1.p^n)=c ∧ Correction a b u d := by
  induction n generalizing c with
  | zero => exact ⟨c,by simp,by simpa using h⟩
  | succ n ih =>
    have next : Correction ((a*K1.p^n)*K1.p) ((b*K1.p^n)*K1.p)
        (fun s=>(u s ^ (K1.p^n))^K1.p) c := by
      rw [pow_succ K1.p n,←Nat.mul_assoc,←Nat.mul_assoc] at h
      have powers : (fun s : Chart=>u s ^ (K1.p^n*K1.p)) =
          (fun s=> (u s ^ (K1.p^n))^K1.p) := funext fun s=>pow_mul (u s) _ _
      rwa [powers] at h
    obtain ⟨v,hv,hv'⟩ := descend_summit8 f ir lo hi bounded basis root (a*K1.p^n) (b*K1.p^n)
      (Nat.mul_pos ha (pow_pos KoalaBear.is_prime.pos _)) (fun s=>u s ^ (K1.p^n)) c next
    obtain ⟨d,hd,hd'⟩ := ih v hv'
    exact ⟨d,by rw [pow_succ K1.p n,pow_mul,hd,hv],hd'⟩
end
end Lower6960.MonicFourChartDescent
end Merged_R6960MonicFourChartDescent
end Z6969Source0430
section Z6969Source0431
set_option autoImplicit true
section Merged_R6960RetainedChartGluing
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedChartGluing
open ChartSections (Chart)
open MonicChart MonicFourChartDescent MonicScalarCorrection ChartGlobalTests
open RetainedCompression (Curve ordinate view height)
open Polynomial
open K1_14 (L)
open Lower6960.MonicFourChartDescent (finite_inclusion infinity_inclusion)
variable {E : Type*} [Field E] [Algebra ChartField E]
theorem common_correction_summit8 (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (hi : f.degreeOf ordinate<74) (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) (u : Chart→E) (compatible : Compatible a b u) :
    ∃ c : E, Correction a b u c := by
  obtain ⟨H,high⟩:=high_twist_dense f ir lo (by omega) basis root
  have large : H<K1.p^H := Nat.lt_pow_self KoalaBear.is_prime.one_lt
  have above {d : ℕ} (pos : 0<d) : H<d*K1.p^H :=
    large.trans_le (Nat.le_mul_of_pos_left _ pos)
  obtain ⟨c,hc⟩:=high _ _ (above ha) (above hb) _ (compatible_iterate a b u compatible H)
  obtain ⟨d,_,hd⟩ := descend_iterate_summit8 f ir lo hi bounded basis root a b ha u H c hc
  exact ⟨d,hd⟩
theorem split_cocycle_summit8 (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (hi : f.degreeOf ordinate<74) (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) (g : Chart→Chart→E)
    (add : ∀ s t r, g s t+g t r=g s r)
    (regular : ∀ s t, IsIntegral (MonicChartLaurent.overlapRing s t)
      (algebraMap ChartField E (frame a b s)*g s t)) :
    ∃ w : Chart→E, (∀ s, IsIntegral (baseChart s) (algebraMap ChartField E (frame a b s)*w s)) ∧
      ∀ s t, g s t=w s-w t := by
  let u (s : Chart):=g s (false,false)
  have diff (s t) : u s-u t=g s t := sub_eq_of_eq_add (add s t (false,false)).symm
  obtain ⟨c,hc⟩:=common_correction_summit8 f ir lo hi bounded basis root a b ha hb u
    (fun s t=> by rw [diff]; exact regular s t)
  exact ⟨fun s=>u s-c,hc,fun s t=>by rw [←diff]; ring⟩
end Lower6960.RetainedChartGluing
end
end Merged_R6960RetainedChartGluing
section Merged_R6960RetainedLineRestriction
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedLineRestriction
open MonicFourChartDescent ChartSections MonicChart RetainedChartGluing
open ChartGlobalTests (frame_ne)
open MonicChartLaurent (overlapRing)
open MonicChartProbes (planeMap planeMap_injective)
open RetainedCompression (Curve ordinate view height)
open Polynomial
open K1_14 (L)
private theorem lines_ne (x z : L) : lines x z≠0 := by
  let m := planeMap (false,false)
  have a : (Polynomial.X (R:=(Polynomial L)))-C (C x)≠0 := X_sub_C_ne_zero _
  have b : (C (Polynomial.X (R:=L)) : (Polynomial (Polynomial L)))-C (C z)≠0 := by
    rw [←map_sub]; exact C_ne_zero.mpr (X_sub_C_ne_zero _)
  have good := (map_ne_zero_iff m (planeMap_injective _)).mpr (mul_ne_zero a b)
  simpa only [m,map_mul,map_sub,MonicChartProbes.planeMap_constants,MonicChartProbes.planeMap_scalar,
    MonicChartProbes.planeMap_abscissa,chartCoordinate,Bool.false_eq_true,ite_false,lines] using good
variable {E : Type*} [Field E] [Algebra ChartField E]
theorem split_of_split_on_lines_summit8 (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (hi : f.degreeOf ordinate<74) (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0)
    (x z : L) (g : Chart→Chart→E) (add : ∀ s t r, g s t+g t r=g s r)
    (v : Chart→E) (localV : ∀ s, IsIntegral (baseChart s) (v s))
    (restricted : ∀ s t, ∃ r : E, IsIntegral (overlapRing s t) r ∧
      g s t-(v s-v t)=algebraMap ChartField E (lines x z / frame 1 1 s)*r) :
    ∃ w : Chart→E, (∀ s,IsIntegral (baseChart s) (w s)) ∧ ∀ s t,g s t=w s-w t := by
  let ι:=algebraMap ChartField E
  let P:=ι (lines x z)
  have pn : P≠0 := (map_ne_zero_iff ι ι.injective).mpr (lines_ne x z)
  let h (s t:Chart):=(g s t-(v s-v t))/P
  have coc (s t r) : h s t+h t r=h s r := by
    dsimp [h]
    rw [←add_div]
    congr 1
    linear_combination add s t r
  have twist (s t) : IsIntegral (overlapRing s t) (ι (frame 1 1 s)*h s t) := by
    obtain ⟨r,hr,eq⟩:=restricted s t
    have nz := (map_ne_zero_iff ι ι.injective).mpr (frame_ne 1 1 s)
    have recover : ι (frame 1 1 s)*h s t=r := by
      dsimp only [h]; rw [eq,map_div₀]
      change ι (frame 1 1 s)*(P/ι (frame 1 1 s)*r/P)=r
      field_simp
    rwa [recover]
  obtain ⟨w,localW,diff⟩:=split_cocycle_summit8 f ir lo hi bounded basis root 1 1 (by decide) (by decide) h coc twist
  refine ⟨fun s=>v s+P*w s,fun s=>(localV s).add ?_,fun s t=>?_⟩
  · have integral : IsIntegral (baseChart s) (ι (lines x z/frame 1 1 s)) :=
      isIntegral_algebraMap (x:=(⟨_, local_equation x z s⟩ : baseChart s))
    have eq : ι (lines x z / frame 1 1 s)*(ι (frame 1 1 s)*w s)=P*w s := by
      rw [map_div₀,←mul_assoc,div_mul_cancel₀ _ ((map_ne_zero_iff ι ι.injective).mpr (frame_ne _ _ _))]
    exact eq ▸ integral.mul (localW s)
  · have eq := (div_eq_iff pn).mp (diff s t)
    linear_combination eq
end Lower6960.RetainedLineRestriction
end
end Merged_R6960RetainedLineRestriction
section Merged_R6960RetainedPairedResidues
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Lower6960.RetainedRestrictionTorus
open MonicChart (ChartField)
open K1_14 (L)
open MonicFourChartDescent ChartSections MonicChartLaurent ChartOverlapTests Polynomial
open RetainedCompression (Curve ordinate view height)
open scoped Polynomial
variable {E : Type*} [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
private theorem base_x (s : Chart) (x:L) : algebraMap (baseChart s) E (xcut s x) =
    ι (divisor false x)/ι (localFrame s false) := by
  change ι ((xcut s x):ChartField)=_
  rw [xcut_value,map_div₀]
private theorem base_z (s : Chart) (z:L) : algebraMap (baseChart s) E (zcut s z) =
    ι (divisor true z)/ι (localFrame s true) := by
  change ι ((zcut s z):ChartField)=_
  rw [zcut_value,map_div₀]
private theorem glue (s : Chart) (x z:L) (nx:x≠0) (nz:z≠0) (u v:E)
    (hu:IsIntegral (baseChart s) u) (hv:IsIntegral (baseChart s) v) (h:Matched x z u v) :
    ∃ y:E,IsIntegral (baseChart s) y ∧ Congruent false x u y ∧ Congruent true z v y := by
  obtain ⟨a,b,ia,ib,eq⟩:=h
  have fn (j : Bool) : (ι (localFrame s j) : E)≠0 :=
    (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (localFrame_ne s j)
  have m:=lift_on_chart s x z nx nz u v hu hv ⟨ι (localFrame s false)*a,ι (localFrame s true)*b,
    (frame_integral s false).1.mul ia,(frame_integral s true).1.mul ib,by
      rw [base_x,base_z,eq]; field_simp [fn]⟩
  obtain ⟨y,a',b',hy,ia',ib',dx,dz⟩:=m
  refine ⟨y,hy,⟨ι ((localFrame s false)⁻¹)*a',
    (frame_integral s false).2.mul (order_mono (base_torus s) ia'),?_⟩,Congruent.symm
      ⟨ι ((localFrame s true)⁻¹)*b',(frame_integral s true).2.mul (order_mono (base_torus s) ib'),?_⟩⟩
  · rw [dx,base_x,map_inv₀,div_eq_mul_inv,mul_assoc]
  · rw [dz,base_z,map_inv₀,div_eq_mul_inv,mul_assoc]
private theorem product_residue [FiniteDimensional ChartField E]
    (s t : Chart) (x z:L) (nx:x≠0) (nz:z≠0) (v:E)
    (reg : IsIntegral (overlapRing s t) v) (vx : Congruent false x v 0) (vz : Congruent true z v 0) :
    ∃ r:E, IsIntegral (overlapRing s t) r ∧
      v=ι (RetainedLineRestriction.lines x z / frame 1 1 s)*r := by
  obtain ⟨a,ia,ea⟩:=vx; obtain ⟨b,ib,eb⟩:=vz
  rw [sub_zero] at ea eb
  let Xv:=ι (divisor false x)
  let Zv:=ι (divisor true z)
  let P:=ι (localFrame s false)
  let Q:=ι (localFrame s true)
  have mne (p:ChartField) (pn:p≠0) : (ι p:E)≠0 := (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr pn
  have xn : Xv≠0:=mne _ (divisor_ne false x)
  have zn : Zv≠0:=mne _ (divisor_ne true z)
  have pn : P≠0:=mne _ (localFrame_ne s false)
  have qn : Q≠0:=mne _ (localFrame_ne s true)
  let r:=P*Q*v/(Xv*Zv)
  have xeq : algebraMap (baseChart s) E (xcut s x)*r=Q*b := by
    rw [base_x]; change Xv/P*(P*Q*v/(Xv*Zv))=Q*b
    change v=Zv*b at eb
    rw [eb]; field_simp
  have zeq : algebraMap (baseChart s) E (zcut s z)*r=P*a := by
    rw [base_z]; change Zv/Q*(P*Q*v/(Xv*Zv))=P*a
    change v=Xv*a at ea
    rw [ea]; field_simp
  have both : algebraMap (baseChart s) E (xcut s x*zcut s z)*r=v := by
    rw [map_mul,base_x,base_z]; change Xv/P*(Zv/Q)*(P*Q*v/(Xv*Zv))=v
    field_simp
  refine ⟨r,cancel_both s t x z nx nz r (both ▸ reg)
    (xeq ▸ (frame_integral s true).1.mul ib) (zeq ▸ (frame_integral s false).1.mul ia),?_⟩
  have e : frame 1 1 s=localFrame s false*localFrame s true := by simp [frame,localFrame,axisBit,coordinate]
  rw [e,map_div₀,map_mul]
  rw [RetainedLineRestriction.lines,map_mul]
  change v=(Xv*Zv)/(P*Q)*(P*Q*v/(Xv*Zv))
  field_simp
private theorem lift_axis (j : Bool) (c:L) (nc:c≠0) (u:Chart→E) (v:Bool→E)
    (reg : ∀ s t, IsIntegral (overlapRing s t) (u s-u t)) (data : LineData j c u v) (s:Chart) :
    ∃ w:E,IsIntegral (baseChart s) w ∧ Congruent j c (u s-(u (false,false)-v false)) w := by
  let bit:=axisBit s (!j)
  let t:=reference j bit
  have parallel : axisBit s (!j)=axisBit t (!j) := by cases j <;> simp [bit,t,reference,axisBit]
  have r := (reg s t).add (order_mono (chart_cover s t) (data.1 bit))
  obtain ⟨w,hw,cw⟩:=line_representative j c nc s t parallel (u s-u t+v bit) r
  refine ⟨w,hw,Congruent.trans ?_ cw⟩
  have shared : Congruent j c (u (false,false)-u t) (v false-v bit) := by
    cases h:bit with
    | false => have t0:t=(false,false) := by cases j <;> simp [t,h,reference]
               rw [t0,sub_self,sub_self]; exact Congruent.refl j c 0
    | true => simpa only [t,h] using data.2
  obtain ⟨d,id,eq⟩:=shared.symm
  exact ⟨d,id,by rw [←eq]; abel⟩
theorem split_of_paired_data_summit8 (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (hi : f.degreeOf ordinate<74) (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial MonicChart.Scalar) ChartField))=0)
    (x z:L) (nx:x≠0) (nz:z≠0) (u:Chart→E)
    (reg : ∀ s t, IsIntegral (overlapRing s t) (u s-u t)) (v w:Bool→E)
    (dv : LineData false x u v) (dw : LineData true z u w) (joined : Matched x z (v false) (w false)) :
    ∃ c:E, Correction 0 0 u c := by
  let : FiniteDimensional ChartField E := basis.finite
  choose a ia ca using lift_axis false x nx u v reg dv
  choose b ib cb using lift_axis true z nz u w reg dw
  obtain ⟨h₁,h₂,ih₁,ih₂,joint⟩:=joined
  have m (s:Chart) : Matched x z (a s) (b s) := by
    obtain ⟨p,ip,ep⟩:=ca s
    obtain ⟨q,iq,eq⟩:=cb s
    refine ⟨h₁-p,h₂+q,ih₁.sub ip,ih₂.add iq,?_⟩
    rw [mul_sub,mul_add]
    linear_combination joint-ep+eq
  choose l il ax az using fun s=>glue s x z nx nz (a s) (b s) (ia s) (ib s) (m s)
  have residual (s t : Chart) (j:Bool) (d:L) (y:E) (lift:∀ i,Congruent j d (u i-y) (l i)) :
      Congruent j d ((u s-u t)-(l s-l t)) 0 := by
    obtain ⟨r,hr,eq⟩:=(lift s).sub (lift t)
    refine ⟨r,hr,?_⟩
    rw [sub_zero,←eq]; abel
  have restriction (s t : Chart) := product_residue s t x z nx nz ((u s-u t)-(l s-l t))
    ((reg s t).sub ((order_mono (into_cleared _ (edge s t)) (il s)).sub (order_mono (chart_cover s t) (il t))))
    (residual s t _ _ _ (fun i=>(ca i).trans (ax i))) (residual s t _ _ _ (fun i=>(cb i).trans (az i)))
  obtain ⟨p,ip,eq⟩:=RetainedLineRestriction.split_of_split_on_lines_summit8 f ir lo hi bounded basis root x z
    (fun s t=>u s-u t) (fun _ _ _=>by abel) l il restriction
  refine ⟨u (false,false)-p (false,false),fun s=>?_⟩
  have id : u s-(u (false,false)-p (false,false))=p s := by linear_combination eq s (false,false)
  simpa [id,frame] using ip s
end Lower6960.RetainedRestrictionTorus
end
end Merged_R6960RetainedPairedResidues
section Merged_R6960RetainedSurfaceClass
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedSurfaceClass
open ChartSections (Chart)
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent MonicChartLaurent RetainedRestrictionTorus ChartOverlapTests
open Module Submodule LinearMap Polynomial
open scoped Polynomial Lower6960.MonicChartLaurent
variable (E : Type) [Field E] [Algebra ChartField E]
open scoped Lower6960.RetainedSurfaceClass
private theorem raw_zero (x z:L) (u:potentials E) : rawMap E x z u=0 ↔
    ∃ v:Bool→Tor E, ∃ w:Bool→Tor E,
      (∀ b,IsIntegral (baseChart (reference false b)) (v b:E)) ∧
      (∀ b,IsIntegral (baseChart (reference true b)) (w b:E)) ∧
      red E false x (u.1 (false,false)-u.1 (reference false true))=red E false x (v false-v true) ∧
      red E true z (u.1 (false,false)-u.1 (reference true true))=red E true z (w false-w true) ∧
      (Ideal.Quotient.mk (axisIdeal E false x⊔axisIdeal E true z)) (v false) =
        Ideal.Quotient.mk _ (w false) := by
  rw [show rawMap E x z u=0 ↔ _ from Submodule.Quotient.mk_eq_zero _]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,eq,edge⟩
    obtain ⟨v0,iv0,h0⟩:=a.property
    obtain ⟨v1,iv1,h1⟩:=b.property
    obtain ⟨w0,iw0,g0⟩:=c.property
    obtain ⟨w1,iw1,g1⟩:=d.property
    let v (i:Bool):Tor E:=if i then v1 else v0
    let w (i:Bool):Tor E:=if i then w1 else w0
    refine ⟨v,w,(fun i=>by cases i <;> first | exact iv0 | exact iv1),
      (fun i=>by cases i <;> first | exact iw0 | exact iw1),?_,?_,?_⟩
    · change _=red E false x (v0-v1)
      rw [map_sub (red E false x) v0 v1,h0,h1]
      have e:= (congrArg Prod.fst edge).symm
      change red E false x (u.1 (false,false)-u.1 (reference false true))=a.1+ -b.1 at e
      simpa only [sub_eq_add_neg] using e
    · change _=red E true z (w0-w1)
      rw [map_sub (red E true z) w0 w1,g0,g1]
      have e:= (congrArg Prod.snd edge).symm
      change red E true z (u.1 (false,false)-u.1 (reference true true))=c.1+ -d.1 at e
      simpa only [sub_eq_add_neg] using e
    · change crossingX E x z a.1+ -(crossingZ E x z c.1)=0 at eq
      rw [←h0,←g0] at eq
      change (Ideal.Quotient.mk _ v0)+ -(Ideal.Quotient.mk _ w0)=0 at eq
      rw [←sub_eq_add_neg] at eq
      exact sub_eq_zero.mp eq
  · rintro ⟨v,w,iv,iw,ex,ez,node⟩
    let a (i:Bool): chartImage E false x i:=⟨_,⟨v i,iv i,rfl⟩⟩
    let b (i:Bool): chartImage E true z i:=⟨_,⟨w i,iw i,rfl⟩⟩
    refine ⟨((a false,a true),(b false,b true)),?_,?_⟩
    · change Ideal.Quotient.mk _ (v false)+ -Ideal.Quotient.mk _ (w false)=0
      rw [node,add_neg_cancel]
    · apply Prod.ext
      · change red E false x (v false)+ -(red E false x (v true))=_
        rw [←sub_eq_add_neg,←map_sub]; exact ex.symm
      · change red E true z (w false)+ -(red E true z (w true))=_
        rw [←sub_eq_add_neg,←map_sub]; exact ez.symm
private theorem matched_of_eq (x z:L) (a b:Tor E)
    (eq : Ideal.Quotient.mk (axisIdeal E false x⊔axisIdeal E true z) a=Ideal.Quotient.mk _ b) :
    Matched x z (a:E) (b:E) := by
  obtain ⟨u,hu,v,hv,l⟩:=Submodule.mem_sup.mp (Ideal.Quotient.eq.mp eq)
  obtain ⟨r,rfl⟩:=Ideal.mem_span_singleton.mp hu
  obtain ⟨t,rfl⟩:=Ideal.mem_span_singleton.mp hv
  exact ⟨r,t,r.property,t.property,congrArg Subtype.val l.symm⟩
open RetainedCompression (Curve ordinate view height)
theorem restriction_kernel_summit8 (f : Curve (Polynomial L)) (ir : Irreducible f) (lo : 3≤f.degreeOf ordinate)
    (hi : f.degreeOf ordinate<74) (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (basis : PowerBasis ChartField E)
    (root : aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial MonicChart.Scalar) ChartField))=0)
    (x z:L) (nx:x≠0) (nz:z≠0) :
    (rawMap E x z).ker=coboundaries E := by
    ext u
    change rawMap E x z u=0 ↔ ∃ c:E,∀ s,IsIntegral (baseChart s) ((u.1 s:E)-c)
    rw [raw_zero]
    constructor
    · rintro ⟨v,w,iv,iw,ex,ez,node⟩
      have r:=split_of_paired_data_summit8 f ir lo hi bounded basis root x z nx nz
        (fun s=>(u.1 s:E)) u.property (fun b=>(v b:E)) (fun b=>(w b:E))
        ⟨iv,congr_of_eq E false x _ _ ex⟩ ⟨iw,congr_of_eq E true z _ _ ez⟩
        (matched_of_eq E x z _ _ node)
      obtain ⟨c,hc⟩:=r
      exact ⟨c,fun s=>by simpa [frame] using hc s⟩
    · rintro ⟨c,hc⟩
      have ic : IsIntegral torus c := by
        have ii:=(u.1 (false,false)).property.sub (order_mono (base_torus (false,false)) (hc (false,false)))
        simpa only [sub_sub_cancel] using ii
      let ct : Tor E:=⟨c,ic⟩
      let v (j b:Bool):Tor E:=u.1 (reference j b)-ct
      have start (j:Bool) : reference j false=(false,false) := by cases j <;> rfl
      refine ⟨v false,v true,(fun b=>hc _),(fun b=>hc _),?_,?_,?_⟩
      · apply congrArg (red E false x); simp only [v,start]; abel
      · apply congrArg (red E true z); simp only [v,start]; abel
      · rfl
end Lower6960.RetainedSurfaceClass
end
end Merged_R6960RetainedSurfaceClass
end Z6969Source0431
section Z6969Source0432
set_option autoImplicit true
section Merged_R6960RetainedTwistedBudget
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.RetainedTwistedRestriction
open K1_14 (L)
open ChartSections (Chart)
open MonicChart (ChartField)
open MonicFourChartDescent MonicChartLaurent RetainedRestrictionTorus ChartOverlapTests RetainedSurfaceClass
open Module Submodule LinearMap Algebra Polynomial
open scoped Polynomial Lower6960.RetainedSurfaceClass
open Lower6960.RetainedSurfaceClass (chartSpace congr_of_eq)
variable (E:Type) [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
open RetainedCompression (Curve ordinate view height)
theorem initial_summit8 (f:Curve (Polynomial L)) (ir:Irreducible f) (lo:3≤f.degreeOf ordinate) (hi:f.degreeOf ordinate<74)
    (bounded:height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395) (basis:PowerBasis ChartField E)
    (root:aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial MonicChart.Scalar) ChartField))=0)
    (x z:L) (nx:x≠0) (nz:z≠0) [FiniteDimensional L (Paired E x z)] {b:ℕ}
    (size:finrank L (Paired E x z)≤b) : Budget E 0 b := by
  have spaces:charts E 0=potentials E := by
    ext u; change (∀s t,Over s t 0 _ )↔_
    simp only [Over,pow_zero,one_mul]; rfl
  let e:=LinearEquiv.ofEq _ _ spaces
  let f₀:=(rawMap E x z).comp e.toLinearMap
  apply RetainedCodimension.from_map f₀ _ _ size
  ext u
  change e u∈(rawMap E x z).ker ↔ ∃ c:E,∀s, Regular s 0 ((u.1 s:E)-c)
  rw [restriction_kernel_summit8 E f ir lo hi bounded basis root x z nx nz]
  simp only [Regular,pow_zero,one_mul]; rfl
theorem actual_all_twists_summit8 (f:Curve (Polynomial L)) (ir:Irreducible f) (lo:3≤f.degreeOf ordinate) (hi:f.degreeOf ordinate<74)
    (bounded:height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395) (basis:PowerBasis ChartField E)
    (root:aeval basis.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial MonicChart.Scalar) ChartField))=0) :
    ∃ (x z:L) (nx:x≠0) (nz:z≠0) (m n s t:ℕ),
      ∃ (xf:Basis (Fin m) (Polynomial L) (chartImage E false x false)) (xi:Basis (Fin m) (Polynomial L) (chartImage E false x true))
        (zf:Basis (Fin n) (Polynomial L) (chartImage E true z false)) (zi:Basis (Fin n) (Polynomial L) (chartImage E true z true)),
        (transition E false x nx xf xi).det.degree=((-(t:ℤ):ℤ):WithBot ℤ) ∧
        (transition E true z nz zf zi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ) ∧
        Nonempty (Basis (Fin (f.degreeOf ordinate)) L (Crossing E x z)) ∧ IsReduced (Crossing E x z) ∧
        ∀ i:ℕ, Budget E i (s+(i+1)*t) := by
  have : FiniteDimensional ChartField E := basis.finite
  have : Algebra.IsSeparable ChartField E := MonicChartProbes.actual_separable_dense f ir lo (by omega) basis root
  obtain ⟨x,z,nx,nz,⟨B⟩,red⟩:=actual_crossing_dense E f ir lo (by omega) basis root
  have : FiniteDimensional L (Crossing E x z) := Module.Finite.of_basis B
  obtain ⟨m,⟨xf⟩,⟨xi⟩⟩:=native_frames E false x nx
  obtain ⟨n,⟨zf⟩,⟨zi⟩⟩:=native_frames E true z nz
  obtain ⟨finite,s,t,dt,ds,base⟩:=paired_bound E x z nx nz xf xi zf zi
  obtain ⟨fg,fo,d,ed,index⟩:=native_euler E false x nx xf xi
  have de : d= -(t:ℤ) := WithBot.coe_injective (ed.symm.trans dt)
  have : FiniteDimensional L (LineGlobals E false (atCoord false x z)) := fg
  have inject:=global_eval_injective E false x z nx nz xf
  have eRank := LinearMap.finrank_le_finrank_of_injective inject
  change finrank L (LineGlobals E false x)≤finrank L (Crossing E x z) at eRank
  have mrank:=node_rank_le E false x z nx nz xf
  have line : finrank L (LineObstructions E false x)≤t := by omega
  refine ⟨x,z,nx,nz,m,n,s,t,xf,xi,zf,zi,dt,ds,⟨B⟩,red,fun i=>?_⟩
  induction i with
  | zero => simpa only [zero_add,one_mul] using initial_summit8 E f ir lo hi bounded basis root x z nx nz base
  | succ i ih =>
    simpa only [Nat.succ_eq_add_one,Nat.add_mul,one_mul,Nat.add_assoc] using grow E i x nx ih line
end Lower6960.RetainedTwistedRestriction
end
end Merged_R6960RetainedTwistedBudget
section Merged_R6960MarkedVerticalProfile
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 13532
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open RetainedCompression (Curve ordinate view view_y height)
open RetainedRestrictionTorus RetainedSurfaceClass CollisionMarked Polynomial LineEuler Algebra Module Submodule Horner
open scoped Polynomial BigOperators Lower6960.MarkedEvaluation Lower6960.Horner Lower6960.RetainedSurfaceClass
local instance profileFieldDecidable_summit8 : DecidableEq ChartField := Classical.decEq _
variable {E:Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
theorem vertical_profile_summit8 (f:Curve (Polynomial L)) (ir:Irreducible f) (lo:3≤f.degreeOf ordinate) (hi:f.degreeOf ordinate<74)
    (bounded:height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395) (nonlin:¬RetainedLinear.GeometricallyLinear (view f))
    (b:PowerBasis ChartField E) (dim:b.dim=(view f).natDegree)
    (root:aeval b.gen ((RetainedLinear.toSeed (view f)).map (algebraMap (Polynomial Scalar) ChartField))=0)
    (x z:L) (nx:x≠0) (nz:z≠0) [IsReduced (Crossing E x z)] [FiniteDimensional L (Crossing E x z)]
    (small:finrank L (Crossing E x z)<K1.p) {n:ℕ}
    (zf:Basis (Fin n) (Polynomial L) (chartImage E true z false)) (zi:Basis (Fin n) (Polynomial L) (chartImage E true z true))
    (s:ℕ) (measure:(transition E true z nz zf zi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ)) :
    0<s ∧ 2*s<K1.p ∧ ∀(U:Finset L)(m:ℕ)(v:Fin m→E),(∀j,controlled E (s-1) U (v j)) →
      finrank Scalar (span Scalar (Set.range v))+s≤(view f).natDegree*s := by
  classical
  let Q:=RetainedLinear.toSeed (view f)
  have e0:Q.natDegree=(view f).natDegree:=RetainedLinear.toSeed_degree _
  have e1:(view f).natDegree=f.degreeOf ordinate:=view_y f
  have rank:finrank ChartField E=(view f).natDegree:=b.finrank.trans dim
  have gen:=generic_measure_eq_native (E:=E) true x z nx nz K1.p small zf zi s measure
  dsimp only at gen
  rw [generic_algebra_vertical] at gen
  obtain ⟨F,I,det⟩:=gen
  have positive:0<s := by
    by_contra! h
    have zd:s=0:=by omega
    rw [zd,Nat.cast_zero,neg_zero,WithBot.coe_zero] at det
    obtain ⟨w,ind,integ⟩:=constant_frame F I det
    have pos:0<finrank ChartField E:=Module.finrank_pos
    letI:Nonempty (Fin (finrank ChartField E)):=⟨⟨0,pos⟩⟩
    exact nonlin (actual_geometric_of_constants (view f) ((MulEquiv.irreducible_iff view).mpr ir)
      (by omega) b root w ind (Fintype.card_fin _) integ)
  have width (j:ℕ):(Q.coeff j).natDegree≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395 := by
    have d:(Q.coeff j).natDegree=((view f).coeff j).natDegree:=by
      simp only [Q,RetainedLinear.toSeed,Polynomial.coe_mapRingHom,coeff_map,natDegree_map_eq_of_injective (RetainedLinear.incl_injective L)]
    rw [d]
    by_cases z:(view f).coeff j=0
    · rw [z,natDegree_zero];omega
    · exact (Nat.le_add_right _ _).trans ((RetainedCompression.abscissa_coeff_height f 142395 j z).trans bounded)
  have hr (n':ℕ) (eq:n'=Q.natDegree)
      (F':Basis (Fin n') (Polynomial Scalar) (chartOrder (k:=Scalar) (E:=E) false))
      (I':Basis (Fin n') (Polynomial Scalar) (chartOrder (k:=Scalar) (E:=E) true))
      (dd:(normalizedTransition F' I').det.degree=((-(s:ℤ):ℤ):WithBot ℤ)) :
      s≤(Q.natDegree-1)*Lower6960.certifiedHeight (f.degreeOf ordinate) 142395 := by
    subst n'
    obtain ⟨d,dg,db⟩:=actual_horner_budget Q _ (by omega) width b.gen root
      (b.natDegree_minpoly.trans (dim.trans e0.symm)) F' I'
    have eq:d= -(s:ℤ):=WithBot.coe_injective (dg.symm.trans dd)
    rw [eq,neg_neg] at db
    exact_mod_cast db
  have cap:=hr _ (rank.trans e0.symm) F I det
  have tame:2*s<K1.p := by
    have h:2*((f.degreeOf ordinate-1)*Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)<K1.p := by
      exact (by decide +kernel : ∀j:Fin 74,2*((j.val-1)*Lower6960.certifiedHeight j.val 142395)<K1.p) ⟨_,hi⟩
    rw [e0,e1] at cap;omega
  refine ⟨positive,tame,fun U m v regular=>?_⟩
  have bound:=actual_vertical_rank F I s positive det U m v regular
  rwa [Fintype.card_fin,rank] at bound
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedVerticalProfile
section Merged_R6960MarkedProtocol
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxRecDepth 13532
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1 (K)
open K1_14 (L liftPoly)
open MonicChart (Scalar ChartField)
open RetainedCompression (Curve ordinate parameter view view_y height MarkedFiber)
open RetainedTwistedRestriction RetainedSurfaceClass CollisionMarked Polynomial Module Algebra Finset
open scoped Polynomial Lower6960.MarkedEvaluation Lower6960.RetainedSurfaceClass
theorem nonlinear_summit8 (T : Finset K) (label : K → L) (inj : Function.Injective label)
    (word : K → Polynomial L) (f : Curve (Polynomial L)) (ir : Irreducible f)
    (lo : 3≤f.degreeOf ordinate) (hi : f.degreeOf ordinate<74) (seed : 0<f.degreeOf parameter)
    (bounded : height 142395 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142395)
    (nonlin : ¬RetainedLinear.GeometricallyLinear (view f))
    (marks : ∀ γ∈T, MarkedFiber (view f) (label γ) (word γ)) :
    T.card≤rate (f.degreeOf ordinate)*f.degreeOf parameter+(f.degreeOf ordinate-1)*f.degreeOf ordinate := by
  classical
  let P:=view f
  let Q:(Polynomial ChartField):=(RetainedLinear.toSeed P).map (algebraMap (Polynomial Scalar) ChartField)
  have pi:Irreducible P:=(MulEquiv.irreducible_iff view).mpr ir
  have degP:P.natDegree=f.degreeOf ordinate:=view_y f
  have seedI:=RetainedLinear.toSeed_irreducible pi (by omega : 0<P.natDegree)
  have degS: (RetainedLinear.toSeed P).natDegree=P.natDegree:=RetainedLinear.toSeed_degree P
  have qi:Irreducible Q := (seedI.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map.mp seedI
  letI : Fact (Irreducible Q):=⟨qi⟩
  let E:=AdjoinRoot Q
  let b:PowerBasis ChartField E:=AdjoinRoot.powerBasis qi.ne_zero
  have root:aeval b.gen Q=0 := (AdjoinRoot.aeval_eq Q).trans (AdjoinRoot.mk_self)
  have dim:b.dim=P.natDegree:=(natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial Scalar) ChartField)
    (RetainedLinear.toSeed P)).trans degS
  have : FiniteDimensional ChartField E:=b.finite
  have : Algebra.IsSeparable ChartField E:=MonicChartProbes.actual_separable_dense f ir lo (by omega) b root
  letI : CharP Scalar K1.p:=charP_of_injective_ringHom inner.injective K1.p
  obtain ⟨x,z,nx,nz,m,n,s,t,xf,xi,zf,zi,dt,ds,⟨B⟩,reduced,surface⟩:=
    actual_all_twists_summit8 E f ir lo hi bounded b root
  have : FiniteDimensional L (Crossing E x z):=Module.Finite.of_basis B
  have small:finrank L (Crossing E x z)<K1.p := by
    rw [finrank_eq_card_basis B,Fintype.card_fin];exact hi.trans (by decide)
  obtain ⟨positive,tame,vrank⟩:=vertical_profile_summit8 f ir lo hi bounded nonlin b dim root x z nx nz small zf zi s ds
  have tariff:=actual_horizontal_horner_dense f ir lo (by omega) b root x z nx nz K1.p small xf xi t dt
  obtain ⟨δf,δi,nf,ni,df,di,xc,zc,tail⟩:=
    actual_measured_discriminants x z nx nz K1.p small xf xi zf zi s t ds dt
  let S:=T.image label
  let wt (z:L):(Polynomial L):=word (Function.invFun label z)
  have mark (z:L) (mem:z∈S):MarkedFiber P z (wt z) := by
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp mem
    change MarkedFiber P _ (word (Function.invFun label (label a)))
    rw [Function.leftInverse_invFun inj];exact marks a ha
  have pn:projectedRaw P≠0:=by intro zero;have eq:=projectedRaw_degree P;rw [zero,natDegree_zero] at eq;omega
  have bound:=all_labels (E:=E) K1.p P pn (by omega) (degP ▸ hi.trans (by decide : 74<K1.p))
    (f.degreeOf parameter) seed b dim (projected_root_of_seed P b.gen root) s t positive tame
    (degP.symm ▸ tariff) (by simpa only [Nat.sub_add_cancel positive] using surface (s-1))
    δf δi nf ni df di xc zc tail S wt mark vrank
  rwa [show S.card=T.card from card_image_of_injective _ inj,degP] at bound
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedProtocol
end Z6969Source0432
section Z6969Source0433
set_option autoImplicit true
namespace Research6969.FarSummitFactorPrice
open Polynomial Finset
open K1 (K I p)
open K1_14 (L liftPoly)
open Lower6960
open RetainedShortening (Word)
open RetainedCompression (Curve ordinate parameter view view_y view_z
  MarkedFiber no_zero_degree constant_price specialize height evaluate_view evaluate
  aggregate box_iff abscissa_le_height pure_node_price_summit8)
open RetainedLinear (GeometricallyLinear)
open CurvatureSquares (Ordinate zView xView ordEval)
open scoped Polynomial
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000
abbrev agreement : ℕ := 178324
abbrev wordDegree : ℕ := 142395
abbrev rate := MarkedEvaluation.rate
theorem rate_mono : Monotone rate := by
  intro e n le
  unfold rate MarkedEvaluation.rate
  exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 9 le) _) (Nat.sub_le_sub_right le 1))
    (Nat.mul_le_mul_left 2 le)) 1
private theorem vote_scale : CurvatureVotes.VoteScale agreement wordDegree 20 :=
  Or.inl (by decide +kernel)
private theorem word_roots {U : Finset K} (s : K → K[X]) (label : K → L) (Q : Ordinate)
    (H : ∀ γ∈U, MarkedFiber Q (label γ) (liftPoly (s γ))) :
    ∀ γ∈U, ordEval (label γ) ((s γ).map (algebraMap K L)) Q=0 := by
  intro γ hγ
  change Q.eval₂ (mapRingHom (evalRingHom (label γ))) (liftPoly (s γ))=0
  rw [← eval_map]
  exact (H γ hγ).root
theorem factor {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K → L) (inject : Function.Injective label)
    {Q : Ordinate} (ir : Irreducible Q) (n : ℕ) (lo : 3≤n) (hi : n<74)
    (degree : Q.natDegree≤n) (mark : ∀ γ∈T, MarkedFiber Q (label γ) (liftPoly (s γ))) :
    T.card≤rate n*(zView Q).natDegree+(n-1)*Q.natDegree := by
  classical
  rcases T.eq_empty_or_nonempty with empty | ⟨γ,hγ⟩
  · simp [empty]
  let q := view.symm Q
  let e := Q.natDegree
  let v := (zView Q).natDegree
  have qp : Irreducible q := (MulEquiv.irreducible_iff view.symm).mpr ir
  have y : q.degreeOf ordinate=e := by rw [← view_y, RingEquiv.apply_symm_apply]
  have z : q.degreeOf parameter=v := by rw [← view_z, RingEquiv.apply_symm_apply]
  have pos : 0<e := no_zero_degree (mark γ hγ)
  have tRate : 24≤rate n := (by decide : 24≤rate 3).trans (rate_mono lo)
  have vRate : 20≤rate n := (by decide : 20≤24).trans tRate
  have budget : e≤(n-1)*e := Nat.le_mul_of_pos_left _ (by omega)
  have inj : Set.InjOn label (T : Set K) := inject.injOn
  by_cases hv : v=0
  · have Sinj : Set.InjOn (fun x=>liftPoly (s x)) (T:Set K) :=
      (Polynomial.map_injective _ (algebraMap K L).injective).comp_injOn words.distinct
    exact (constant_price Q T label (fun x=>liftPoly (s x)) Sinj hv mark).trans
      (budget.trans (Nat.le_add_left ..))
  have roots := word_roots s label Q mark
  by_cases linear : e=1
  · have count := CurvatureSquares.irreducible_linear_node words (algebraMap K L) label inj
      (by decide) vote_scale Q ir linear roots
    exact count.trans (Nat.add_le_add (Nat.mul_le_mul_right _ vRate) (pos.trans_le budget))
  have el : 2≤e := by omega
  by_cases tall : Lower6960.certifiedHeight e wordDegree < height wordDegree q
  · let param (j : T) := label j.val
    let root (j : T) := liftPoly (s j.val)
    have deg (j : T) : (root j).natDegree≤wordDegree := by
      simpa only [root,liftPoly,natDegree_map_eq_of_injective (algebraMap K L).injective]
        using words.degree j.val j.property
    have rootsF (j : T) : evaluate (param j) (root j) q=0 := by
      rw [evaluate_view,RingEquiv.apply_symm_apply]
      exact (mark j.val j.property).root
    by_cases high : 12 ≤ e
    · rw [Lower6960.certifiedHeight, if_pos high] at tall
      obtain ⟨G,_,nondiv,box,_,rootsG⟩ :=
        Lower6960.FarHighCompression.escape param root wordDegree (by decide) deg q qp.ne_zero el y z rootsF tall
      have ⟨gy,gz⟩ := (box_iff _ _ _).mp box
      have price := Lower6960.FarHighCompression.proper_cut_price T label (fun j=>liftPoly (s j))
        inj q G qp nondiv pos y z gy gz (fun j hj=>rootsF ⟨j,hj⟩)
        (fun j hj=>rootsG ⟨j,hj⟩)
      have ceiling : 43*e≤rate n := by
        have ratio : 43*e≤rate e :=
          (by decide +kernel : ∀ i : Fin 74, 12 ≤ i.val → 43*i.val ≤ rate i.val)
            ⟨_,degree.trans_lt hi⟩ high
        exact ratio.trans (rate_mono degree)
      exact (price.trans (Nat.mul_le_mul_right _ ceiling)).trans (Nat.le_add_right ..)
    · rw [Lower6960.certifiedHeight, if_neg high] at tall
      obtain ⟨G,_,nondiv,box,_,rootsG⟩ :=
        Lower6960.FarDenseCompression.escape param root wordDegree (by decide) deg q qp.ne_zero el y z rootsF tall
      have ⟨gy,gz⟩ := (box_iff _ _ _).mp box
      have price := Lower6960.FarDenseCompression.proper_cut_price T label (fun j=>liftPoly (s j))
        inj q G qp nondiv pos y z gy gz (fun j hj=>rootsF ⟨j,hj⟩)
        (fun j hj=>rootsG ⟨j,hj⟩)
      have ceiling : 21*e≤rate n := by
        by_cases two : e=2
        · rw [two]; exact (by decide : 21*2 ≤ rate 3).trans (rate_mono lo)
        have three : 3≤e := by omega
        have ratio : 21*e≤rate e :=
          (by decide +kernel : ∀ i : Fin 74, 3 ≤ i.val → 21*i.val ≤ rate i.val)
            ⟨_,degree.trans_lt hi⟩ three
        exact ratio.trans (rate_mono degree)
      exact (price.trans (Nat.mul_le_mul_right _ ceiling)).trans (Nat.le_add_right ..)
  · have wt := Nat.le_of_not_gt tall
    by_cases two : e=2
    · have D : 2*(xView Q).natDegree<p := by
        have a := abscissa_le_height q wordDegree
        rw [RingEquiv.apply_symm_apply] at a
        exact (Nat.mul_le_mul_left 2 (a.trans wt)).trans_lt (by rw [two]; decide)
      have count := CurvatureSquares.degree_two_count words (algebraMap K L) label inj
        (by decide) vote_scale Q ir two D roots
      have add : 2≤(n-1)*e := el.trans budget
      exact count.trans (Nat.add_le_add
        (Nat.mul_le_mul_right _ (show max 8 20≤rate n from vRate)) add)
    have three : 3≤q.degreeOf ordinate := by rw [y]; omega
    have mark' (j : K) (hj : j ∈ T) : MarkedFiber (view q) (label j) (liftPoly (s j)) := by
      simpa only [q,RingEquiv.apply_symm_apply] using mark j hj
    have charge : T.card≤rate (q.degreeOf ordinate)*(q.degreeOf parameter)+
        (q.degreeOf ordinate-1)*q.degreeOf ordinate := by
      by_cases pure : GeometricallyLinear (view q)
      · have irr : Irreducible (view q) := (MulEquiv.irreducible_iff view).mpr qp
        have pos' : 0<(view q).natDegree := by rw [view_y];omega
        have nodes := RetainedLinear.pure_of_geometrically_linear w (view q) irr pos' pure
        have bound := pure_node_price_summit8 words label inj (view q) irr pos' nodes mark'
        rw [view_z] at bound
        exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ((by decide : 20≤rate 3).trans (rate_mono three)))
          (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))))
      · exact MarkedEvaluation.nonlinear_summit8 T label inject (fun j=>liftPoly (s j)) q qp three
          (y.symm ▸ degree.trans_lt hi) (Nat.pos_of_ne_zero (z.symm ▸ hv)) (y.symm ▸ wt) pure mark'
    rw [y,z] at charge
    exact charge.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (rate_mono degree))
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right degree 1)))
theorem price {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K → L) (inject : Function.Injective label)
    (P : Ordinate) (pn : P≠0) (n B : ℕ) (lo : 3≤n) (hi : n<74)
    (degree : P.natDegree≤n) (bound : (zView P).natDegree≤B)
    (marks : ∀ γ∈T, MarkedFiber P (label γ) (liftPoly (s γ))) :
    T.card≤rate n*B+(n-1)*P.natDegree := by
  have chosen := aggregate P T label (fun j=>liftPoly (s j)) (rate n) (n-1) pn marks (by
    intro Q ir dvd U sub mark
    have W : Word agreement wordDegree w s U :=
      ⟨words.distinct.mono sub,fun j hj=>words.degree j (sub hj),fun j hj=>words.hits j (sub hj)⟩
    exact factor W label inject ir n lo hi ((natDegree_le_of_dvd dvd pn).trans degree) mark)
  exact chosen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)
end Research6969.FarSummitFactorPrice
end Z6969Source0433
end
end UnitSummitFactor7101
