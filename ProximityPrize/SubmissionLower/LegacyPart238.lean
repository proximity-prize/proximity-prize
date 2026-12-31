import ProximityPrize.SubmissionLower.CrossingResidues
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

section PackLegacyPart233
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
end PackLegacyPart233

section PackLegacyPart236
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
-- Source module LegacyPart234
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960CollisionMarkedAxisLaurent
section Merged_R6960CollisionMarkedAxis
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber MonicFourChartDescent ChartOverlapTests RetainedRestrictionTorus
open RetainedSurfaceClass Polynomial
open scoped Polynomial Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Lower6960.MonicChartProbes
open Lower6960.RetainedSurfaceClass (oriented_var oriented_const finite_along embedBase)
variable {E : Type} [Field E] [Algebra ChartField E]
@[instance_reducible] def linePlaneAlgebra (j b : Bool) : Algebra (Plane L) E :=
  ((algebraMap (baseChart (reference j b)) E).comp (oriented j b).toRingHom).toAlgebra
def linePlaneOrder (j b:Bool) :
    let : Algebra (Plane L) E := linePlaneAlgebra j b
    Order L E ≃+* integralClosure (baseChart (reference j b)) E := by
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  let A := Plane L
  let T := baseChart (reference j b)
  let orient := oriented j b
  let : Algebra A T := orient.toRingHom.toAlgebra
  let : IsScalarTower A T E := IsScalarTower.of_algebraMap_eq fun _=>rfl
  have ai : Algebra.IsIntegral A T := ⟨fun t=>by
    obtain ⟨u,rfl⟩ := orient.surjective t
    exact isIntegral_algebraMap (x:=u)⟩
  let : Algebra.IsIntegral A T := ai
  refine {
    toFun := fun x=>⟨x,(x.property.tower_top (A:=T))⟩
    invFun := fun x=>⟨x,isIntegral_trans (x:E) x.property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl
    map_mul' := fun _ _=>rfl
    map_add' := fun _ _=>rfl }
local instance markedAxisRing (j:Bool) (z:L) : CommRing (Axis E j z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E j z)
local instance axisPlaneFibreRing [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (sliceIdeal E z)
def lineOrderMap (j b:Bool) (z:L) :
    let : Algebra (Plane L) E := linePlaneAlgebra j b
    Order L E→+* Axis E j z := by
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  let toTor := (intoTorus E (reference j b)).comp (linePlaneOrder (E:=E) j b).toRingHom
  exact (Ideal.Quotient.mk (axisIdeal E j z)).comp toTor
theorem lineOrderMap_range (j b:Bool) (z:L) :
    let : Algebra (Plane L) E := linePlaneAlgebra j b
    ∀ v : Axis E j z,
      (∃ x : Order L E,lineOrderMap (E:=E) j b z x=v) ↔ v∈chartImage E j z b := by
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  dsimp only
  intro v
  constructor
  · rintro ⟨x,rfl⟩
    let w := linePlaneOrder (E:=E) j b x
    exact ⟨intoTorus E (reference j b) w,w.property,rfl⟩
  · rintro ⟨u,hu,eq⟩
    let w : integralClosure (baseChart (reference j b)) E := ⟨u,hu⟩
    refine ⟨(linePlaneOrder (E:=E) j b).symm w,?_⟩
    change red E j z (intoTorus E (reference j b)
      (linePlaneOrder j b ((linePlaneOrder j b).symm w)))=v
    rw [RingEquiv.apply_symm_apply]
    exact eq
variable [FiniteDimensional ChartField E]
theorem lineOrderMap_ker (j b:Bool) (z:L) (nz:z≠0) :
    let : Algebra (Plane L) E := linePlaneAlgebra j b
    RingHom.ker (lineOrderMap (E:=E) j b z)=sliceIdeal E z := by
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  let s := reference j b
  let PlaneBase := Plane L
  let A := baseChart s
  let B := Order L E
  let B' := integralClosure A E
  let orient := oriented j b
  let via := linePlaneOrder (E:=E) j b
  let baseCut : PlaneBase := Polynomial.X-C (C z)
  let a := orient baseCut
  have aval : (a:ChartField)=divisor j z := by
    change (orient (Polynomial.X-C (C z)):ChartField)=_
    rw [map_sub]
    change ((orient Polynomial.X):ChartField)-((orient (C (C z))):ChartField)=_
    rw [Lower6960.RetainedSurfaceClass.oriented_var,Lower6960.RetainedSurfaceClass.oriented_const]
    rfl
  have an : a≠0 := (map_ne_zero_iff _ orient.injective).mpr (X_sub_C_ne_zero _)
  let : UniqueFactorizationMonoid A :=
    (MonicChartProbes.planeEquiv s).toMulEquiv.uniqueFactorizationMonoid inferInstance
  have cop : IsRelPrime a (edge s (opposite s)) := by
    cases j
    · have cutval : xcut s z=a := by
        apply Subtype.ext
        rw [xcut_value,aval]
        rw [show localFrame s false=1 from rfl,div_one]
      rw [←cutval]
      exact (IsRelPrime.mul_right_iff.mp (boundary_rel s z 1 nz one_ne_zero)).1.symm
    · have cutval : zcut s z=a := by
        apply Subtype.ext
        rw [zcut_value,aval]
        rw [show localFrame s true=1 from rfl,div_one]
      rw [←cutval]
      exact (IsRelPrime.mul_right_iff.mp (boundary_rel s 1 z one_ne_zero nz)).2.symm
  have mapped : intoTorus E s (via (algebraMap PlaneBase B baseCut))=cut E j z := by
    apply Subtype.ext
    change algebraMap ChartField E (a:ChartField)=algebraMap ChartField E (divisor j z)
    rw [aval]
  ext r
  change lineOrderMap (E:=E) j b z r=0 ↔ r∈Ideal.span {algebraMap PlaneBase B baseCut}
  rw [Ideal.mem_span_singleton]
  change red E j z (intoTorus E s (via r))=0 ↔ algebraMap PlaneBase B baseCut∣r
  constructor
  · intro zero
    have hmem : intoTorus E s (via r)∈Ideal.span {cut E j z} :=
      Ideal.Quotient.eq_zero_iff_mem.mp zero
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hmem
    have value : (r:E)=algebraMap A E a*(w:E) := by
      have h := congrArg (fun r:Tor E=>(r:E)) hw
      change (r:E)=algebraMap ChartField E (divisor j z)*(w:E) at h
      change (r:E)= algebraMap ChartField E (a:ChartField)*(w:E)
      rwa [aval]
    obtain ⟨n,hn⟩ := clear_torus s (w:E) w.property
    have reg : IsIntegral A (w:E) := by
      have reg_a : IsIntegral A (algebraMap A E a*(w:E)) := value ▸ (via r).property
      let g := edge s (opposite s)
      have gn : g≠0 := fun eq=>edge_ne s (opposite s) (congrArg Subtype.val eq)
      exact NormalizedFiber.integral_of_coprime_clearings ChartField an (pow_ne_zero _ gn) cop.pow_right
        _ reg_a (by rw [map_pow]; exact hn)
    let w' : B' := ⟨w,reg⟩
    refine ⟨via.symm w',Subtype.ext ?_⟩
    exact value
  · rintro ⟨q,rfl⟩
    change Ideal.Quotient.mk (axisIdeal E j z)
      (intoTorus E s (via (algebraMap PlaneBase B baseCut*q)))=0
    rw [map_mul,map_mul,map_mul,mapped]
    have eq : Ideal.Quotient.mk (axisIdeal E j z) (cut E j z)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [eq,zero_mul]
private def quotientEmbedding {B C : Type*} [CommRing B] [CommRing C]
    (f : B→+*C) (I : Ideal B) (ker : RingHom.ker f=I) :
    { h : (B⧸I)→+*C // Function.Injective h ∧ ∀ x:B,h (Ideal.Quotient.mk I x)=f x } := by
  have kills (r:B) (hr:r∈I) : f r=0 := by
    have mem : r∈RingHom.ker f := by rw [ker]; exact hr
    exact RingHom.mem_ker.mp mem
  exact ⟨Ideal.Quotient.lift I f kills,
    RingHom.lift_injective_of_ker_le_ideal I kills (le_of_eq ker),
    fun _=>rfl⟩
def lineFibreData (j b:Bool) (z:L) (nz:z≠0) :
    let : Algebra (Plane L) E := linePlaneAlgebra j b
    let f : Order L E→+*Axis E j z := lineOrderMap (E:=E) j b z
    { h : Fiber E z→+*Axis E j z // Function.Injective h ∧
      (∀ r:Order L E,h (quotientMap E z r)=f r) ∧
      ∀ v:Axis E j z,(∃ x:Fiber E z,h x=v) ↔ v∈chartImage E j z b } := by
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  let f : Order L E→+*Axis E j z := lineOrderMap (E:=E) j b z
  let I := sliceIdeal E z
  have ker : RingHom.ker f = I := lineOrderMap_ker j b z nz
  let q := quotientEmbedding (B:=Order L E) (C:=Axis E j z) f I ker
  have range (v:Axis E j z) : (∃ x:Fiber E z,q.val x=v) ↔ v∈chartImage E j z b := by
    rw [←lineOrderMap_range (E:=E) j b z v]
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨u,(q.property.2 u).symm.trans hr⟩
    · rintro ⟨u,hu⟩
      exact ⟨quotientMap E z u,(q.property.2 u).trans hu⟩
  exact ⟨q.val,q.property.1,q.property.2,range⟩
theorem lineFibreData_scalar (j b:Bool) (z:L) (nz:z≠0) (g:(Polynomial L)) :
    let : Algebra (Plane L) E := linePlaneAlgebra j b
    let h : Fiber E z→+*Axis E j z := (lineFibreData (E:=E) j b z nz).val
    h (baseMap E z g)=polyMap E j z b g := by
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  let e := lineFibreData (E:=E) j b z nz
  let s := reference j b
  let A := baseChart s
  let orient := oriented j b
  let u := algebraMap (Plane L) (Order L E) (C g)
  change e.val (quotientMap E z u)=_
  rw [e.property.2.1]
  have he : linePlaneOrder (E:=E) j b u=algebraMap A (integralClosure A E) (orient (C g)) := rfl
  change Ideal.Quotient.mk (axisIdeal E j z) (intoTorus E s (linePlaneOrder j b u))=_
  rw [he]
  change Ideal.Quotient.mk (axisIdeal E j z) (Lower6960.RetainedSurfaceClass.embedBase E s (orient (C g)))=_
  rw [Lower6960.RetainedSurfaceClass.finite_along]
  rfl
@[instance_reducible] def axisPlaneAlgebra (b:Bool) : Algebra (Plane L) E :=
  linePlaneAlgebra true b
abbrev axisPlaneOrder (b:Bool) := linePlaneOrder (E:=E) true b
abbrev axisFibreData (b:Bool) (z:L) (nz:z≠0) :=
  lineFibreData (E:=E) true b z nz
theorem axisFibreData_scalar (b:Bool) (z:L) (nz:z≠0) (g:(Polynomial L)) :
    let : Algebra (Plane L) E := axisPlaneAlgebra b
    let h : Fiber E z→+*Axis E true z := (axisFibreData (E:=E) b z nz).val
    h (baseMap E z g)=polyMap E true z b g :=
  lineFibreData_scalar true b z nz g
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxis
section Merged_R6960CollisionMarkedAxisLaurent
set_option maxRecDepth 18000
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
open Lower6960.LineEuler (chartLocalization)
variable {E : Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
local instance axisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
local instance axisFibreRing [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (sliceIdeal E z)
abbrev LaurentFibreComparison (R Λ B U : Type*) [CommRing R] [CommRing Λ] [CommRing B]
    [CommRing U] [Algebra R Λ] [Algebra R B] [Algebra Λ U] (φ:B→+*U) :=
  { e : (Λ ⊗[R] B) ≃ₐ[Λ] U // ∀ v:B,e (1 ⊗ₜ[R] v)=φ v }
def axisLaurentData (b:Bool) (z:L) (nz:z≠0) :
    let : Algebra (Plane L) E := axisPlaneAlgebra b
    let φ : Fiber E z→+*Axis E true z := (axisFibreData (E:=E) b z nz).val
    let : Algebra (Polynomial L) (Laurent L) := (chartEmbedding b).toRingHom.toAlgebra
    let : Algebra (Polynomial L) (Fiber E z) := CollisionMarked.fibreAlgebra z
    LaurentFibreComparison (Polynomial L) (Laurent L) (Fiber E z) (Axis E true z) φ := by
  let : Algebra (Plane L) E := axisPlaneAlgebra b
  let R := (Polynomial L)
  let Λ := Laurent L
  let B := Fiber E z
  let U := Axis E true z
  let data := axisFibreData (E:=E) b z nz
  let φ : B→+*U := data.val
  let : Algebra R Λ := (chartEmbedding b).toRingHom.toAlgebra
  let : Algebra R B := CollisionMarked.fibreAlgebra z
  let two : Algebra B U := φ.toAlgebra
  let : Algebra B U := two
  let : SMul B U := two.toSMul
  let : SMul R B := (inferInstance : Algebra R B).toSMul
  let : Algebra R U := ((axisLaurent E true z).comp (chartEmbedding b).toRingHom).toAlgebra
  let : IsScalarTower R Λ U := IsScalarTower.of_algebraMap_eq fun _=>rfl
  have scal (f : R) : φ (algebraMap R B f)=algebraMap R U f := by
    change φ (baseMap E z f)=((axisLaurent E true z).comp (chartEmbedding b).toRingHom) f
    rw [axisFibreData_scalar, signed_chart]
  let : IsScalarTower R B U := IsScalarTower.of_algebraMap_eq fun f=>(scal f).symm
  let S := Submonoid.powers (Polynomial.X : R)
  let f : B→ₗ[R]U := (IsScalarTower.toAlgHom R B U).toLinearMap
  have lifts (w:U) : ∃ n:ℕ,∃ v:B,(chartEmbedding b (Polynomial.X:R))^n • w=f v := by
    let orig := nativeMap E true z b
    let : IsLocalizedModule S orig := native_localization E true z nz b
    obtain ⟨⟨u,t⟩,rel⟩ := IsLocalizedModule.surj S orig w
    obtain ⟨n,ne⟩ := t.property
    obtain ⟨v,hv⟩ := (data.property.2.2 u.val).mpr u.property
    refine ⟨n,v,?_⟩
    change (chartEmbedding b (t:R)) • w=u.val at rel
    rw [←ne,map_pow,←hv] at rel
    exact rel
  let : IsLocalizedModule S f := isChartLocalization_of_clearing b f
    (fun x y h=>data.property.1 h) lifts
  let : IsLocalization S Λ := Lower6960.LineEuler.chartLocalization b
  letI : IsLocalization (Algebra.algebraMapSubmonoid B S) U :=
    isLocalizedModule_iff_isLocalization.mp (inferInstance : IsLocalizedModule S f)
  let push : Algebra.IsPushout R B Λ U := Algebra.isPushout_of_isLocalization S Λ B U
  letI : Algebra.IsPushout R Λ B U := push.symm
  refine ⟨Algebra.IsPushout.equiv R Λ B U,fun v=>?_⟩
  rw [Algebra.IsPushout.equiv_tmul,map_one,one_mul]
  rfl
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisLaurent
end ZMerged_R6960CollisionMarkedAxisLaurent
section ZMerged_R6960CollisionMarkedFibreNormalization
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial Module Algebra
open scoped Polynomial
variable {A K V : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing V] [Algebra A V] [Algebra K V] [IsScalarTower A K V]
  [FiniteDimensional K V]
private theorem small_fields_separable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    (p : ℕ) [CharP K p] (small : finrank K L<p) : Algebra.IsSeparable K L := by
  constructor
  intro x
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  exact (separable_iff_derivative_ne_zero (minpoly.irreducible hx)).mpr
    (CurvatureSquares.derivative_ne_zero_of_natDegree_pos_lt_char p _ (minpoly.natDegree_pos hx)
      ((minpoly.natDegree_le x).trans_lt small))
theorem reduced_normalization_finite [IsReduced V] (p : ℕ) [CharP K p]
    (small : finrank K V<p) : Module.Finite A (integralClosure A V) := by
  classical
  let : IsArtinianRing V := isArtinian_of_tower K (inferInstance : IsArtinian K V)
  let I := MaximalSpectrum V
  let L (i : I) := V ⧸ i.asIdeal
  let : ∀ i : I, Field (L i) := fun i=>@Ideal.Quotient.field V _ i.asIdeal i.isMaximal
  let : ∀ i : I, Algebra K (L i) := fun i=>inferInstanceAs (Algebra K (V ⧸ i.asIdeal))
  let : ∀ i : I, Algebra A (L i) := fun i=>inferInstanceAs (Algebra A (V ⧸ i.asIdeal))
  let : ∀ i : I, IsScalarTower A K (L i) := fun i=>
    IsScalarTower.of_algebraMap_eq (R:=A) (S:=K) (A:=L i) fun a=>by
      change Ideal.Quotient.mk _ (algebraMap A V a)=Ideal.Quotient.mk _ (algebraMap K V (algebraMap A K a))
      rw [←IsScalarTower.algebraMap_apply A K V]
  let projK (i : I) : V→ₗ[K]L i := (IsScalarTower.toAlgHom K V (L i)).toLinearMap
  have surj (i : I) : Function.Surjective (projK i) := Ideal.Quotient.mk_surjective
  let : ∀ i : I, FiniteDimensional K (L i) := fun i=>FiniteDimensional.of_surjective (projK i) (surj i)
  let : ∀ i : I, Algebra.IsSeparable K (L i) := fun i=>small_fields_separable p
    ((LinearMap.finrank_le_finrank_of_surjective (f:=projK i) (surj i)).trans_lt small)
  let : ∀ i : I, Module.Finite A (integralClosure A (L i)) := fun i=>
    IsIntegralClosure.finite A K (L i) (integralClosure A (L i))
  let proj (i : I) : V→ₐ[A]L i := IsScalarTower.toAlgHom A V (L i)
  let j : integralClosure A V →ₗ[A] (∀ i : I,integralClosure A (L i)) := {
    toFun := fun v i=>⟨proj i (v:V),v.property.map (proj i)⟩
    map_add' := fun x y=>funext fun i=>Subtype.ext (map_add (proj i) _ _)
    map_smul' := fun a x=>funext fun i=>Subtype.ext ((proj i).toLinearMap.map_smul a (x:V)) }
  have ji : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply (IsArtinianRing.equivPi V).injective
    funext i
    exact congrArg Subtype.val (congrFun h i)
  exact Module.Finite.of_injective j ji
omit [IsPrincipalIdealRing A] in
theorem integral_elements_localize (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra K V] [IsScalarTower A K V] [FiniteDimensional K V] :
    IsLocalizedModule (nonZeroDivisors A) (integralClosure A V).val.toLinearMap := by
  let j := (integralClosure A V).val.toLinearMap
  constructor
  · intro r
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun x : V=>(r:A) • x)
    have rK : algebraMap A K (r:A)≠0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp r.property)
    refine ⟨?_,?_⟩
    · intro x y eq
      apply smul_right_injective V rK
      simpa only [IsScalarTower.algebraMap_smul K] using eq
    · intro y
      refine ⟨(algebraMap A K (r:A))⁻¹ • y,?_⟩
      change (r:A) • ((algebraMap A K (r:A))⁻¹ • y)=y
      calc
        _ = (algebraMap A K (r:A)) • ((algebraMap A K (r:A))⁻¹ • y) :=
          (IsScalarTower.algebraMap_smul K _ _).symm
        _ = y := by rw [smul_smul,mul_inv_cancel₀ rK,one_smul]
  · intro x
    have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
    have : Algebra.IsAlgebraic A V := Algebra.IsAlgebraic.trans A K V
    obtain ⟨r,nz,h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=A) x).exists_integral_multiple
    exact ⟨⟨⟨r • x,h⟩,⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩⟩,rfl⟩
  · intro a b eq
    exact ⟨1,congrArg (1 • ·) (Subtype.ext eq)⟩
theorem reduced_normalization_basis [IsReduced V] (p : ℕ) [CharP K p]
    (small : finrank K V<p) :
    ∃ (b : Basis (Fin (finrank K V)) A (integralClosure A V))
      (bk : Basis (Fin (finrank K V)) K V),∀ i,bk i=(b i:V) := by
  let N := integralClosure A V
  let : Module.Finite A N := reduced_normalization_finite (K:=K) p small
  let : Module.IsTorsionFree A V := Module.IsTorsionFree.of_smul_eq_zero fun r x hx=>by
    by_cases h : r=0
    · exact Or.inl h
    · have nz := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr h
      rw [←IsScalarTower.algebraMap_smul K] at hx
      exact Or.inr ((smul_eq_zero_iff_right nz).mp hx)
  let : Module.IsTorsionFree A N := inferInstanceAs (Module.IsTorsionFree A (integralClosure A V))
  let j := N.val.toLinearMap
  let : IsLocalizedModule (nonZeroDivisors A) j := integral_elements_localize K
  let b := Module.finBasis A N
  let bk := b.ofIsLocalizedModule K (nonZeroDivisors A) j
  have rank : finrank A N=finrank K V := by
    simpa only [Fintype.card_fin] using (finrank_eq_card_basis bk).symm
  refine ⟨b.reindex (finCongr rank),bk.reindex (finCongr rank),fun i=>?_⟩
  rw [Basis.reindex_apply,Basis.reindex_apply,Basis.ofIsLocalizedModule_apply]
  rfl
end
end Lower6960.CollisionMarked
end ZMerged_R6960CollisionMarkedFibreNormalization
section ZMerged_R6960CollisionMarkedIndexSpecialization
section Merged_R6960CollisionMarkedFibreIndex
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Algebra Module Matrix Polynomial CollisionTame
open scoped Matrix Polynomial BigOperators
variable {A K B V : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [Algebra A B] [CommRing V] [IsReduced V] [Algebra A V]
  [Algebra K V] [IsScalarTower A K V] [FiniteDimensional K V]
theorem reduced_fibre_index {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℕ) [CharP K p] (small : finrank K V<p)
    (φ : B→ₐ[A]V) (b : Basis I A B)
    (bk : Basis I K V) (induced : ∀ i,bk i=φ (b i)) :
    ∃ (n : Basis I A (integralClosure A V)) (D : Matrix I I A),
      D.det≠0 ∧ (traceMatrix A n).det≠0 ∧
      (∃ lift : B→ₐ[A]integralClosure A V,
        (∀ x,(lift x:V)=φ x) ∧ D=n.toMatrix (fun i=>lift (b i))) ∧
      traceMatrix A b=D.transpose*traceMatrix A n*D ∧
      (∀ v : V,IsIntegral A v→∃ u : B,φ u=algebraMap A V D.det*v) := by
  classical
  let N := integralClosure A V
  let : Module.Finite A B := Module.Finite.of_basis b
  let lift : B→ₐ[A]N := φ.codRestrict N (fun x=>(Algebra.IsIntegral.isIntegral x).map φ)
  obtain ⟨n0,nk0,h0⟩ := reduced_normalization_basis (A:=A) p small
  let t : Fin (finrank K V) ≃ I := (Fintype.equivFinOfCardEq (finrank_eq_card_basis bk).symm).symm
  let n := n0.reindex t
  let nk := nk0.reindex t
  have hn (i : I) : nk i=(n i:V) := by
    rw [show nk i=nk0 (t.symm i) from Basis.reindex_apply _ _ _,
      show n i=n0 (t.symm i) from Basis.reindex_apply _ _ _]
    exact h0 _
  let D : Matrix I I A := fun i j=>n.repr (lift (b j)) i
  let j := algebraMap A K
  have expand (i : I) : (∑ l,j (D l i) • nk l)=bk i := by
    calc
      _ = (↑(∑ l,D l i • n l : N):V) := by
        rw [show ((∑ l,D l i • n l : N):V)=∑ l,((D l i • n l : N):V) from map_sum N.val _ _]
        apply Finset.sum_congr rfl
        intro l _
        rw [hn,Subalgebra.coe_smul,IsScalarTower.algebraMap_smul]
      _ = (lift (b i):V) := congrArg Subtype.val (n.sum_repr (lift (b i)))
      _ = _ := (induced i).symm
  have ae : D.map j=nk.toMatrix bk := by
    apply Matrix.ext
    intro i l
    change j (D i l)=nk.repr (bk l) i
    rw [←expand l,nk.repr_sum_self]
  have an : (D.map j).det≠0 := by
    have h : (bk.toMatrix nk)*(D.map j)=1 := by rw [ae,Basis.toMatrix_mul_toMatrix_flip]
    exact Matrix.det_ne_zero_of_left_inverse h
  have dn : D.det≠0 := fun zero=>an (((RingHom.map_det j D).symm).trans (zero ▸ map_zero j))
  have map_b : (traceMatrix A b).map j=traceMatrix K bk :=
    trace_matrix_map_of_basis j b bk φ.toRingHom (fun a=>(φ.commutes a).trans (IsScalarTower.algebraMap_apply A K V a))
      (fun i=>(induced i).symm)
  have map_n : (traceMatrix A n).map j=traceMatrix K nk :=
    trace_matrix_map_of_basis j n nk N.val.toRingHom (fun a=>IsScalarTower.algebraMap_apply A K V a)
      (fun i=>(hn i).symm)
  have identity : traceMatrix A b=D.transpose*traceMatrix A n*D := by
    apply Matrix.map_injective (f:=j) (IsFractionRing.injective A K)
    have joined : (D.transpose*traceMatrix A n*D).map j =
        D.transpose.map j * (traceMatrix A n).map j * D.map j := by
      change j.mapMatrix (D.transpose*traceMatrix A n*D)=
        j.mapMatrix D.transpose * j.mapMatrix (traceMatrix A n) * j.mapMatrix D
      rw [map_mul,map_mul]
    change (traceMatrix A b).map j=(D.transpose*traceMatrix A n*D).map j
    rw [map_b,joined]
    have trans : D.transpose.map j=(D.map j).transpose := rfl
    change tupleGram (traceForm K V) bk=D.transpose.map j * (traceMatrix A n).map j * D.map j
    rw [trans,map_n]
    change tupleGram (traceForm K V) bk=(D.map j).transpose*tupleGram (traceForm K V) nk*(D.map j)
    rw [←tupleGram_change]
    exact congrArg (tupleGram (traceForm K V)) (funext fun i=>(expand i).symm)
  have nn : (traceMatrix A n).det≠0 := by
    have nd : (traceForm K V).Nondegenerate := by
      apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
      apply bot_unique
      intro x hx
      change x=0
      exact IsReduced.eq_zero x ((Lower6960.TraceSpecialization.trace_radical p small x).mp hx)
    have mat : traceMatrix K nk=(traceForm K V).toMatrix nk := by
      apply Matrix.ext
      intro i l
      rw [traceMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
    intro zero
    apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero nk).mp nd
    rw [←mat,←map_n]
    change (j.mapMatrix (traceMatrix A n)).det = 0
    rw [←RingHom.map_det]
    exact zero ▸ map_zero j
  refine ⟨n,D,dn,nn,⟨lift,fun _=>rfl,rfl⟩,identity,?_⟩
  intro v hv
  let x : N := ⟨v,hv⟩
  let c := D.adjugate *ᵥ n.equivFun x
  let u := b.equivFun.symm c
  have ueq : u=∑ i,c i • b i := b.equivFun_symm_apply c
  have mapped : n.equivFun (lift u)=D*ᵥc := by
    rw [ueq,map_sum,map_sum]
    funext i
    simp only [Finset.sum_apply,Basis.equivFun_apply,Matrix.mulVec,dotProduct,D]
    apply Finset.sum_congr rfl
    intro l _
    have csmul : lift (c l • b l) = c l • lift (b l) := lift.toLinearMap.map_smul _ _
    rw [csmul,n.repr.map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  have by_det : D*ᵥc=D.det • n.equivFun x := by
    change D*ᵥ(D.adjugate*ᵥn.equivFun x)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  have lift_eq : lift u=D.det • x := by
    apply n.equivFun.injective
    rw [mapped,by_det,n.equivFun.map_smul]
  refine ⟨u,?_⟩
  have h := congrArg Subtype.val lift_eq
  rw [Subalgebra.coe_smul] at h
  change φ u = (D.det:A) • v at h
  simpa only [Algebra.smul_def] using h
omit [IsPrincipalIdealRing A] [IsReduced V] in
theorem idempotent_integral (v : V) (idem : v^2=v) : IsIntegral A v := by
  refine ⟨Polynomial.X^2-Polynomial.X,monic_X_pow_sub (by rw [degree_X]; norm_num),?_⟩
  simp [idem]
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedFibreIndex
section Merged_R6960CollisionMarkedIndexSpecialization
section Merged_R6960BranchIndex
noncomputable section
namespace Lower6960.BranchIndex
open Finset Polynomial Matrix
open scoped BigOperators Polynomial Matrix
open BranchCollisions
variable {K : Type} [Field K] [DecidableEq K]
private theorem mult_pow (p : (Polynomial K)) (a : K) (n : ℕ) :
    (p^n).rootMultiplicity a=n*p.rootMultiplicity a := by
  simp only [←Polynomial.count_roots,roots_pow,Multiset.count_nsmul]
theorem mult_product {ι : Type*} (F : ι→(Polynomial K)) (w : ι→ℕ) (S : Finset ι)
    (nz : ∀ i∈S,F i≠0) (x : K) :
    (∏ i∈S,(F i)^w i).rootMultiplicity x=∑ i∈S,w i*(F i).rootMultiplicity x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S ni ih =>
    have rest (j) (hj : j∈S) := nz j (mem_insert_of_mem hj)
    rw [prod_insert ni,sum_insert ni,rootMultiplicity_mul (mul_ne_zero
      (pow_ne_zero _ (nz i (mem_insert_self ..))) (prod_ne_zero_iff.mpr (fun j hj=>pow_ne_zero _ (rest j hj)))),
      mult_pow,ih rest]
theorem index_degree [IsAlgClosed K] {ι : Type*} [Fintype ι]
    (F : ι→Polynomial (Polynomial K)) (w : ι→ℕ) (positive : ∀ i,0<w i)
    (B : Polynomial (Polynomial K)) (prod : B=∏i,F i)
    (sep : (B.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable)
    (T : Finset K) (good : ∀ z∈T,B.map (evalRingHom z)≠0)
    (idx : K→(Polynomial K)) (supported : ∀ z∈T, ∀ x∈(idx z).roots,2≤(B.map (evalRingHom z)).rootMultiplicity x)
    (disc : ∀ z∈T, idx z^2 ∣ ∏i, ((F i).map (evalRingHom z))^(w i))
    {s t : ℕ} (xcap : (∑ i,w i*(F i).natDegree)≤2*s)
    (zcap : (∑ i,w i*CurvatureSquares.height (F i))≤2*t) :
    (∑ z∈T,(idx z).natDegree)≤8*s*t := by
  classical
  let f (z) (i) := (F i).map (evalRingHom z)
  let xs (z : K) := (idx z).roots.toFinset
  have point (z : K) (hz : z∈T) :
      2*(idx z).natDegree≤∑ i,w i*collisionMass (f z i) (B.map (evalRingHom z)) (xs z) := by
    have nonzero : (∏i,f z i)≠0 := by
      simpa only [prod,Polynomial.map_prod,f] using good z hz
    have nz (i : ι) := prod_ne_zero_iff.mp nonzero i (mem_univ i)
    have big : (∏i,(f z i)^w i)≠0 := prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (nz i))
    have each (x : K) (hx : x∈xs z) : 2*(idx z).rootMultiplicity x≤
        ∑i,w i*(if 2≤(B.map (evalRingHom z)).rootMultiplicity x then (f z i).rootMultiplicity x else 0) := by
      have h := (le_rootMultiplicity_iff big).mpr
        ((((idx z)^2).pow_rootMultiplicity_dvd x).trans (disc z hz))
      rw [mult_pow,mult_product _ _ _ (fun i _=>nz i)] at h
      simpa only [ite_eq_left (supported z hz x (Multiset.mem_toFinset.mp hx))] using h
    have deg : (∑ x∈xs z,(idx z).rootMultiplicity x)=(idx z).natDegree := by
      simp only [xs,←Polynomial.count_roots,Multiset.toFinset_sum_count_eq]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    calc 2*(idx z).natDegree = ∑ x∈xs z,2*(idx z).rootMultiplicity x := by rw [←deg,mul_sum]
         _ ≤ _ := sum_le_sum each
         _ = _ := by rw [sum_comm]; simp only [collisionMass,mul_sum]
  have upper := weighted F w positive B prod sep T xs good xcap zcap
  have total := sum_le_sum point
  rw [←mul_sum] at total
  have swap : (∑ z∈T,∑ i,w i*collisionMass (f z i) (B.map (evalRingHom z)) (xs z)) =
      ∑ i,w i*∑ z∈T,collisionMass (f z i) (B.map (evalRingHom z)) (xs z) := by
    rw [sum_comm]; simp only [mul_sum]
  rw [swap] at total
  have paid := total.trans upper
  calc (∑ z∈T,(idx z).natDegree) ≤ (16*s*t)/2 := (Nat.le_div_iff_mul_le (by decide)).mpr
         (by simpa only [Nat.mul_comm _ 2] using paid)
       _ = 8*s*t := by rw [show 16*s*t=8*s*t*2 by ring,Nat.mul_div_cancel _ (by decide)]
omit [DecidableEq K] in
theorem index_square {ι : Type*} [DecidableEq ι] [Fintype ι] (A D : Matrix ι ι (Polynomial K)) :
    D.det^2 ∣ (D.transpose*A*D).det := by
  refine ⟨A.det,?_⟩
  rw [det_mul,det_mul,det_transpose]; ring
end Lower6960.BranchIndex
end
end Merged_R6960BranchIndex
section Merged_R6960TraceIndex
noncomputable section
namespace Lower6960.TraceIndex
open Polynomial Matrix Module
open scoped Polynomial Matrix
variable {K : Type} [Field K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq K] in
private theorem corank_of_basis {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] (a : Basis ι K M) (b : Basis ι K N) (f : M→ₗ[K]N) :
    Fintype.card ι-(LinearMap.toMatrix a b f).rank=Module.finrank K (LinearMap.ker f) := by
  have : FiniteDimensional K M := Module.Finite.of_basis a
  have : FiniteDimensional K N := Module.Finite.of_basis b
  rw [Matrix.rank_eq_finrank_range_toLin _ b a,Matrix.toLin_toMatrix,←Module.finrank_eq_card_basis a]
  have h:=f.finrank_range_add_finrank_ker
  omega
omit [DecidableEq K] in
private theorem trace_corank {A : Type*} [CommRing A] [Algebra K A] (a : Basis ι K A) :
    Fintype.card ι-(Algebra.traceMatrix K a).rank=Module.finrank K (LinearMap.ker (Algebra.traceForm K A)) := by
  have eq : Algebra.traceMatrix K a=LinearMap.toMatrix a a.dualBasis (Algebra.traceForm K A) := by
    ext i j
    simp only [Algebra.traceMatrix_apply,LinearMap.toMatrix_apply,Basis.dualBasis_repr,
      Algebra.traceForm_apply,mul_comm (a i)]
  rw [eq]; exact corank_of_basis _ _ _
theorem index_le_discriminant_excess {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (a : Basis ι K A) (b : Basis ι K B)
    (p : ℕ) [CharP K p] (small : Fintype.card ι<p) (φ : A→ₐ[K]B) (x : K)
    (D N : Matrix ι ι (Polynomial K)) (dn : D.det≠0) (nn : N.det≠0)
    (mapD : (evalRingHom x).mapMatrix D=LinearMap.toMatrix a b φ.toLinearMap)
    (mapN : (evalRingHom x).mapMatrix N=Algebra.traceMatrix K b)
    (raw : (evalRingHom x).mapMatrix (D.transpose*N*D)=Algebra.traceMatrix K a) :
    D.det.rootMultiplicity x≤(D.transpose*N*D).det.rootMultiplicity x-
      (Fintype.card ι-((evalRingHom x).mapMatrix (D.transpose*N*D)).rank) := by
  have : FiniteDimensional K A := Module.Finite.of_basis a
  have : FiniteDimensional K B := Module.Finite.of_basis b
  have rank := TraceSpecialization.radical_specialization p
    ((Module.finrank_eq_card_basis a).trans_lt small) ((Module.finrank_eq_card_basis b).trans_lt small) φ
  have d := ProximityPrize.SubmissionLower.MatrixRootMultiplicity.corank_le_rootMultiplicity_det D x dn
  have n := ProximityPrize.SubmissionLower.MatrixRootMultiplicity.corank_le_rootMultiplicity_det N x nn
  rw [mapD,corank_of_basis] at d
  rw [mapN,trace_corank] at n
  have eq : (D.transpose*N*D).det=D.det^2*N.det := by rw [det_mul,det_mul,det_transpose]; ring
  rw [raw,eq,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ dn) nn),trace_corank]
  have pow : (D.det^2).rootMultiplicity x=2*D.det.rootMultiplicity x := by
    simp only [←count_roots,roots_pow,Multiset.count_nsmul]
  omega
open P1_7_1_1_2 (exists_full_minor)
theorem rank_le_generic {A F L : Type} [CommRing A] [Field F] [Field L]
    {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n A)
    (special : A→+*F) (generic : A→+*L) (inj : Function.Injective generic) :
    (M.map special).rank≤(M.map generic).rank := by
  classical
  let B:=M.map special
  obtain ⟨α,c,hc,sp,li⟩ := exists_linearIndependent' F B.col
  let : Finite α := Finite.of_injective c hc
  let : Fintype α := Fintype.ofFinite α
  have size : Fintype.card α=B.rank := by
    rw [←finrank_span_eq_card li,sp,←Matrix.rank_eq_finrank_span_cols]
  let S:=B.submatrix id c
  have independent : LinearIndependent F S.transpose.row := li
  obtain ⟨r,hr⟩ := exists_full_minor S.transpose independent
  let D := M.submatrix r c
  have nonzero : D.det≠0 := by
    intro hz
    apply hr
    change (D.map special).transpose.det=0
    rw [Matrix.det_transpose]
    change (special.mapMatrix D).det=0
    rw [←RingHom.map_det,hz,map_zero]
  have gd : (D.map generic).det≠0 := by
    change (generic.mapMatrix D).det≠0
    rw [←RingHom.map_det]
    exact (map_ne_zero_iff generic inj).mpr nonzero
  calc (M.map special).rank = (D.map generic).rank := by
         rw [Matrix.rank_of_det_ne_zero gd]; exact size.symm
       _ ≤ _ := Matrix.rank_submatrix_le (M.map generic) r c
theorem transverse_unit {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {j : Type} [Fintype j] [DecidableEq j] (a : Basis j K A) (b : Basis j K B)
    (p : ℕ) [CharP K p] (small : Fintype.card j<p) (φ : A→ₐ[K]B) (x : K)
    (D N : Matrix j j (Polynomial K)) (dn : D.det≠0) (nn : N.det≠0)
    (mapD : (evalRingHom x).mapMatrix D=LinearMap.toMatrix a b φ.toLinearMap)
    (mapN : (evalRingHom x).mapMatrix N=Algebra.traceMatrix K b)
    (raw : (evalRingHom x).mapMatrix (D.transpose*N*D)=Algebra.traceMatrix K a)
    {S L : Type} [CommRing S] [Field L] (along : Matrix j j S) (spec : S→+*K)
    (gen : S→+*L) (inj : Function.Injective gen)
    (point : along.map spec = (evalRingHom x).mapMatrix (D.transpose*N*D))
    (transverse : (D.transpose*N*D).det.rootMultiplicity x≤Fintype.card j-(along.map gen).rank) :
    D.det.eval x≠0 := by
  have rank := rank_le_generic along spec gen inj
  rw [point] at rank
  have index := index_le_discriminant_excess a b p small φ x D N dn nn mapD mapN raw
  intro zero
  have lower : 1≤D.det.rootMultiplicity x := (le_rootMultiplicity_iff dn).mpr
    (by rw [pow_one]; exact dvd_iff_isRoot.mpr zero)
  omega
end Lower6960.TraceIndex
end
end Merged_R6960TraceIndex
section Merged_R6960CollisionMarkedIndexSpecialization
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Algebra TensorProduct Module Matrix Polynomial
open scoped Matrix Polynomial TensorProduct
variable {R B N I : Type*} {k : Type} [CommRing R] [Field k]
  [CommRing B] [CommRing N] [Algebra R B] [Algebra R N]
  [Fintype I] [DecidableEq I]
theorem comparison_tensor_specialization (j:R→+*k)
    (b:Basis I R B) (n:Basis I R N) (φ:B→ₐ[R]N) :
    let : Algebra R k := j.toAlgebra
    let a := b.baseChange k
    let c := n.baseChange k
    let ψ := Algebra.TensorProduct.map (AlgHom.id k k) φ
    (n.toMatrix (fun i=>φ (b i))).map j=LinearMap.toMatrix a c ψ.toLinearMap ∧
    (traceMatrix R n).map j=traceMatrix k c ∧
    (traceMatrix R b).map j=traceMatrix k a := by
  let : Algebra R k := j.toAlgebra
  refine ⟨?_,?_,?_⟩
  · apply Matrix.ext
    intro i l
    rw [Matrix.map_apply,Basis.toMatrix_apply,LinearMap.toMatrix_apply]
    change j (n.repr (φ (b l)) i) = (n.baseChange k).repr
      ((Algebra.TensorProduct.map (AlgHom.id k k) φ) (b.baseChange k l)) i
    rw [b.baseChange_apply k,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,n.baseChange_repr_tmul k,
      Algebra.smul_def,mul_one]
    rfl
  · exact trace_matrix_map_of_basis j n (n.baseChange k)
      (Algebra.TensorProduct.includeRight (R:=R) (A:=k) (B:=N)).toRingHom
      (fun _=>Algebra.TensorProduct.includeRight.commutes _) (fun i=>(n.baseChange_apply k i).symm)
  · exact trace_matrix_map_of_basis j b (b.baseChange k)
      (Algebra.TensorProduct.includeRight (R:=R) (A:=k) (B:=B)).toRingHom
      (fun _=>Algebra.TensorProduct.includeRight.commutes _) (fun i=>(b.baseChange_apply k i).symm)
variable {B0 N0 : Type} [CommRing B0] [CommRing N0] [Algebra (Polynomial k) B0] [Algebra (Polynomial k) N0]
theorem comparison_transverse_unit {J : Type} [Fintype J] [DecidableEq J]
    (b : Basis J (Polynomial k) B0) (n : Basis J (Polynomial k) N0) (φ : B0→ₐ[(Polynomial k)]N0)
    (D : Matrix J J (Polynomial k)) (coords : D=n.toMatrix (fun i=>φ (b i)))
    (dn : D.det≠0) (nn : (traceMatrix (Polynomial k) n).det≠0)
    (trace : traceMatrix (Polynomial k) b=D.transpose*traceMatrix (Polynomial k) n*D)
    (p : ℕ) [CharP k p] (small : Fintype.card J<p)
    (x : k) {A F : Type} [CommRing A] [Field F]
    (along : Matrix J J A) (spec : A→+*k) (gen : A→+*F) (inj : Function.Injective gen)
    (point : along.map spec=(traceMatrix (Polynomial k) b).map (evalRingHom x))
    (transverse : (traceMatrix (Polynomial k) b).det.rootMultiplicity x≤Fintype.card J-(along.map gen).rank) :
    D.det.eval x≠0 := by
  classical
  let j := evalRingHom x
  let : Algebra (Polynomial k) k := j.toAlgebra
  obtain ⟨dc,nc,bc⟩ := comparison_tensor_specialization j b n φ
  rw [←coords] at dc
  have raw : j.mapMatrix (D.transpose*traceMatrix (Polynomial k) n*D)=traceMatrix k (b.baseChange k) :=
    trace ▸ bc
  exact TraceIndex.transverse_unit (b.baseChange k) (n.baseChange k) p small
    (Algebra.TensorProduct.map (AlgHom.id k k) φ) x D (traceMatrix (Polynomial k) n) dn nn dc nc raw
    along spec gen inj (trace ▸ point) (trace ▸ transverse)
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedIndexSpecialization
end Merged_R6960CollisionMarkedIndexSpecialization
end ZMerged_R6960CollisionMarkedIndexSpecialization
section ZMerged_R6960CollisionMarkedAxisField
section Merged_R6960CollisionMarkedCommonAxis
section Merged_R6960CollisionMarkedAxisGeneric
section Merged_R6960CollisionTameWeights
set_option maxRecDepth 17000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators
variable {k : Type} [Field k] [DecidableEq k]
def branchFactors (δ : (Polynomial (Polynomial k))) : Finset ((Polynomial (Polynomial k))) := (normalizedFactors δ).toFinset
def branchWeight (δ : (Polynomial (Polynomial k))) (i : branchFactors δ) : ℕ := (normalizedFactors δ).count (i:(Polynomial (Polynomial k)))
def branchProduct (δ : (Polynomial (Polynomial k))) : (Polynomial (Polynomial k)) := ∏ i : branchFactors δ,(i:(Polynomial (Polynomial k)))
theorem branch_weight_pos (δ : (Polynomial (Polynomial k))) (i : branchFactors δ) : 0<branchWeight δ i :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.property)
theorem branchFactor_prime (δ : (Polynomial (Polynomial k))) (i : branchFactors δ) : Prime (i:(Polynomial (Polynomial k))) :=
  prime_of_normalized_factor _ (Multiset.mem_toFinset.mp i.property)
theorem branch_weighted_product (δ : (Polynomial (Polynomial k))) (nz : δ≠0) :
    Associated (∏ i : branchFactors δ,(i:(Polynomial (Polynomial k)))^branchWeight δ i) δ := by
  unfold branchWeight
  rw [Finset.prod_coe_sort (branchFactors δ) (fun p : (Polynomial (Polynomial k))=>p^(normalizedFactors δ).count p)]
  change Associated (∏ p∈(normalizedFactors δ).toFinset,p^(normalizedFactors δ).count p) δ
  rw [←Finset.prod_multiset_count]
  exact prod_normalizedFactors nz
theorem branch_weighted_degrees (δ : (Polynomial (Polynomial k))) (nz : δ≠0) :
    (∑ i : branchFactors δ,branchWeight δ i*(i:(Polynomial (Polynomial k))).natDegree)=δ.natDegree ∧
    (∑ i : branchFactors δ,branchWeight δ i*CurvatureSquares.height (i:(Polynomial (Polynomial k))))=
      CurvatureSquares.height δ := by
  have factor := branch_weighted_product δ nz
  constructor
  · have eq := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated factor)
    rw [natDegree_prod _ _ (fun i _=>pow_ne_zero _ (branchFactor_prime δ i).ne_zero)] at eq
    simpa only [natDegree_pow] using eq
  · have eq := factor.map Bivariate.swap.toRingHom
    have swap : Bivariate.swap (∏ i : branchFactors δ,(i:(Polynomial (Polynomial k)))^branchWeight δ i)=
        ∏ i : branchFactors δ,(Bivariate.swap (i:(Polynomial (Polynomial k))))^branchWeight δ i := by
      rw [map_prod]
      simp only [map_pow]
    change Associated (Bivariate.swap (∏ i : branchFactors δ,(i:(Polynomial (Polynomial k)))^branchWeight δ i))
      (Bivariate.swap δ) at eq
    rw [swap] at eq
    have deg := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated eq)
    rw [natDegree_prod _ _ (fun i _=>pow_ne_zero _
      ((map_ne_zero_iff _ Bivariate.swap.injective).mpr (branchFactor_prime δ i).ne_zero))] at deg
    simpa only [natDegree_pow,CurvatureSquares.height] using deg
theorem branch_index_of_discriminant [IsAlgClosed k]
    (δ : (Polynomial (Polynomial k))) (nz : δ≠0)
    (sep : ((branchProduct δ).map (algebraMap (Polynomial k) (FractionRing (Polynomial k)))).Separable)
    (T : Finset k) (good : ∀ z∈T,(branchProduct δ).map (evalRingHom z)≠0)
    (idx : k→(Polynomial k)) (supported : ∀ z∈T,∀ x∈(idx z).roots,
      2≤((branchProduct δ).map (evalRingHom z)).rootMultiplicity x)
    (disc : ∀ z∈T,idx z^2∣δ.map (evalRingHom z))
    {s t : ℕ} (xcap : δ.natDegree≤2*s) (zcap : CurvatureSquares.height δ≤2*t) :
    (∑ z∈T,(idx z).natDegree)≤8*s*t := by
  let f : branchFactors δ→(Polynomial (Polynomial k)) := Subtype.val
  have weights := branch_weighted_degrees δ nz
  refine BranchIndex.index_degree f (branchWeight δ) (branch_weight_pos δ) (branchProduct δ) rfl
    sep T good idx supported ?_ (weights.1 ▸ xcap) (weights.2 ▸ zcap)
  intro z hz
  have factor := (branch_weighted_product δ nz).map (Polynomial.mapRingHom (evalRingHom z))
  change Associated ((∏ i : branchFactors δ,f i^branchWeight δ i).map (evalRingHom z))
    (δ.map (evalRingHom z)) at factor
  have dp : idx z^2∣(∏ i : branchFactors δ,f i^branchWeight δ i).map (evalRingHom z) :=
    (disc z hz).trans factor.dvd'
  simpa only [Polynomial.map_prod,Polynomial.map_pow] using dp
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameWeights
section Merged_R6960CollisionTameTransverse
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial UniqueFactorizationMonoid Finset
open scoped Polynomial BigOperators
open Lower6960.BranchIndex (mult_product)
variable {k : Type} [Field k] [DecidableEq k]
private theorem unique_sum_one {I : Type*} [Fintype I] [DecidableEq I]
    (f : I→ℕ) (sum : ∑ i,f i=1) :
    ∃ i, f i=1 ∧ ∀ j≠i,f j=0 := by
  classical
  have pos : ∃ i,0<f i := by
    by_contra! all
    have gone (i : I) : f i=0 := by have q := all i; omega
    simp only [gone,Finset.sum_const_zero,zero_ne_one] at sum
  obtain ⟨i,hi⟩ := pos
  have le : f i≤1 := sum ▸ Finset.single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have eq : f i=1 := by omega
  have rem := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  rw [sum,eq] at rem
  refine ⟨i,eq,fun j ji=>?_⟩
  have mem : j∈(Finset.univ : Finset I).erase i := Finset.mem_erase.mpr ⟨ji,Finset.mem_univ _⟩
  have jel := Finset.single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) mem
  omega
theorem simple_branch_weight (δ : (Polynomial (Polynomial k))) (nz : δ≠0) (z x : k)
    (good : (branchProduct δ).map (evalRingHom z)≠0)
    (simple : ((branchProduct δ).map (evalRingHom z)).rootMultiplicity x=1) :
    ∃ i : branchFactors δ, (((i:(Polynomial (Polynomial k))).map (evalRingHom z)).rootMultiplicity x=1) ∧
      (δ.map (evalRingHom z)).rootMultiplicity x=branchWeight δ i ∧
      emultiplicity (i:(Polynomial (Polynomial k))) δ=(branchWeight δ i:ℕ∞) := by
  classical
  let f (i : branchFactors δ) := (i:(Polynomial (Polynomial k))).map (evalRingHom z)
  let m (i : branchFactors δ) := (f i).rootMultiplicity x
  have gn : (∏ i,f i)≠0 := by
    simpa only [branchProduct,Polynomial.map_prod,f] using good
  have fn (i : branchFactors δ) : f i≠0 := prod_ne_zero_iff.mp gn _ (Finset.mem_univ _)
  have eq : (∑ i,m i)=1 := by
    have h := Lower6960.BranchIndex.mult_product f (fun _=>1) Finset.univ (fun i _=>fn i) x
    simp only [pow_one,one_mul] at h
    exact h.symm.trans (by simpa only [branchProduct,Polynomial.map_prod,f] using simple)
  obtain ⟨i,hi,other⟩ := unique_sum_one m eq
  let W := ∏ j : branchFactors δ,(f j)^branchWeight δ j
  have wn : W≠0 := prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ (fn i)
  have assoc : Associated W (δ.map (evalRingHom z)) := by
    have h := (branch_weighted_product δ nz).map (mapRingHom (evalRingHom z))
    simpa only [coe_mapRingHom,Polynomial.map_prod,Polynomial.map_pow,f,W] using h
  have δn : δ.map (evalRingHom z)≠0 := by
    intro zero
    exact wn (zero_dvd_iff.mp (zero ▸ assoc.dvd'))
  have mult_eq : (δ.map (evalRingHom z)).rootMultiplicity x=W.rootMultiplicity x := by
    apply le_antisymm
    · exact (le_rootMultiplicity_iff wn).mpr (((δ.map (evalRingHom z)).pow_rootMultiplicity_dvd x).trans assoc.dvd')
    · exact (le_rootMultiplicity_iff δn).mpr ((W.pow_rootMultiplicity_dvd x).trans assoc.dvd)
  refine ⟨i,hi,?_,?_⟩
  · rw [mult_eq,show W=∏ j,(f j)^branchWeight δ j from rfl,
      Lower6960.BranchIndex.mult_product _ _ _ (fun j _=>fn j)]
    change (∑ j,branchWeight δ j*m j)=branchWeight δ i
    rw [Finset.sum_eq_single i,hi,mul_one]
    · intro j _ ji
      rw [other j ji,mul_zero]
    · simp
  · have norm : normalize (i:(Polynomial (Polynomial k)))=(i:(Polynomial (Polynomial k))) :=
      normalize_normalized_factor _ (Multiset.mem_toFinset.mp i.property)
    rw [emultiplicity_eq_count_normalizedFactors (branchFactor_prime δ i).irreducible nz,norm]
    rfl
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameTransverse
section Merged_R6960CollisionTameMarkedCorank
set_option maxRecDepth 18000
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial Module Matrix NormalizedFiber
open scoped Polynomial Matrix BigOperators
variable {k E : Type} [Field k] [DecidableEq k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
theorem simple_frame_corank (δ : Plane k) (nz : δ≠0)
    (principal : normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
    (z x : k) (good : (branchProduct (Bivariate.swap δ)).map (evalRingHom z)≠0)
    (simple : ((branchProduct (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x=1)
    (p : ℕ) [CharP k p] (small : finrank (FractionRing (Plane k)) E<p)
    (u : Fin (finrank (FractionRing (Plane k)) E)→Order k E)
    (f : (Fin (finrank (FractionRing (Plane k)) E)→Plane k)→ₗ[Plane k]Order k E)
    (sum : ∀ t,f t=∑ i,t i • u i) (inj : Function.Injective f)
    (g : Plane k) (one : g.eval (C z)=1) (clear : ∀ w : Order k E,∃ t,f t=g • w) :
    let T := tupleGram (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k))) u
    ∃ (q : Plane k) (qp : Prime q), let P := Ideal.span {q};
      letI : P.IsPrime := (Ideal.span_singleton_prime qp.ne_zero).mpr qp;
      (q.eval (C z)).eval x=0 ∧
      ((T.det).eval (C z)).rootMultiplicity x=
        finrank (FractionRing (Plane k)) E-((T.map (Ideal.Quotient.mk P)).map (branchResidue P)).rank := by
  classical
  let A := Plane k
  let F := FractionRing A
  let n := finrank F E
  let tr := integralTraceForm (A:=A) (E:=E) F
  let T := tupleGram tr u
  let evalZ := evalRingHom (C z)
  have swappnz : Bivariate.swap δ≠0 := (map_ne_zero_iff _ Bivariate.swap.injective).mpr nz
  obtain ⟨i,qorder,δorder,exponent⟩ := simple_branch_weight (Bivariate.swap δ) swappnz z x good simple
  let q : A := Bivariate.swap (i:Plane k)
  have qp : Prime q := (MulEquiv.prime_iff Bivariate.swap.toMulEquiv).mpr (branchFactor_prime (Bivariate.swap δ) i)
  let P := Ideal.span {q}
  let : P.IsPrime := (Ideal.span_singleton_prime qp.ne_zero).mpr qp
  have qroot : (q.eval (C z)).eval x=0 := by
    change IsRoot (q.eval (C z)) x
    apply (rootMultiplicity_pos'.mp ?_).2
    rw [show q.eval (C z)=(i:Plane k).map (evalRingHom z) from RetainedCompression.eval_swap _ _,qorder]
    decide
  have qout : g∉P := by
    intro hgp
    have qdvd : q∣g := Ideal.mem_span_singleton.mp hgp
    obtain ⟨a,eq⟩ := map_dvd (evalRingHom x) (map_dvd evalZ qdvd)
    change (g.eval (C z)).eval x=((q.eval (C z)).eval x)*a at eq
    rw [one,eval_one,qroot,zero_mul] at eq
    exact one_ne_zero eq
  have core := branch_frame_trace_order P q qp.irreducible rfl p small u f sum inj g qout clear
  have Dmem : T.det∈normalizationDiscriminant (A:=A) (E:=E) F := gramIdeal_mem tr u
  have δmem : δ∈normalizationDiscriminant (A:=A) (E:=E) F := by
    rw [principal]; exact Ideal.subset_span (Set.mem_singleton δ)
  have trace_divides : T.det∣g^(2*n)*δ := by
    have h := gramIdeal_clear tr u g (fun w=>by
      obtain ⟨v,hv⟩ := clear w
      exact ⟨v,(sum v).symm.trans hv⟩) δ δmem
    simpa only [Fintype.card_fin] using h
  have δ_divides : δ∣T.det := Ideal.mem_span_singleton.mp (principal ▸ Dmem)
  have g0 : emultiplicity q g=0 := emultiplicity_eq_zero.mpr fun hv=>qout (Ideal.mem_span_singleton.mpr hv)
  have order_eq : emultiplicity q T.det=emultiplicity q δ := by
    apply le_antisymm _ (emultiplicity_le_emultiplicity_of_dvd_right δ_divides)
    have h := emultiplicity_le_emultiplicity_of_dvd_right (a:=q) trace_divides
    rw [emultiplicity_mul qp,emultiplicity_pow qp,g0,mul_zero,zero_add] at h
    exact h
  have sameExponent : emultiplicity q δ=(branchWeight (Bivariate.swap δ) i:ℕ∞) := calc
    _ = emultiplicity q (Bivariate.swap (Bivariate.swap δ)) :=
      congrArg (emultiplicity q) (Bivariate.swap_swap_apply δ).symm
    _ = emultiplicity (i:Plane k) (Bivariate.swap δ) := emultiplicity_map_eq Bivariate.swap
    _ = _ := exponent
  have idxEq : ((branchWeight (Bivariate.swap δ) i):ℕ∞)=
      ((n-((T.map (Ideal.Quotient.mk P)).map (branchResidue P)).rank : ℕ):ℕ∞) :=
    sameExponent.symm.trans (order_eq.symm.trans core)
  have δeval : δ.eval (C z)=(Bivariate.swap δ).map (evalRingHom z) := by
    simpa only [Bivariate.swap_swap_apply] using RetainedCompression.eval_swap (Bivariate.swap δ) z
  have δpositive : 0<(δ.eval (C z)).rootMultiplicity x := by
    rw [δeval,δorder]
    exact branch_weight_pos _ _
  have δnonzero := (rootMultiplicity_pos'.mp δpositive).1
  have eval_dvd : evalZ T.det∣evalZ δ := by
    have d := map_dvd evalZ trace_divides
    rw [map_mul,map_pow,show evalZ g=1 from one,one_pow,one_mul] at d
    exact d
  have eval_dvd' : evalZ δ∣evalZ T.det := map_dvd evalZ δ_divides
  have tn : evalZ T.det≠0 := fun zero=>δnonzero (zero_dvd_iff.mp (zero ▸ eval_dvd))
  have eq : (evalZ T.det).rootMultiplicity x=(evalZ δ).rootMultiplicity x :=
    le_antisymm ((le_rootMultiplicity_iff δnonzero).mpr ((evalZ T.det).pow_rootMultiplicity_dvd x |>.trans eval_dvd))
      ((le_rootMultiplicity_iff tn).mpr ((evalZ δ).pow_rootMultiplicity_dvd x |>.trans eval_dvd'))
  refine ⟨q,qp,qroot,?_⟩
  change (evalZ T.det).rootMultiplicity x=n-((T.map (Ideal.Quotient.mk P)).map (branchResidue P)).rank
  rw [eq]
  change (δ.eval (C z)).rootMultiplicity x=_
  rw [δeval,δorder]
  exact ENat.natCast_inj.mp idxEq
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameMarkedCorank
section Merged_R6960CollisionTameMarkedSupport
set_option maxRecDepth 17000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial Module Matrix NormalizedFiber
open scoped Polynomial Matrix BigOperators
variable {k E : Type} [Field k] [DecidableEq k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
theorem transverse_corank_receipt (δ : Plane k) (nz : δ≠0)
    (principal : normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
    (z x : k) (good : (branchProduct (Bivariate.swap δ)).map (evalRingHom z)≠0)
    (simple : ((branchProduct (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x=1)
    (p : ℕ) [CharP k p] (small : finrank (FractionRing (Plane k)) E<p)
    (u : Fin (finrank (FractionRing (Plane k)) E)→Order k E)
    (f : (Fin (finrank (FractionRing (Plane k)) E)→Plane k)→ₗ[Plane k]Order k E)
    (sum : ∀ t,f t=∑ i,t i • u i) (inj : Function.Injective f)
    (g : Plane k) (one : g.eval (C z)=1) (clear : ∀ w : Order k E,∃ t,f t=g • w)
    (T : Matrix (Fin (finrank (FractionRing (Plane k)) E)) (Fin (finrank (FractionRing (Plane k)) E)) (Plane k))
    (coefficients : T=tupleGram (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k))) u) :
    ∃ (q : Plane k) (qp : Prime q), let P := Ideal.span {q};
      letI : P.IsPrime := (Ideal.span_singleton_prime qp.ne_zero).mpr qp;
      ∃ point : Plane k ⧸ P→+*k,
        ((T.map (Ideal.Quotient.mk P)).map point)=(evalRingHom x).mapMatrix (T.map (evalRingHom (C z))) ∧
        ((T.map (evalRingHom (C z))).det).rootMultiplicity x≤
          finrank (FractionRing (Plane k)) E-((T.map (Ideal.Quotient.mk P)).map (branchResidue P)).rank := by
  classical
  let R := Plane k
  let F := FractionRing R
  have source : ∃ (q : R) (qp : Prime q), let P := Ideal.span {q};
      letI : P.IsPrime := (Ideal.span_singleton_prime qp.ne_zero).mpr qp;
      (q.eval (C z)).eval x=0 ∧
      (T.det.eval (C z)).rootMultiplicity x=finrank F E-((T.map (Ideal.Quotient.mk P)).map (branchResidue P)).rank := by
    rw [coefficients]
    exact simple_frame_corank (E:=E) δ nz principal z x good simple p small u f sum inj g one clear
  obtain ⟨q,qp,qroot,order⟩ := source
  let P := Ideal.span {q}
  let : P.IsPrime := (Ideal.span_singleton_prime qp.ne_zero).mpr qp
  let fpoint : R→+*k := (evalRingHom x).comp (evalRingHom (C z))
  let point : R ⧸ P→+*k := Ideal.Quotient.lift P fpoint (fun h hh=>by
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hh
    rw [map_mul,show fpoint q=0 from qroot,zero_mul])
  refine ⟨q,qp,point,?_,?_⟩
  · apply Matrix.ext
    intro i j
    change point (Ideal.Quotient.mk P (T i j))=fpoint (T i j)
    exact Ideal.Quotient.lift_mk _ _ _
  · have detMap : (T.map (evalRingHom (C z))).det=T.det.eval (C z) :=
      ((evalRingHom (C z)).map_det T).symm
    rw [detMap]
    exact le_of_eq order
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameMarkedSupport
section Merged_R6960CollisionMarkedIndexSupport
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Algebra Polynomial Module Matrix NormalizedFiber CollisionTame
open scoped Polynomial Matrix TensorProduct Lower6960.CollisionMarked
variable {k E : Type} [Field k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
local instance supportedFibreRing (z:k) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order k E)) ((Order k E).toCommRing) (sliceIdeal E z)
abbrev FibreGeneric (z:k) := (FractionRing (Polynomial k)) ⊗[(Polynomial k)] Fiber E z
theorem fibre_index_supported (p : ℕ) [CharP k p] [CharP (FractionRing (Polynomial k)) p]
    (small : finrank (FractionRing (Plane k)) E<p)
    (z:k) [IsReduced (FibreGeneric (E:=E) z)]
    (δ:Plane k) (nz:δ≠0)
    (principal : normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
    [DecidableEq k] :
    (branchProduct (Bivariate.swap δ)).map (evalRingHom z)≠0 ∧
    ∃ d:(Polynomial k), d≠0 ∧ d^2∣δ.eval (C z) ∧
      (∀ x∈d.roots, 2≤((branchProduct (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x) ∧
      ∀ v:FibreGeneric (E:=E) z, IsIntegral (Polynomial k) v →
        ∃ u:Fiber E z,(1 ⊗ₜ[(Polynomial k)] u : FibreGeneric (E:=E) z)=algebraMap (Polynomial k) (FibreGeneric (E:=E) z) d*v := by
  classical
  let A := Plane k
  let R := (Polynomial k)
  let K := FractionRing R
  let F := FractionRing A
  let V := FibreGeneric (E:=E) z
  let I := Fin (finrank (FractionRing (Plane k)) E)
  let : CommRing (integralClosure R V) :=
    @Subalgebra.toCommRing R V _ _ (inferInstance : Algebra R V) (integralClosure R V)
  let : Algebra R (integralClosure R V) := (integralClosure R V).algebra'
  let j := evalRingHom (C z)
  obtain ⟨b,bf,u,g,red,gen,one,patch⟩ := scalar_fibre_frames (E:=E) z
  let bk : Basis I K V := b.baseChange K
  let : FiniteDimensional K V := Module.Finite.of_basis bk
  have smallV : finrank K V<p := by
    rw [finrank_eq_card_basis bk,Fintype.card_fin]
    exact small
  let φ : Fiber E z→ₐ[R]V := Algebra.TensorProduct.includeRight
  obtain ⟨n,D,dn,nn,⟨lift,lift_apply,coords⟩,trace,clears⟩ :=
    reduced_fibre_index (A:=R) (K:=K) p smallV φ b bk (b.baseChange_apply K)
  let tr := integralTraceForm (A:=A) (E:=E) F
  let T := tupleGram tr u
  have reduce : T.map j=traceMatrix R b := gram_reduces_on_fibre z b bf u g red gen one patch
  have det_red : j T.det=(traceMatrix R b).det :=
    (RingHom.map_det j T).trans (congrArg Matrix.det reduce)
  have δmem : δ∈normalizationDiscriminant (A:=A) (E:=E) F := by
    rw [principal]
    exact Ideal.subset_span (Set.mem_singleton δ)
  have cleared : T.det∣g^(2*Fintype.card I)*δ := gramIdeal_clear tr u g patch δ δmem
  have trace_div : (traceMatrix R b).det∣j δ := by
    have h := map_dvd j cleared
    rw [map_mul,map_pow,show j g=1 from one,one_pow,one_mul,det_red] at h
    exact h
  have square : D.det^2∣δ.eval (C z) :=
    (trace ▸ BranchIndex.index_square (traceMatrix R n) D).trans trace_div
  let f : (I→A)→ₗ[A]Order k E := ∑ i, (LinearMap.proj i).smulRight (u i)
  have sum (t:I→A) : f t=∑ i,t i • u i := by
    simp only [f,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    apply Finset.sum_congr (by ext i; simp)
    intro i _
    rfl
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro t ht
    have h : (Order k E).val (f t)=(Order k E).val 0 :=
      congrArg (Order k E).val ht
    rw [sum,map_sum,map_zero] at h
    have hh : (∑ i,algebraMap A F (t i) • bf i)=0 := by
      have cols : (∑ i,algebraMap A F (t i) • bf i)=∑ i,((t i • u i:Order k E):E) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [gen,Subalgebra.coe_smul,IsScalarTower.algebraMap_smul]
      rw [cols]
      exact h
    funext i
    apply IsFractionRing.injective A F
    have ki := congrArg (fun a:E=>bf.repr a i) hh
    rw [bf.repr_sum_self,map_zero,Finsupp.zero_apply] at ki
    exact ki.trans (map_zero _).symm
  have clear (x:Order k E) : ∃ t,f t=g • x := by
    obtain ⟨t,ht⟩ := patch x
    exact ⟨t,(sum t).trans ht⟩
  have actual_trace_nonzero : (traceMatrix R b).det≠0 := by
    rw [trace,det_mul,det_mul,det_transpose]
    exact mul_ne_zero (mul_ne_zero dn nn) dn
  have δ_div_T : δ∣T.det := Ideal.mem_span_singleton.mp
    (principal ▸ gramIdeal_mem tr u)
  have δ_div_trace : j δ∣(traceMatrix R b).det := det_red ▸ map_dvd j δ_div_T
  have nzδz : j δ≠0 := fun h=>actual_trace_nonzero (zero_dvd_iff.mp (h ▸ δ_div_trace))
  have good : (branchProduct (Bivariate.swap δ)).map (evalRingHom z)≠0 := by
    let δs := Bivariate.swap δ
    let jz : Plane k→+*(Polynomial k) := Polynomial.mapRingHom (evalRingHom z)
    have nzs : δs≠0 := (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
    have compare := (branch_weighted_product δs nzs).map jz
    intro zero
    change jz (∏ i : branchFactors δs,(i:Plane k))=0 at zero
    rw [map_prod,Finset.prod_eq_zero_iff] at zero
    obtain ⟨i,hi,iz⟩ := zero
    have wzero : jz (∏ l : branchFactors δs,(l:Plane k)^branchWeight δs l)=0 := by
      rw [map_prod]
      apply Finset.prod_eq_zero hi
      rw [map_pow,iz,zero_pow (branch_weight_pos δs i).ne']
    have bad : jz δs=0 := zero_dvd_iff.mp (wzero ▸ compare.dvd)
    apply nzδz
    change δ.eval (C z)=0
    change δs.map (evalRingHom z)=0 at bad
    rw [←RetainedCompression.eval_swap,Bivariate.swap_swap_apply] at bad
    exact bad
  have not_simple (x:k)
      (simple : ((branchProduct (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x=1) :
      D.det.eval x≠0 := by
    obtain ⟨q,qp,v,agree,bound⟩ := transverse_corank_receipt δ nz principal z x good simple
      p small u f sum inj g one clear T rfl
    let P := Ideal.span {q}
    let : P.IsPrime := (Ideal.span_singleton_prime qp.ne_zero).mpr qp
    rw [reduce] at agree bound
    have card : Fintype.card I=finrank F E := Fintype.card_fin _
    have little : Fintype.card I<p := card.symm ▸ small
    let along : Matrix I I (A ⧸ P) := T.map (Ideal.Quotient.mk P)
    have hb : (traceMatrix R b).det.rootMultiplicity x≤Fintype.card I-(along.map (branchResidue P)).rank := by
      rw [card]
      exact bound
    let residual : A ⧸ P→+*IsLocalRing.ResidueField (Localization.AtPrime P) := branchResidue P
    have rg : Function.Injective residual := branchResidue_injective P
    have pt : along.map v=(traceMatrix R b).map (evalRingHom x) := agree
    refine comparison_transverse_unit (k:=k) (B0:=Fiber E z) (N0:=integralClosure R V)
      (J:=I) (A:=A ⧸ P) (F:=IsLocalRing.ResidueField (Localization.AtPrime P))
      b n lift D coords dn nn trace p little x along v residual rg ?_ ?_
    · exact pt
    · exact hb
  refine ⟨good,D.det,dn,square,?_,clears⟩
  intro x hx
  have droot : D.det.eval x=0 := (mem_roots dn).mp hx
  have δroot : (j δ).eval x=0 := by
    obtain ⟨a,ha⟩ := square
    change j δ=D.det^2*a at ha
    rw [ha,eval_mul,eval_pow,droot,zero_pow (by decide),zero_mul]
  let δs := Bivariate.swap δ
  have nzs : δs≠0 := (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
  let e : Plane k→+*k := (evalRingHom x).comp (evalRingHom (C z))
  have wt := (branch_weighted_product δs nzs).map (e.comp Bivariate.swap.toRingHom)
  have zprod : (e.comp Bivariate.swap.toRingHom) (∏ i : branchFactors δs, (i:Plane k)^branchWeight δs i)=0 := by
    apply zero_dvd_iff.mp
    rw [show (e.comp Bivariate.swap.toRingHom) δs=0 by
      change e (Bivariate.swap (Bivariate.swap δ))=0
      rw [Bivariate.swap_swap_apply]
      exact δroot] at wt
    exact wt.dvd'
  rw [map_prod,Finset.prod_eq_zero_iff] at zprod
  obtain ⟨i,_,iz⟩ := zprod
  have factor_zero : (e.comp Bivariate.swap.toRingHom) (i:Plane k)=0 := by
    by_contra nonzero
    exact pow_ne_zero _ nonzero ((map_pow _ _ _).symm.trans iz)
  have br : ((branchProduct δs).map (evalRingHom z)).eval x=0 := by
    rw [branchProduct,Polynomial.map_prod,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change (((i:Plane k).map (evalRingHom z)).eval x)=0
    rw [←RetainedCompression.eval_swap]
    exact factor_zero
  have pos := (rootMultiplicity_pos'.mpr ⟨good,br⟩ :
    0<((branchProduct δs).map (evalRingHom z)).rootMultiplicity x)
  have ne : ((branchProduct δs).map (evalRingHom z)).rootMultiplicity x≠1 :=
    fun h=>not_simple x h droot
  change 2≤((branchProduct δs).map (evalRingHom z)).rootMultiplicity x
  omega
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedIndexSupport
section Merged_R6960CollisionMarkedAxisGeneric
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
open Lower6960.LineEuler (chartLocalization)
private theorem lineCoordinateUnit
    (t : Submonoid.powers (Polynomial.X:(Polynomial L))) :
    IsUnit (algebraMap (Polynomial L) (FractionRing (Polynomial L)) (t:(Polynomial L))) := by
  obtain ⟨n,nt⟩ := t.property
  apply IsUnit.mk0
  apply (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (FractionRing (Polynomial L)))).mpr
  rw [←nt]
  exact pow_ne_zero _ Polynomial.X_ne_zero
@[instance_reducible] def laurentOnFraction (b:Bool) : Algebra (Laurent L) (FractionRing (Polynomial L)) :=
  let : Algebra (Polynomial L) (Laurent L) := (chartEmbedding b).toRingHom.toAlgebra
  let : IsLocalization.Away (Polynomial.X:(Polynomial L)) (Laurent L) := Lower6960.LineEuler.chartLocalization b
  (IsLocalization.lift (M:=Submonoid.powers (Polynomial.X:(Polynomial L)))
    (g:=algebraMap (Polynomial L) (FractionRing (Polynomial L))) lineCoordinateUnit).toAlgebra
theorem laurentOnFraction_scalar (b:Bool) (a:(Polynomial L)) :
    let : Algebra (Laurent L) (FractionRing (Polynomial L)) := laurentOnFraction b
    algebraMap (Laurent L) (FractionRing (Polynomial L)) (chartEmbedding b a)=
      algebraMap (Polynomial L) (FractionRing (Polynomial L)) a := by
  let : Algebra (Polynomial L) (Laurent L) := (chartEmbedding b).toRingHom.toAlgebra
  let : IsLocalization.Away (Polynomial.X:(Polynomial L)) (Laurent L) := Lower6960.LineEuler.chartLocalization b
  change IsLocalization.lift (M:=Submonoid.powers (Polynomial.X:(Polynomial L))) lineCoordinateUnit
    (algebraMap (Polynomial L) (Laurent L) a)=_
  exact IsLocalization.lift_eq _ _
@[instance_reducible] def lineOnLaurentFraction (b:Bool) : Algebra (Polynomial L) (FractionRing (Laurent L)) :=
  ((algebraMap (Laurent L) (FractionRing (Laurent L))).comp (chartEmbedding b).toRingHom).toAlgebra
def chartFractionToLaurent (b:Bool) :
    let : Algebra (Polynomial L) (FractionRing (Laurent L)) := lineOnLaurentFraction b
    FractionRing (Polynomial L) ≃ₐ[(Polynomial L)] FractionRing (Laurent L) := by
  let R := (Polynomial L)
  let Λ := Laurent L
  let K := FractionRing R
  let F := FractionRing Λ
  let : Algebra R F := lineOnLaurentFraction b
  let : Algebra R Λ := (chartEmbedding b).toRingHom.toAlgebra
  let : Algebra Λ K := laurentOnFraction b
  let : SMul R K := (inferInstance : Algebra R K).toSMul
  let : IsScalarTower R Λ K := IsScalarTower.of_algebraMap_eq fun r=>(laurentOnFraction_scalar b r).symm
  let : IsLocalization.Away (Polynomial.X:R) Λ := Lower6960.LineEuler.chartLocalization b
  let : IsFractionRing Λ K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (Polynomial.X:R)) Λ K
  let e := IsLocalization.algEquiv (nonZeroDivisors Λ) K F
  refine { e.toRingEquiv with commutes' := fun r=>?_ }
  change e (algebraMap R K r)=algebraMap R F r
  rw [←laurentOnFraction_scalar b r,e.commutes]
  rfl
variable {E : Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
local instance genericAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
local instance genericAxisFibreRing [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (sliceIdeal E z)
abbrev AxisGeneric (z:L) := (FractionRing (Laurent L))⊗[Laurent L] Axis E true z
def axisGenericData (b:Bool) (z:L) (nz:z≠0) :
    let : Algebra (Plane L) E := axisPlaneAlgebra b
    let φ : Fiber E z→+*Axis E true z := (axisFibreData (E:=E) b z nz).val
    { e : FibreGeneric (E:=E) z ≃+* AxisGeneric (E:=E) z //
      (∀ v:Fiber E z,e (1 ⊗ₜ[(Polynomial L)] v)=1 ⊗ₜ[Laurent L] φ v) ∧
      ∀ r:FractionRing (Polynomial L),e (r ⊗ₜ[(Polynomial L)] 1)=chartFractionToLaurent b r ⊗ₜ[Laurent L] 1 } := by
  let : Algebra (Plane L) E := axisPlaneAlgebra b
  let R := (Polynomial L)
  let Λ := Laurent L
  let K := FractionRing R
  let F := FractionRing Λ
  let B := Fiber E z
  let U := Axis E true z
  let : Algebra R Λ := (chartEmbedding b).toRingHom.toAlgebra
  let : Algebra R B := CollisionMarked.fibreAlgebra z
  let : Algebra R F := lineOnLaurentFraction b
  let : Module R Λ := (inferInstance : Algebra R Λ).toModule
  let : Module R B := (inferInstance : Algebra R B).toModule
  let : Module R F := (inferInstance : Algebra R F).toModule
  let : Module Λ F := (inferInstance : Algebra Λ F).toModule
  let : SMul R Λ := (inferInstance : Algebra R Λ).toSMul
  let : SMul Λ F := (inferInstance : Algebra Λ F).toSMul
  let : SMul R F := (inferInstance : Algebra R F).toSMul
  let : IsScalarTower R Λ F := IsScalarTower.of_algebraMap_eq fun _=>rfl
  let : IsScalarTower R R F := IsScalarTower.of_algebraMap_eq (R:=R) (S:=R) (A:=F) fun _=>by
    rw [Algebra.algebraMap_self,RingHom.id_apply]
  let φ := (axisFibreData (E:=E) b z nz).val
  let first : (K⊗[R] B) ≃ₐ[R] (F⊗[R] B) :=
    Algebra.TensorProduct.congr (chartFractionToLaurent b) (AlgEquiv.refl (R:=R) (A₁:=B))
  let : CommRing (Λ⊗[R] B) := Algebra.TensorProduct.instCommRing (R:=R) (A:=Λ) (B:=B)
  let : Algebra Λ (Λ⊗[R] B) :=
    Algebra.TensorProduct.leftAlgebra (R:=R) (S:=Λ) (A:=Λ) (B:=B)
  let : Module Λ (Λ⊗[R] B) := (inferInstance : Algebra Λ (Λ⊗[R] B)).toModule
  let middle := (Algebra.TensorProduct.cancelBaseChange R Λ F F B).symm
  let torus := axisLaurentData (E:=E) b z nz
  let last : (F⊗[Λ] (Λ⊗[R] B))≃ₐ[F](F⊗[Λ] U) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl (R:=F) (A₁:=F)) torus.val
  have first_tmul (r:K) (v:B) : first (r ⊗ₜ[R] v)=chartFractionToLaurent b r ⊗ₜ[R] v := by
    dsimp only [first]
    rw [Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul]
    rfl
  refine ⟨first.toRingEquiv.trans (middle.toRingEquiv.trans last.toRingEquiv),?_,?_⟩
  · intro v
    change last (middle (first (1 ⊗ₜ[R] v)))=_
    rw [first_tmul,map_one,Algebra.TensorProduct.cancelBaseChange_symm_tmul]
    change (1:F) ⊗ₜ[Λ] torus.val (1 ⊗ₜ[R] v)=_
    rw [torus.property]
  · intro r
    change last (middle (first (r ⊗ₜ[R] (1:B))))=_
    rw [first_tmul,Algebra.TensorProduct.cancelBaseChange_symm_tmul]
    change (chartFractionToLaurent b r) ⊗ₜ[Λ] torus.val (1 ⊗ₜ[R] (1:B))=_
    rw [torus.property,map_one]
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisGeneric
end Merged_R6960CollisionMarkedAxisGeneric
section Merged_R6960CollisionMarkedCommonAxis
section Merged_R6960CollisionMarkedAxisSection
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open RetainedSurfaceClass RetainedRestrictionTorus ChartSections
open RetainedTwistedRestriction MarkedEvaluation
variable {E : Type} [Field E] [Algebra ChartField E]
local instance sectionAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
def axisX (z:L) : (Axis E true z)ˣ :=
  Units.map (Ideal.Quotient.mk (axisIdeal E true z)).toMonoidHom (varUnit E false)
theorem fibreSection_of_chart_pair (a:ℕ) (z:L) (v:Axis E true z)
    (finite : v∈chartImage E true z false)
    (infinity : ((↑(axisX (E:=E) z)⁻¹:Axis E true z)^a)*v∈chartImage E true z true) :
    FibreSection (E:=E) a z v := by
  intro b
  cases b
  · obtain ⟨u,reg,val⟩ := finite
    refine ⟨u,reg,?_⟩
    have eq : torFrame E (reference true false)=1 := by
      apply Subtype.ext
      change algebraMap ChartField E (localFrame (reference true false) false)=1
      rw [show localFrame (reference true false) false=1 from rfl,map_one]
    rw [eq,one_pow,one_mul]
    exact val
  · obtain ⟨u,reg,val⟩ := infinity
    refine ⟨u,reg,?_⟩
    have eq : torFrame E (reference true true)=(varUnit E false:Tor E) := rfl
    rw [eq]
    change Ideal.Quotient.mk (axisIdeal E true z) (((varUnit E false:Tor E)^a)*u)=v
    rw [map_mul,map_pow]
    have q : Ideal.Quotient.mk (axisIdeal E true z) (varUnit E false:Tor E)=
        (axisX (E:=E) z:Axis E true z) := rfl
    rw [q,show Ideal.Quotient.mk (axisIdeal E true z) u=((↑(axisX (E:=E) z)⁻¹:Axis E true z)^a)*v from val,
      ←mul_assoc,←mul_pow,Units.mul_inv,one_pow,one_mul]
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisSection
section Merged_R6960CollisionMarkedCommonAxis
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra Module
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
variable {E : Type} [Field E] [Algebra ChartField E]
local instance commonAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
local instance commonAxisFibreRing [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (sliceIdeal E z)
def axisToGeneric (z:L) : Axis E true z→+*AxisGeneric (E:=E) z :=
  (Algebra.TensorProduct.includeRight (R:=Laurent L) (A:=FractionRing (Laurent L))
    (B:=Axis E true z)).toRingHom
theorem axisToGeneric_injective [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
    (z:L) (nz:z≠0) : Function.Injective (axisToGeneric (E:=E) z) := by
  let U := Axis E true z
  let B := chartImage E true z false
  let Λ := Laurent L
  let F := FractionRing Λ
  let : Module.Free (Polynomial L) B := chart_free E true z false
  let A := Module.Free.chooseBasis (Polynomial L) B
  let b := localFreeBasis false A (nativeMap E true z false) (native_localization E true z nz false)
  let bk := b.baseChange F
  intro v w eq
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  have h := congrArg (fun a : F⊗[Λ] U=>bk.repr a i) eq
  change (b.baseChange F).repr ((1:F) ⊗ₜ[Λ] v) i=(b.baseChange F).repr ((1:F) ⊗ₜ[Λ] w) i at h
  rw [Basis.baseChange_repr_tmul,Basis.baseChange_repr_tmul,
    Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at h
  exact IsFractionRing.injective Λ F h
theorem axis_polyEval (b:Bool) (z:L) (h:(Polynomial L)) :
    polyMap E true z b h=h.eval₂ (algebraMap L (Axis E true z))
      (if b then ↑(axisX (E:=E) z)⁻¹ else ↑(axisX (E:=E) z)) := by
  let U := Axis E true z
  let π : Tor E→+*U := Ideal.Quotient.mk (axisIdeal E true z)
  let a : U := if b then ↑(axisX (E:=E) z)⁻¹ else ↑(axisX (E:=E) z)
  let ev := eval₂RingHom (algebraMap L U) a
  have identity : polyMap E true z b=ev := by
    apply Polynomial.ringHom_ext
    · intro c
      change π (along E true b (C c))=ev (C c)
      rw [show along E true b (C c)=algebraMap L (Tor E) c from eval₂_C _ _,show ev (C c)=algebraMap L U c from eval₂_C _ _]
      rfl
    · rw [show ev Polynomial.X=a from eval₂_X _ _]
      change π (along E true b Polynomial.X)=a
      rw [show along E true b Polynomial.X=torVar E false b from eval₂_X _ _]
      cases b <;> rfl
  exact DFunLike.congr_fun identity h
theorem axisGenericData_scalar [FiniteDimensional ChartField E]
    (b:Bool) (z:L) (nz:z≠0) (h:(Polynomial L)) :
    let : Algebra (Plane L) E := axisPlaneAlgebra b
    let V := FibreGeneric (E:=E) z
    let g : V≃+*AxisGeneric (E:=E) z := (axisGenericData (E:=E) b z nz).val
    g (algebraMap (Polynomial L) V h)=axisToGeneric (E:=E) z (polyMap E true z b h) := by
  let : Algebra (Plane L) E := axisPlaneAlgebra b
  let B := Fiber E z
  let V := FibreGeneric (E:=E) z
  let g := axisGenericData (E:=E) b z nz
  let f := axisFibreData (E:=E) b z nz
  have j : algebraMap (Polynomial L) V h=(1 ⊗ₜ[(Polynomial L)] (algebraMap (Polynomial L) B h):V) :=
    (Algebra.TensorProduct.includeRight (R:=(Polynomial L)) (A:=FractionRing (Polynomial L)) (B:=B)).commutes h |>.symm
  change g.val (algebraMap (Polynomial L) V h)=axisToGeneric (E:=E) z (polyMap E true z b h)
  rw [j,g.property.1]
  change axisToGeneric (E:=E) z (f.val (baseMap E z h))=_
  rw [axisFibreData_scalar]
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedCommonAxis
end Merged_R6960CollisionMarkedCommonAxis
end Merged_R6960CollisionMarkedCommonAxis
section Merged_R6960CollisionMarkedAxisField
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber MonicFourChartDescent RetainedSurfaceClass Module
open scoped Lower6960.MonicChartProbes
def linePlaneFractionEquiv (j b : Bool) : FractionRing (Plane L) ≃+* ChartField :=
  IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (Plane L)) (L:=ChartField) (oriented j b)
theorem linePlaneFractionEquiv_apply (j b : Bool) (x : Plane L) :
    linePlaneFractionEquiv j b (algebraMap (Plane L) (FractionRing (Plane L)) x)=
      ((oriented j b x):ChartField) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
variable {E : Type} [Field E] [Algebra ChartField E]
@[instance_reducible] def lineFractionAlgebra (j b:Bool) : Algebra (FractionRing (Plane L)) E :=
  ((algebraMap ChartField E).comp (linePlaneFractionEquiv j b).toRingHom).toAlgebra
theorem linePlaneTower (j b : Bool) :
    let : Algebra (Plane L) E := linePlaneAlgebra j b
    let : Algebra (FractionRing (Plane L)) E := lineFractionAlgebra j b
    let : SMul (Plane L) (FractionRing (Plane L)) :=
      (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
    IsScalarTower (Plane L) (FractionRing (Plane L)) E := by
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  let : Algebra (FractionRing (Plane L)) E := lineFractionAlgebra j b
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  dsimp only
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap ChartField E ((oriented j b x):ChartField)=
    algebraMap ChartField E (linePlaneFractionEquiv j b (algebraMap (Plane L) (FractionRing (Plane L)) x))
  rw [linePlaneFractionEquiv_apply]
def lineFractionBasis {I : Type*} (j b:Bool) (v:Basis I ChartField E) :
    let : Algebra (FractionRing (Plane L)) E := lineFractionAlgebra j b
    {w : Basis I (FractionRing (Plane L)) E // ∀ i,w i=v i} := by
  let : Algebra (FractionRing (Plane L)) E := lineFractionAlgebra j b
  let e := linePlaneFractionEquiv j b
  have smul (r:ChartField) (x:E) : e.symm r • x=r • x := by
    rw [Algebra.smul_def,Algebra.smul_def]
    change algebraMap ChartField E (e (e.symm r))*x=algebraMap ChartField E r*x
    rw [e.apply_symm_apply]
  exact ⟨v.mapCoeffs e.symm smul,fun i=>v.mapCoeffs_apply e.symm smul i⟩
theorem lineFraction_separable [Algebra.IsSeparable ChartField E] (j b : Bool) :
    let : Algebra (FractionRing (Plane L)) E := lineFractionAlgebra j b
    Algebra.IsSeparable (FractionRing (Plane L)) E := by
  let : Algebra (FractionRing (Plane L)) E := lineFractionAlgebra j b
  let e := linePlaneFractionEquiv j b
  apply Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl E)
  apply RingHom.ext
  intro r
  change algebraMap ChartField E (e (e.symm r))=algebraMap ChartField E r
  rw [e.apply_symm_apply]
@[instance_reducible] def axisFractionAlgebra (b : Bool) : Algebra (FractionRing (Plane L)) E :=
  lineFractionAlgebra true b
theorem axisPlaneTower (b : Bool) :
    let : Algebra (Plane L) E := axisPlaneAlgebra b
    let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra b
    let : SMul (Plane L) (FractionRing (Plane L)) :=
      (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
    IsScalarTower (Plane L) (FractionRing (Plane L)) E :=
  linePlaneTower true b
abbrev axisFractionBasis {I : Type*} (b : Bool) (v : Basis I ChartField E) :=
  lineFractionBasis (E:=E) true b v
theorem axisFraction_separable [Algebra.IsSeparable ChartField E] (b : Bool) :
    let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra b
    Algebra.IsSeparable (FractionRing (Plane L)) E :=
  lineFraction_separable true b
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisField
end ZMerged_R6960CollisionMarkedAxisField
end
end

-- Source module LegacyPart235
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionMarkedInfinitySeeds
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Algebra Polynomial NormalizedFiber Module CollisionTame UniqueFactorizationMonoid
open scoped Polynomial TensorProduct
variable {k : Type} [Field k] [DecidableEq k]
theorem branch_squarefree (P:(Polynomial (Polynomial k))) : Squarefree (branchProduct P) := by
  let S := branchFactors P
  have eq : branchProduct P=S.val.prod := by
    calc branchProduct P = ∏ i∈S,i := Finset.prod_coe_sort S id
         _ = S.val.prod := by simp only [Finset.prod,Multiset.map_id']
  have nz : branchProduct P≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>(branchFactor_prime P i).ne_zero
  apply (squarefree_iff_nodup_normalizedFactors nz).mpr
  rw [eq,normalizedFactors_prod_eq _ (fun x hx=>irreducible_of_normalized_factor x
    (Multiset.mem_toFinset.mp (show x∈S from hx)))]
  have norm : S.val.map normalize=S.val := by
    calc S.val.map normalize = S.val.map id :=
           Multiset.map_congr rfl fun x hx=>normalize_normalized_factor x
             (Multiset.mem_toFinset.mp (show x∈S from hx))
         _ = S.val := Multiset.map_id' _
  rw [norm]
  exact S.nodup
theorem branch_dvd (P:(Polynomial (Polynomial k))) (nz:P≠0) : branchProduct P∣P := by
  apply Dvd.dvd.trans _ (branch_weighted_product P nz).dvd
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact dvd_pow_self _ (branch_weight_pos P i).ne'
private theorem map_trailing {A B:Type*} [Semiring A] [Semiring B] [Nontrivial B]
    (j:A→+*B) (p:(Polynomial A)) (keep:j p.trailingCoeff≠0) :
    p.map j≠0 ∧ (p.map j).natTrailingDegree=p.natTrailingDegree := by
  have c : (p.map j).coeff p.natTrailingDegree≠0 := by
    rw [coeff_map]
    exact keep
  have n : p.map j≠0 := by intro h; rw [h,coeff_zero] at c; exact c rfl
  refine ⟨n,le_antisymm (natTrailingDegree_le_of_ne_zero c) ?_⟩
  by_contra! lt
  have h : p.coeff (p.map j).natTrailingDegree=0 := coeff_eq_zero_of_lt_natTrailingDegree lt
  exact (coeff_natTrailingDegree_ne_zero.mpr n) (by rw [coeff_map,h,map_zero])
theorem boundary_seed_polynomial (δ : Plane k) (nz : δ≠0) :
    let avoid := (Bivariate.swap δ).trailingCoeff
    avoid≠0 ∧ avoid.natDegree≤δ.natDegree ∧
      ∀ z:k, avoid.eval z≠0 →
        ((branchProduct (Bivariate.swap δ)).map (evalRingHom z))≠0 ∧
        ((branchProduct (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity 0≤1 := by
  let P := Bivariate.swap δ
  have np : P≠0 := (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
  have degree : P.trailingCoeff.natDegree≤δ.natDegree := by
    have h := CurvatureSquares.coeff_height P P.natTrailingDegree
    change P.trailingCoeff.natDegree≤(Bivariate.swap (Bivariate.swap δ)).natDegree at h
    rwa [Bivariate.swap_swap_apply] at h
  refine ⟨coeff_natTrailingDegree_ne_zero.mpr np,degree,?_⟩
  intro z keep
  let B := branchProduct P
  let j := evalRingHom z
  obtain ⟨Q,eq⟩ := branch_dvd P np
  have keepB : j B.trailingCoeff≠0 := by
    intro zero
    change j P.trailingCoeff≠0 at keep
    apply keep
    rw [eq,trailingCoeff_mul,map_mul,zero,zero_mul]
  obtain ⟨good,tr⟩ := map_trailing j B keepB
  refine ⟨good,?_⟩
  rw [rootMultiplicity_eq_natTrailingDegree',tr]
  by_contra! large
  have div : (Polynomial.X:(Polynomial (Polynomial k)))^2∣B :=
    X_pow_dvd_iff.mpr fun i hi=>coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le large)
  exact (irreducible_X.not_isUnit) ((branch_squarefree P) _ (by simpa only [pow_two] using div))
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedInfinitySeeds
section Merged_R6960CollisionMarkedInfinityIndex
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Algebra Polynomial NormalizedFiber Module CollisionTame UniqueFactorizationMonoid
open scoped Polynomial TensorProduct Lower6960.CollisionMarked
variable {k : Type} [Field k] [DecidableEq k]
variable {E : Type} [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
local instance infinityFibreRing (z:k) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order k E)) ((Order k E).toCommRing) (sliceIdeal E z)
theorem boundary_index (p : ℕ) [CharP k p] [CharP (FractionRing (Polynomial k)) p]
    (small : finrank (FractionRing (Plane k)) E<p)
    (δ:Plane k) (nz:δ≠0)
    (principal : normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
    (z:k) [IsReduced (FibreGeneric (E:=E) z)]
    (keep : (Bivariate.swap δ).trailingCoeff.eval z≠0) :
    ∃ d:(Polynomial k), d.eval 0≠0 ∧
      ∀ v:FibreGeneric (E:=E) z, IsIntegral (Polynomial k) v →
        ∃ u:Fiber E z,(1 ⊗ₜ[(Polynomial k)] u : FibreGeneric (E:=E) z)=algebraMap (Polynomial k) (FibreGeneric (E:=E) z) d*v := by
  obtain ⟨_,_,test⟩ := boundary_seed_polynomial δ nz
  obtain ⟨_,small0⟩ := test z keep
  obtain ⟨_,d,dn,_,support,clear⟩ := fibre_index_supported p small z δ nz principal
  refine ⟨d,?_,clear⟩
  intro zero
  have bad := support 0 ((mem_roots dn).mpr zero)
  omega
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedInfinityIndex
section Merged_R6960CollisionMarkedAxisIndex
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra CollisionTame Module
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
variable {E : Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
  [Algebra.IsSeparable ChartField E]
local instance indexedAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
local instance indexedFibreRing [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (sliceIdeal E z)
theorem axisFractionFinite (b:Bool) :
    let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra b
    FiniteDimensional (FractionRing (Plane L)) E := by
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra b
  exact Module.Finite.of_basis (axisFractionBasis (E:=E) b (Module.finBasis ChartField E)).val
theorem axisFractionRank (b:Bool) :
    let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra b
    finrank (FractionRing (Plane L)) E = finrank ChartField E := by
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra b
  exact (finrank_eq_card_basis (axisFractionBasis (E:=E) b (Module.finBasis ChartField E)).val).trans
    (Fintype.card_fin _)
def axisDiscriminant (b:Bool) : Ideal (Plane L) :=
  let : Algebra (Plane L) E := axisPlaneAlgebra b
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra b
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := axisPlaneTower b
  let : FiniteDimensional (FractionRing (Plane L)) E := axisFractionFinite b
  let : Algebra.IsSeparable (FractionRing (Plane L)) E := axisFraction_separable b
  normalizationDiscriminant (A:=Plane L) (E:=E) (FractionRing (Plane L))
omit [Algebra.IsSeparable ChartField E] in
private theorem reducedOnChart (b:Bool) (z:L) (nz:z≠0) [IsReduced (AxisGeneric (E:=E) z)] :
    let : Algebra (Plane L) E := axisPlaneAlgebra b
    IsReduced (FibreGeneric (E:=E) z) := by
  let : Algebra (Plane L) E := axisPlaneAlgebra b
  let g := (axisGenericData (E:=E) b z nz).val
  constructor
  intro x hx
  apply g.injective
  rw [map_zero]
  exact IsReduced.eq_zero _ (hx.map g.toRingHom)
omit [Algebra.IsSeparable ChartField E] in
private theorem chartClear (b:Bool) (z:L) (nz:z≠0)
    (d:(Polynomial L)) (η:AxisGeneric (E:=E) z) (idem:η^2=η)
    (clear : let : Algebra (Plane L) E := axisPlaneAlgebra b
      ∀ x:FibreGeneric (E:=E) z,IsIntegral (Polynomial L) x →
        ∃ u:Fiber E z,(1 ⊗ₜ[(Polynomial L)] u : FibreGeneric (E:=E) z)=
          algebraMap (Polynomial L) (FibreGeneric (E:=E) z) d*x) :
    ∃ v∈chartImage E true z b,
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z b d)*η := by
  let : Algebra (Plane L) E := axisPlaneAlgebra b
  let V := FibreGeneric (E:=E) z
  let G := axisGenericData (E:=E) b z nz
  let g := G.val
  let x : V := g.symm η
  have idemx : x^2=x :=
    (map_pow g.symm η 2).symm.trans (congrArg g.symm idem)
  obtain ⟨u,hu⟩ := clear x (idempotent_integral (A:=(Polynomial L)) x idemx)
  let φ := axisFibreData (E:=E) b z nz
  refine ⟨φ.val u,(φ.property.2.2 _).mp ⟨u,rfl⟩,?_⟩
  have m := congrArg g hu
  rw [G.property.1,map_mul,axisGenericData_scalar] at m
  change axisToGeneric (E:=E) z (φ.val u)=axisToGeneric (E:=E) z (polyMap E true z b d)*g (g.symm η) at m
  rw [RingEquiv.apply_symm_apply] at m
  exact m
theorem actual_axis_finite_index (p:ℕ) [CharP L p] [CharP (FractionRing (Polynomial L)) p]
    (small:finrank ChartField E<p) (z:L) (nz:z≠0) [IsReduced (AxisGeneric (E:=E) z)]
    (δ:Plane L) (nonzero:δ≠0) (principal:axisDiscriminant (E:=E) false=Ideal.span {δ})
    [DecidableEq L] :
    (branchProduct (Bivariate.swap δ)).map (evalRingHom z)≠0 ∧
    ∃ d:(Polynomial L), d≠0 ∧ d^2∣δ.eval (C z) ∧
      (∀ x∈d.roots,2≤((branchProduct (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x) ∧
      ∀ η:AxisGeneric (E:=E) z, η^2=η →
        ∃ v∈chartImage E true z false,
          axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z false d)*η := by
  let : Algebra (Plane L) E := axisPlaneAlgebra false
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := axisPlaneTower false
  let : FiniteDimensional (FractionRing (Plane L)) E := axisFractionFinite false
  let : Algebra.IsSeparable (FractionRing (Plane L)) E := axisFraction_separable false
  let : IsReduced (FibreGeneric (E:=E) z) := reducedOnChart false z nz
  have degree : finrank (FractionRing (Plane L)) E<p :=
    (axisFractionRank (E:=E) false).symm ▸ small
  obtain ⟨good,d,dn,dvd,support,clear⟩ := fibre_index_supported p degree z δ nonzero principal
  exact ⟨good,d,dn,dvd,support,fun η idem=>chartClear false z nz d η idem clear⟩
theorem actual_axis_infinity_index (p:ℕ) [CharP L p] [CharP (FractionRing (Polynomial L)) p]
    (small:finrank ChartField E<p) (z:L) (nz:z≠0) [IsReduced (AxisGeneric (E:=E) z)]
    (δ:Plane L) (nonzero:δ≠0) (principal:axisDiscriminant (E:=E) true=Ideal.span {δ})
    [DecidableEq L] (good:(Bivariate.swap δ).trailingCoeff.eval z≠0) :
    ∃ d:(Polynomial L),d.eval 0≠0 ∧
      ∀ η:AxisGeneric (E:=E) z,η^2=η →
        ∃ v∈chartImage E true z true,
          axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z true d)*η := by
  let : Algebra (Plane L) E := axisPlaneAlgebra true
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra true
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := axisPlaneTower true
  let : FiniteDimensional (FractionRing (Plane L)) E := axisFractionFinite true
  let : Algebra.IsSeparable (FractionRing (Plane L)) E := axisFraction_separable true
  let : IsReduced (FibreGeneric (E:=E) z) := reducedOnChart true z nz
  have degree : finrank (FractionRing (Plane L)) E<p :=
    (axisFractionRank (E:=E) true).symm ▸ small
  obtain ⟨d,d0,clear⟩ := boundary_index p degree δ nonzero principal z good
  exact ⟨d,d0,fun η idem=>chartClear true z nz d η idem clear⟩
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisIndex
end
end

-- Source module LegacyPart236
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionTameOverlapDiscriminant
set_option maxRecDepth 17000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial LaurentPolynomial
open scoped Polynomial
variable (k : Type) [Field k]
abbrev OverlapPlane := (Polynomial (Polynomial k))
abbrev OverlapLaurent := LaurentPolynomial (Polynomial k)
def overlapChart (s : Bool) : OverlapPlane k→+*OverlapLaurent k :=
  if s then invert.toRingEquiv.toRingHom.comp Polynomial.toLaurent else Polynomial.toLaurent
theorem overlapChart_localizes (s : Bool) :
    let : Algebra (OverlapPlane k) (OverlapLaurent k) := (overlapChart k s).toAlgebra
    IsLocalization.Away (Polynomial.X : OverlapPlane k) (OverlapLaurent k) := by
  let A := OverlapPlane k
  let L := OverlapLaurent k
  let : Algebra A L := (overlapChart k s).toAlgebra
  have inj : Function.Injective (overlapChart k s) := by
    cases s
    · exact Polynomial.toLaurent_injective
    · exact invert.injective.comp Polynomial.toLaurent_injective
  apply IsLocalization.Away.mk (Polynomial.X : A)
  · have image : overlapChart k s (Polynomial.X:A)=T (if s then -1 else 1) := by
      cases s <;> simp [overlapChart,Polynomial.toLaurent_X]
    change IsUnit (overlapChart k s (Polynomial.X:A))
    rw [image]
    exact isUnit_T _
  · intro u
    cases s with
    | false =>
      obtain ⟨n,p,eq⟩ := LaurentPolynomial.exists_T_pow u
      refine ⟨n,p,?_⟩
      change u*(overlapChart k false (Polynomial.X:A))^n=overlapChart k false p
      rw [←map_pow]
      change u*(Polynomial.X^n:A).toLaurent=p.toLaurent
      simpa only [Polynomial.toLaurent_X_pow] using eq.symm
    | true =>
      obtain ⟨n,p,eq⟩ := LaurentPolynomial.exists_T_pow (invert u)
      refine ⟨n,p,?_⟩
      change u*(overlapChart k true (Polynomial.X:A))^n=overlapChart k true p
      rw [←map_pow]
      change u*invert (Polynomial.X^n:A).toLaurent=invert p.toLaurent
      have h := congrArg (invert (R:=(Polynomial k))) eq
      rw [map_mul,involutive_invert u,invert_T] at h
      simpa only [Polynomial.toLaurent_X_pow,invert_T] using h.symm
  · intro a b eq
    exact ⟨0,by rw [inj eq]⟩
variable (F E : Type*) [Field F] [Field E]
  [IsDomain (OverlapLaurent k)] [IsIntegrallyClosed (OverlapLaurent k)] [IsNoetherianRing (OverlapLaurent k)]
  [Algebra (OverlapLaurent k) F] [IsFractionRing (OverlapLaurent k) F]
  [Algebra (OverlapLaurent k) E] [Algebra F E] [IsScalarTower (OverlapLaurent k) F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
omit [Field E] [Algebra (OverlapLaurent k) E] [Algebra F E]
  [IsScalarTower (OverlapLaurent k) F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [IsDomain (OverlapLaurent k)] [IsIntegrallyClosed (OverlapLaurent k)] [IsNoetherianRing (OverlapLaurent k)] in
theorem overlapChart_fraction (s : Bool) :
    let : Algebra (OverlapPlane k) F := ((algebraMap (OverlapLaurent k) F).comp (overlapChart k s)).toAlgebra
    IsFractionRing (OverlapPlane k) F := by
  let A := OverlapPlane k
  let R := OverlapLaurent k
  let : Algebra A R := (overlapChart k s).toAlgebra
  let : IsLocalization.Away (Polynomial.X:A) R := overlapChart_localizes k s
  let : Algebra A F := ((algebraMap R F).comp (overlapChart k s)).toAlgebra
  have injR : Function.Injective (overlapChart k s) := by
    cases s
    · exact Polynomial.toLaurent_injective
    · exact invert.injective.comp Polynomial.toLaurent_injective
  have inj : Function.Injective (algebraMap A F) := (IsFractionRing.injective R F).comp injR
  let : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  apply IsFractionRing.of_field
  intro z
  obtain ⟨r,u,_,ratio⟩ := IsFractionRing.div_surjective R z
  obtain ⟨n,a,ra⟩ := IsLocalization.Away.surj (Polynomial.X:A) r
  obtain ⟨m,b,ub⟩ := IsLocalization.Away.surj (Polynomial.X:A) u
  let j := algebraMap A R
  let h := algebraMap R F
  let t := j (Polynomial.X:A)
  have tn : h t≠0 := (map_ne_zero_iff _ inj).mpr X_ne_zero
  change r*t^n=j a at ra
  change u*t^m=j b at ub
  have ra' : algebraMap A F (a*Polynomial.X^m)=h r*(h t)^(n+m) := by
    change h (j (a*Polynomial.X^m))=h r*(h t)^(n+m)
    rw [map_mul j,map_pow j]
    change h (j a*t^m)=_
    rw [←ra,map_mul h,map_mul h,map_pow h,map_pow h,mul_assoc,←pow_add]
  have ub' : algebraMap A F (b*Polynomial.X^n)=h u*(h t)^(n+m) := by
    change h (j (b*Polynomial.X^n))=h u*(h t)^(n+m)
    rw [map_mul j,map_pow j]
    change h (j b*t^n)=_
    rw [←ub,map_mul h,map_mul h,map_pow h,map_pow h,mul_assoc,←pow_add,Nat.add_comm m n]
  refine ⟨a*Polynomial.X^m,b*Polynomial.X^n,?_⟩
  rw [ra',ub',mul_div_mul_right _ _ (pow_ne_zero _ tn)]
  exact ratio.symm
def overlapChartDiscriminant (s : Bool) : Ideal (OverlapPlane k) := by
  let A := OverlapPlane k
  let R := OverlapLaurent k
  let : Algebra A R := (overlapChart k s).toAlgebra
  let : IsLocalization.Away (Polynomial.X:A) R := overlapChart_localizes k s
  let : Algebra A F := ((algebraMap R F).comp (overlapChart k s)).toAlgebra
  let : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq (R:=A) (S:=R) (A:=F) fun _=>rfl
  let : IsFractionRing A F := overlapChart_fraction k F s
  let : Algebra A E := ((algebraMap R E).comp (overlapChart k s)).toAlgebra
  let : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq (R:=A) (S:=F) (A:=E) fun a=>by
    change algebraMap R E (overlapChart k s a)=algebraMap F E (algebraMap R F (overlapChart k s a))
    exact IsScalarTower.algebraMap_apply R F E _
  exact normalizationDiscriminant (A:=A) (E:=E) F
theorem overlapChart_discriminant_map (s : Bool) :
    (overlapChartDiscriminant k F E s).map (overlapChart k s)=
      normalizationDiscriminant (A:=OverlapLaurent k) (E:=E) F := by
  let A := OverlapPlane k
  let R := OverlapLaurent k
  let : Algebra A R := (overlapChart k s).toAlgebra
  let : IsLocalization.Away (Polynomial.X:A) R := overlapChart_localizes k s
  let : Algebra A F := ((algebraMap R F).comp (overlapChart k s)).toAlgebra
  let : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq (R:=A) (S:=R) (A:=F) fun _=>rfl
  let : IsFractionRing A F := overlapChart_fraction k F s
  let : Algebra A E := ((algebraMap R E).comp (overlapChart k s)).toAlgebra
  let : IsScalarTower A R E := IsScalarTower.of_algebraMap_eq (R:=A) (S:=R) (A:=E) fun _=>rfl
  let : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq (R:=A) (S:=F) (A:=E) fun a=>by
    change algebraMap R E (overlapChart k s a)=algebraMap F E (algebraMap R F (overlapChart k s a))
    exact IsScalarTower.algebraMap_apply R F E _
  exact normalizationDiscriminant_map (A:=A) (R:=R) (F:=F) (E:=E) (Submonoid.powers (Polynomial.X:A))
theorem actual_overlap_unit (δfin δinf : OverlapPlane k)
    (f : overlapChartDiscriminant k F E false=Ideal.span {δfin})
    (i : overlapChartDiscriminant k F E true=Ideal.span {δinf}) :
    ∃ (c : k) (m : ℤ),c≠0 ∧
      δfin.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δinf.toLaurent := by
  have a := overlapChart_discriminant_map k F E false
  have b := overlapChart_discriminant_map k F E true
  rw [f,Ideal.map_span,Set.image_singleton] at a
  rw [i,Ideal.map_span,Set.image_singleton] at b
  exact plane_overlap_unit δfin δinf (a.trans b.symm)
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameOverlapDiscriminant
section Merged_R6960CollisionMarkedPlaneOverlap
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass RetainedRestrictionTorus MonicFourChartDescent
open CollisionTame Polynomial LaurentPolynomial Module
open scoped Lower6960.MonicChartProbes Polynomial
open Lower6960.RetainedSurfaceClass (oriented_var oriented_line oriented_const)
open Lower6960.CollisionTame (overlapChart_localizes overlapChart_fraction)
def outerPlane (j b:Bool) : Plane L≃+*baseChart (reference j b) :=
  Bivariate.swap.toRingEquiv.trans (oriented j b)
def outerField (j b:Bool) : Plane L→+*ChartField :=
  (baseChart (reference j b)).subtype.comp (outerPlane j b).toRingHom
private theorem outerField_injective (j b:Bool) : Function.Injective (outerField j b) :=
  Subtype.val_injective.comp (outerPlane j b).injective
theorem outer_X (j b:Bool) :
    outerField j b Polynomial.X=chartCoordinate b (coordinate (!j)) := by
  change ((oriented j b (Bivariate.swap Polynomial.X)):ChartField)=_
  rw [Bivariate.swap_Y]
  exact Lower6960.RetainedSurfaceClass.oriented_line j b
theorem outer_CX (j b:Bool) :
    outerField j b (Polynomial.C Polynomial.X)=coordinate j := by
  change ((oriented j b (Bivariate.swap (Polynomial.C Polynomial.X))):ChartField)=_
  rw [Bivariate.swap_X]
  exact Lower6960.RetainedSurfaceClass.oriented_var j b
theorem outer_CC (j b:Bool) (c:L) :
    outerField j b (Polynomial.C (Polynomial.C c))=constants c := by
  change ((oriented j b (Bivariate.swap (Polynomial.C (Polynomial.C c)))):ChartField)=_
  rw [Bivariate.swap_C_C]
  exact Lower6960.RetainedSurfaceClass.oriented_const j b c
theorem outerField_fraction (j b:Bool) :
    let : Algebra (Plane L) ChartField := (outerField j b).toAlgebra
    IsFractionRing (Plane L) ChartField := by
  let : Algebra (Plane L) ChartField := (outerField j b).toAlgebra
  exact IsFractionRing.of_ringEquiv_left (outerPlane j b) (fun _=>rfl)
private def overlapField (j:Bool) : OverlapLaurent L→+*ChartField := by
  let A := Plane L
  let R := OverlapLaurent L
  let : Algebra A R := (overlapChart L false).toAlgebra
  let : IsLocalization.Away (Polynomial.X:A) R := Lower6960.CollisionTame.overlapChart_localizes L false
  apply IsLocalization.lift (M:=Submonoid.powers (Polynomial.X:A)) (g:=outerField j false)
  intro u
  have une : (u:A)≠0 := by
    obtain ⟨n,hn⟩ := u.property
    rw [←hn]
    exact pow_ne_zero _ Polynomial.X_ne_zero
  exact IsUnit.mk0 _ ((map_ne_zero_iff _ (outerField_injective j false)).mpr une)
private theorem overlap_finite (j:Bool) (a:Plane L) :
    overlapField j a.toLaurent=outerField j false a := by
  let : Algebra (Plane L) (OverlapLaurent L) := (overlapChart L false).toAlgebra
  let : IsLocalization.Away (Polynomial.X:Plane L) (OverlapLaurent L) :=
    Lower6960.CollisionTame.overlapChart_localizes L false
  exact IsLocalization.lift_eq _ _
private theorem overlap_field_chart (j b:Bool) :
    (overlapField j).comp (overlapChart L b)=outerField j b := by
  cases b with
  | false => exact RingHom.ext (overlap_finite j)
  | true =>
    apply Polynomial.ringHom_ext
    · intro r
      change overlapField j (invert ((Polynomial.C r).toLaurent))=outerField j true (Polynomial.C r)
      rw [Polynomial.toLaurent_C,invert_C,←Polynomial.toLaurent_C,overlap_finite]
      have eq : (outerField j false).comp Polynomial.C=(outerField j true).comp Polynomial.C :=
        Polynomial.ringHom_ext (fun c=>(outer_CC j false c).trans (outer_CC j true c).symm)
          ((outer_CX j false).trans (outer_CX j true).symm)
      exact DFunLike.congr_fun eq r
    · change overlapField j (invert ((Polynomial.X:Plane L).toLaurent))=outerField j true Polynomial.X
      rw [Polynomial.toLaurent_X,invert_T,outer_X]
      have finite : overlapField j (T 1)=coordinate (!j) := by
        rw [←Polynomial.toLaurent_X,overlap_finite,outer_X]
        rfl
      change overlapField j (T (-1))=(coordinate (!j))⁻¹
      have rel : overlapField j (T (-1))*coordinate (!j)=1 := by
        rw [←finite,←map_mul,←T_add]
        norm_num
      calc _ = (overlapField j (T (-1))*coordinate (!j))*(coordinate (!j))⁻¹ := by
             rw [mul_assoc,mul_inv_cancel₀ (coord_ne _),mul_one]
           _ = _ := by rw [rel,one_mul]
private theorem overlapField_fraction (j:Bool) :
    let : Algebra (OverlapLaurent L) ChartField := (overlapField j).toAlgebra
    IsFractionRing (OverlapLaurent L) ChartField := by
  let A := Plane L
  let R := OverlapLaurent L
  let : Algebra A R := (overlapChart L false).toAlgebra
  let : Algebra A ChartField := (outerField j false).toAlgebra
  let : IsFractionRing A ChartField := outerField_fraction j false
  let : IsLocalization.Away (Polynomial.X:A) R := Lower6960.CollisionTame.overlapChart_localizes L false
  let : Algebra R ChartField := (overlapField j).toAlgebra
  let : IsScalarTower A R ChartField := IsScalarTower.of_algebraMap_eq
    (R:=A) (S:=R) (A:=ChartField) (fun x=>(overlap_finite j x).symm)
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (Polynomial.X:A)) R ChartField
variable {E:Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
  [Algebra.IsSeparable ChartField E]
def lineDiscriminant (j b:Bool) : Ideal (Plane L) :=
  let : Algebra (Plane L) E := linePlaneAlgebra j b
  let : Algebra (FractionRing (Plane L)) E := lineFractionAlgebra j b
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := linePlaneTower j b
  let : FiniteDimensional (FractionRing (Plane L)) E := Module.Finite.of_basis
    (lineFractionBasis (E:=E) j b (Module.finBasis ChartField E)).val
  let : Algebra.IsSeparable (FractionRing (Plane L)) E := lineFraction_separable j b
  normalizationDiscriminant (A:=Plane L) (E:=E) (FractionRing (Plane L))
theorem line_discriminant_axis (b:Bool) : lineDiscriminant (E:=E) true b=axisDiscriminant (E:=E) b := rfl
theorem line_discriminant_swap :
    (lineDiscriminant (E:=E) true false).map Bivariate.swap.toRingHom =
      lineDiscriminant (E:=E) false false := by
  let A := Plane L
  let F := FractionRing A
  let e := Bivariate.swap (R:=L)
  let T := baseChart (false,false)
  let t : A≃+*T := oriented false false
  let s : A≃+*T := oriented true false
  let D := normalizationDiscriminant (A:=T) (E:=E) ChartField
  have compare (j:Bool) :
      (lineDiscriminant (E:=E) j false).map (oriented j false).toRingHom=
        normalizationDiscriminant (A:=baseChart (reference j false)) (E:=E) ChartField := by
    let : Algebra A E := linePlaneAlgebra j false
    let : Algebra F E := lineFractionAlgebra j false
    let : SMul A F := (inferInstance : Algebra A F).toSMul
    let : IsScalarTower A F E := linePlaneTower j false
    let : FiniteDimensional F E := Module.Finite.of_basis
      (lineFractionBasis (E:=E) j false (Module.finBasis ChartField E)).val
    let : Algebra.IsSeparable F E := lineFraction_separable j false
    exact discriminant_transport (oriented j false) (linePlaneFractionEquiv j false)
      (fun a=>(linePlaneFractionEquiv_apply j false a).symm) (fun _=>rfl)
  have left : (lineDiscriminant (E:=E) true false).map s.toRingHom=D := compare true
  have right : (lineDiscriminant (E:=E) false false).map t.toRingHom=D := compare false
  have both : ((lineDiscriminant (E:=E) true false).map e.toRingHom).map t.toRingHom=
      (lineDiscriminant (E:=E) false false).map t.toRingHom := by
    rw [right,Ideal.map_map]
    exact left
  have h := congrArg (Ideal.comap t.toRingHom) both
  simpa only [Ideal.comap_map_of_bijective t.toRingHom t.bijective] using h
theorem line_overlap_unit (j:Bool) (δf δi:Plane L)
    (f:lineDiscriminant (E:=E) j false=Ideal.span {δf})
    (i:lineDiscriminant (E:=E) j true=Ideal.span {δi}) :
    ∃ (c:L) (m:ℤ),c≠0 ∧
      (Bivariate.swap δf).toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*
        invert (Bivariate.swap δi).toLaurent := by
  let A := Plane L
  let R := OverlapLaurent L
  let F := FractionRing A
  let : Algebra R ChartField := (overlapField j).toAlgebra
  let : Algebra R E := ((algebraMap ChartField E).comp (overlapField j)).toAlgebra
  let : IsScalarTower R ChartField E := IsScalarTower.of_algebraMap_eq fun _=>rfl
  let : IsFractionRing R ChartField := overlapField_fraction j
  let : IsNoetherianRing R := by
    let : Algebra A R := (overlapChart L false).toAlgebra
    let : IsLocalization.Away (Polynomial.X:A) R := Lower6960.CollisionTame.overlapChart_localizes L false
    exact IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X:A)) R inferInstance
  let : IsIntegrallyClosed R := by
    let : Algebra A R := (overlapChart L false).toAlgebra
    let : IsLocalization.Away (Polynomial.X:A) R := Lower6960.CollisionTame.overlapChart_localizes L false
    exact isIntegrallyClosed_of_isLocalization R (Submonoid.powers (Polynomial.X:A)) (by
      rintro _ ⟨n,rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero))
  have transport (b:Bool) :
    (lineDiscriminant (E:=E) j b).map Bivariate.swap.toRingHom =
      overlapChartDiscriminant L ChartField E b := by
    let aA : Algebra A E := linePlaneAlgebra j b
    let : Algebra A E := aA
    let : Algebra F E := lineFractionAlgebra j b
    let : SMul A F := (inferInstance : Algebra A F).toSMul
    let ta : IsScalarTower A F E := linePlaneTower j b
    let : IsScalarTower A F E := ta
    let : FiniteDimensional F E := Module.Finite.of_basis
      (lineFractionBasis (E:=E) j b (Module.finBasis ChartField E)).val
    let : Algebra.IsSeparable F E := lineFraction_separable j b
    let : Algebra A ChartField := ((overlapField j).comp (overlapChart L b)).toAlgebra
    let B := A
    let aB : Algebra B E := ((algebraMap R E).comp (overlapChart L b)).toAlgebra
    let : Algebra B E := aB
    let : IsFractionRing B ChartField := Lower6960.CollisionTame.overlapChart_fraction L ChartField b
    let tb : IsScalarTower B ChartField E := IsScalarTower.of_algebraMap_eq
      (R:=B) (S:=ChartField) (A:=E) fun _=>rfl
    have same (x:A) : algebraMap B ChartField (Bivariate.swap x)=
        linePlaneFractionEquiv j b (algebraMap A F x) := by
      change ((overlapField j).comp (overlapChart L b)) (Bivariate.swap x)=_
      rw [overlap_field_chart,linePlaneFractionEquiv_apply]
      change ((oriented j b (Bivariate.swap (Bivariate.swap x))):ChartField)=_
      rw [Bivariate.swap_swap_apply]
    exact @discriminant_transport A B F ChartField E
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      aA aB inferInstance inferInstance ta tb
      inferInstance inferInstance inferInstance inferInstance
      Bivariate.swap.toRingEquiv (linePlaneFractionEquiv j b) same (fun _=>rfl)
  have df := (transport false).symm.trans (congrArg (Ideal.map Bivariate.swap.toRingHom) f)
  have di := (transport true).symm.trans (congrArg (Ideal.map Bivariate.swap.toRingHom) i)
  rw [Ideal.map_span,Set.image_singleton] at df di
  exact actual_overlap_unit L ChartField E _ _ df di
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedPlaneOverlap
end
end
end PackLegacyPart236

section PackLegacyPart237
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960MarkedPhysicalRows
section Merged_R6960MarkedPoleFamily
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections MonicChartLaurent RetainedRestrictionTorus ChartOverlapTests
open RetainedSurfaceClass RetainedTwistedRestriction Module Submodule LinearMap Algebra Polynomial Finset
open scoped Polynomial Lower6960.RetainedSurfaceClass Lower6960.MarkedEvaluation BigOperators
local instance : DecidableEq L := Classical.decEq _
variable (E:Type) [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def denominator (T:Finset L) : Tor E:=∏z∈T,cut E true z
def chartDenom (T:Finset L) (s:Chart) : E:=∏z∈T,algebraMap (baseChart s) E (zcut s z)
def controlled (i:ℕ) (T:Finset L) (v:E) : Prop :=
  ∀s,Regular s i (chartDenom E T s*v)
theorem denom_integral (T:Finset L) (s:Chart) : IsIntegral (baseChart s) (chartDenom E T s) := by
  unfold chartDenom
  rw [←map_prod];exact isIntegral_algebraMap
private theorem eval_cut (z y:L) : red E true z (cut E true y)=algebraMap L (Axis E true z) (z-y) := by
  have src:cut E true y=torVar E true false-algebraMap L (Tor E) y := by
    apply Subtype.ext;exact map_sub (algebraMap ChartField E) _ _
  rw [src, map_sub, fixed_value, map_sub]
  exact congrArg (fun a => algebraMap L (Axis E true z) z - a)
    ((Ideal.Quotient.mkₐ L (axisIdeal E true z)).commutes y)
private theorem denom_value (T:Finset L) (z:L) :
    Ideal.Quotient.mk (axisIdeal E true z) (denominator E T)=algebraMap L (Axis E true z) (∏y∈T,(z-y)) := by
  rw [denominator,map_prod,map_prod]
  exact Finset.prod_congr rfl (fun y _=>eval_cut E z y)
theorem denom_zero (T:Finset L) (z:L) (hz:z∈T) :
    Ideal.Quotient.mk (axisIdeal E true z) (denominator E T)=0 := by
  rw [denom_value,Finset.prod_eq_zero (f:=fun u:L=>z-u) hz (sub_self z),map_zero]
private theorem cancel_one {T:Finset L} {z:L} (mem:z∈T) (v:E) :
    ((denominator E T:E))*(v/ι (divisor true z))=(denominator E (T.erase z):E)*v := by
  have dn : (ι (divisor true z):E)≠0 :=
    (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (divisor_ne true z)
  rw [show denominator E T=cut E true z*denominator E (T.erase z) from (Finset.mul_prod_erase _ _ mem).symm]
  change (ι (divisor true z)*(denominator E (T.erase z):E))*(v/ι (divisor true z))=_
  field_simp
private theorem cleared_charts (i:ℕ) {T:Finset L} {z:L} (mem:z∈T) (s:Chart) (v:E)
    (reg:Regular s i v) : Regular s i (chartDenom E T s*(v/ι (divisor true z))) := by
  let F:=localFrame s true
  have dn : (ι (divisor true z):E)≠0 :=
    (map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (divisor_ne true z)
  have atBase:F⁻¹∈baseChart s := by
    have h:chartCoordinate s.2 scalarCoordinate∈baseChart s:=Subring.subset_closure (Or.inr (Or.inr rfl))
    by_cases ht:s.2=true <;> simp [F,localFrame,axisBit,coordinate,ht,chartCoordinate] at * <;> assumption
  have inv:IsIntegral (baseChart s) (ι (F⁻¹):E) := isIntegral_algebraMap (x:=(⟨_,atBase⟩:baseChart s))
  have eq:chartDenom E T s=ι (divisor true z)/ι F*chartDenom E (T.erase z) s := by
    rw [show chartDenom E T s=algebraMap (baseChart s) E (zcut s z)*chartDenom E (T.erase z) s from
      (Finset.mul_prod_erase _ _ mem).symm]
    change ι (zcut s z:ChartField)*_=_
    rw [zcut_value,map_div₀]
  change IsIntegral _ ((fr s)⁻¹^i*(chartDenom E T s*(v/ι (divisor true z))))
  rw [eq]
  have algebra : (fr s)⁻¹^i*(ι (divisor true z)/ι F*chartDenom E (T.erase z) s*(v/ι (divisor true z)))=
      chartDenom E (T.erase z) s*ι F⁻¹*((fr s)⁻¹^i*v) := by
    rw [map_inv₀]; field_simp [dn,(map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr (localFrame_ne s true)] <;> ring
  rw [algebra];exact ((denom_integral E _ _).mul inv).mul reg
private theorem scaled_sum {J:Type} [Fintype J] (p:J→Chart→E) (s:Chart) (d:J→L) :
    principalValue p s d=∑j,(ι (constants (d j)))*p j s := by
  classical
  simp [principalValue,Basis.constr_apply_fintype,Algebra.smul_def];rfl
theorem lift_fibres [FiniteDimensional ChartField E] (i n:ℕ) (budget:Budget E i n)
    (T:Finset L) (nz:∀z∈T,z≠0) (J:T→Type) [∀z,Fintype (J z)]
    (v:∀z:T,J z→Axis E true z.val)
    (regular:∀ (z:T) (j:J z),FibreSection (E:=E) i z.val (v z j)) (independent:∀z,LinearIndependent L (v z)) :
    ∃ D:Submodule L ((Σz:T,J z)→L), ∃ lift:D→ₗ[L]E,
      (∑z:T,Fintype.card (J z))≤n+finrank L D ∧ (∀d,controlled E i T (lift d)) ∧
      (∀ d, IsIntegral torus (lift d) → d=0) ∧
      ∀d:D,∃w:Tor E, w.val=(denominator E T:E)*lift d ∧
        ∀z:T,red E true z.val w=(∏ y∈T.erase z.val,(z.val-y)) • (∑j:J z,(d.val ⟨z,j⟩) • v z j) := by
  classical
  let Id:=Σz:T,J z
  choose W reg values compat using fun u:Id=>word_principal_parts (E:=E) i u.1.val (nz _ u.1.property) (v u.1 u.2) (regular u.1 u.2)
  let p (j:Id) (s:Chart):E:=(W j s:E)/ι (divisor true j.1.val)
  obtain ⟨D,lift,dim,part⟩:=lift_principal_parts (J:=Id) (E:=E) i n budget p compat
  have controls (d:D) (s:Chart): Regular s i (chartDenom E T s*lift d) := by
    let M:=chartDenom E T s
    let P:=principalValue p s d.val
    have hc : IsIntegral (baseChart s) ((fr s)⁻¹^i*(P-lift d)):=part d s
    have total : Regular s i (M*P) := by
      change IsIntegral _ ((fr s)⁻¹^i*(M*principalValue p s d.val))
      rw [scaled_sum,Finset.mul_sum,Finset.mul_sum]
      apply IsIntegral.sum;intro j _
      have sc:IsIntegral (baseChart s) (ι (constants (d.val j)):E) :=
        isIntegral_algebraMap (x:=(⟨_,chart_constant s (d.val j)⟩:baseChart s))
      have term:=sc.mul (cleared_charts E i j.1.property s (W j s:E) (reg j s))
      convert term using 1 <;> ring
    convert total.sub ((denom_integral E T s).mul hc) using 1 <;> ring
  have residues (d:D) : ∃w:Tor E,w.val=(denominator E T:E)*lift d ∧
      ∀z:T,red E true z.val w=(∏y∈T.erase z.val,(z.val-y)) • (∑j:J z,(d.val ⟨z,j⟩) • v z j) := by
    let a:Chart:=(false,false)
    let rem := principalValue p a d.val-lift d
    have remInt : IsIntegral torus rem := order_mono (base_torus a) (by
      simpa [a,Regular,fr,localFrame,axisBit] using part d a)
    let R:Tor E:=⟨rem,remInt⟩
    let w:Tor E:=(∑j:Id,d.val j • (denominator E (T.erase j.1.val)*W j a))-denominator E T*R
    have sum_eq : (denominator E T:E)*principalValue p a d.val =
        ((∑j:Id,d.val j • (denominator E (T.erase j.1.val)*W j a):Tor E):E) := by
      rw [scaled_sum,Finset.mul_sum]
      have castSum (f:Id→Tor E) : ((∑j,f j : Tor E):E)=∑j,(f j:E) := map_sum (Tor E).val f Finset.univ
      rw [castSum]
      apply Finset.sum_congr rfl;intro j _
      change (denominator E T:E)*(ι (constants (d.val j))*p j a)=ι (constants (d.val j))*(_*_)
      rw [mul_left_comm];exact congrArg (ι (constants (d.val j))*·) (cancel_one E j.1.property _)
    refine ⟨w,?_,fun z=>?_⟩
    · change ((∑j:Id,d.val j • (denominator E (T.erase j.1.val)*W j a):Tor E):E)-(denominator E T:E)*rem=_
      rw [←sum_eq];dsimp [rem];ring
    · let π:=Ideal.Quotient.mk (axisIdeal E true z.val)
      have vanish : π (denominator E T)=0 := denom_zero E T z.val z.property
      change π w=_
      simp only [w,map_sub,map_mul,map_sum,vanish,zero_mul,sub_zero]
      rw [Fintype.sum_sigma (fun j:Σz:T,J z=>π (d.val j • (denominator E (T.erase j.1.val)*W j a)))]
      rw [Finset.sum_eq_single z]
      · rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change (red E true z.val) (d.val ⟨z,j⟩ • (denominator E (T.erase z.val)*W ⟨z,j⟩ a))=_
        rw [map_smul]
        change _ • (π (denominator E (T.erase z.val)*W ⟨z,j⟩ a))=_
        rw [map_mul,show π (W ⟨z,j⟩ a)=v z j from values ⟨z,j⟩ a]
        have weight := denom_value E (T.erase z.val) z.val
        change π (denominator E (T.erase z.val))=_ at weight
        rw [weight,←Algebra.smul_def,smul_comm]
      · intro other _ ne
        apply Finset.sum_eq_zero;intro j _
        change red E true z.val (_ • (denominator E (T.erase other.val)*W ⟨other,j⟩ a))=0
        rw [map_smul];change _ • π (_*_) = 0
        have vz : π (denominator E (T.erase other.val))=0 :=
          denom_zero E _ _ (Finset.mem_erase.mpr ⟨Ne.symm (Subtype.val_injective.ne ne),z.property⟩)
        rw [map_mul,vz,zero_mul,smul_zero]
      · simp
  refine ⟨D,lift,by simpa only [Id,Fintype.card_sigma] using dim,controls,?_,residues⟩
  intro d noPole
  obtain ⟨w,eq,test⟩:=residues d
  have exactValue : w=denominator E T*(⟨lift d,noPole⟩:Tor E) := Subtype.ext eq
  apply Subtype.ext
  funext j
  obtain ⟨z,j⟩:=j
  have weight:(∏y∈T.erase z.val,(z.val-y))≠0 := Finset.prod_ne_zero_iff.mpr (fun y hy=>sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm)
  have zero:=test z
  rw [exactValue] at zero
  change Ideal.Quotient.mk _ (_*_)=_ at zero
  rw [map_mul,denom_zero E T z.val z.property,zero_mul] at zero
  let c:=∏y∈T.erase z.val,(z.val-y)
  have cleared:=congrArg (fun a:Axis E true z.val=>c⁻¹ • a) zero.symm
  change c⁻¹ • (c • (∑j:J z,d.val ⟨z,j⟩ • v z j))=c⁻¹ • 0 at cleared
  rw [smul_smul,inv_mul_cancel₀ weight,one_smul,smul_zero] at cleared
  exact Fintype.linearIndependent_iff.mp (independent z) _ cleared j
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedPoleFamily
section Merged_R6960MarkedFunctionSpace
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField)
open MonicFourChartDescent ChartSections MonicChartLaurent RetainedRestrictionTorus RetainedSurfaceClass
open RetainedTwistedRestriction Module Submodule LinearMap Algebra Polynomial Finset
open scoped Polynomial Lower6960.RetainedSurfaceClass Lower6960.MarkedEvaluation BigOperators
open Lower6960.MarkedEvaluation (denom_integral denom_zero)
open Lower6960.RetainedSurfaceClass (finite_along)
variable {E:Type} [Field E] [Algebra ChartField E]
local notation "ι" => algebraMap ChartField E
def Column (i:ℕ) (T:Finset L) (ordinate:Tor E) (word:L→Tor E) (v:E) : Prop :=
  controlled E i T v ∧ ∃ u:Tor E,u.val=(denominator E T:E)*v ∧
    ∀z∈T, cut E true z∣(ordinate-word z)*u
private def xpow (n:ℕ) : Tor E := (torVar E false false)^n
private theorem xpow_control (T:Finset L) {j i:ℕ} (degree : j ≤ i) : controlled E i T (xpow (E:=E) j:E) := by
  intro s
  have mem:chartCoordinate s.1 RatFunc.X∈baseChart s := Subring.subset_closure (Or.inr (Or.inl rfl))
  let Xv:E:=ι RatFunc.X
  have nn:Xv≠0:=(map_ne_zero_iff _ (algebraMap ChartField E).injective).mpr RatFunc.X_ne_zero
  have ordinary:IsIntegral (baseChart s) ((fr s:E)⁻¹^i*Xv^j) := by
    by_cases h:s.1=true
    · have z:IsIntegral (baseChart s) Xv⁻¹ := by
        have p:IsIntegral (baseChart s) (ι (chartCoordinate s.1 RatFunc.X):E) :=
          isIntegral_algebraMap (x:=(⟨_,mem⟩:baseChart s))
        simpa only [h,chartCoordinate,ite_true,map_inv₀] using p
      have eq:(fr s:E)=Xv := by simp [fr,localFrame,axisBit,coordinate,h,Xv]
      rw [eq,←Nat.sub_add_cancel degree,pow_add,mul_assoc,←mul_pow,inv_mul_cancel₀ nn,one_pow,mul_one]
      exact z.pow _
    · have eq:(fr s:E)=1 := by simp [fr,localFrame,axisBit,coordinate,h]
      rw [eq,inv_one,one_pow,one_mul]
      have p:IsIntegral (baseChart s) (ι (chartCoordinate s.1 RatFunc.X):E) :=
        isIntegral_algebraMap (x:=(⟨_,mem⟩:baseChart s))
      exact (show IsIntegral (baseChart s) Xv by simpa [chartCoordinate,h,Xv] using p).pow _
  change IsIntegral _ ((fr s)⁻¹^i*(chartDenom E T s*Xv^j))
  rw [mul_left_comm];exact (Lower6960.MarkedEvaluation.denom_integral E T s).mul ordinary
private theorem xpow_independent (a:ℕ) : LinearIndependent L (fun j:Fin a=>(xpow (E:=E) j.val:E)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff eq j
  let P:(Polynomial L):=∑h:Fin a,Polynomial.monomial h.val (coeff h)
  let eval: (Polynomial L)→+*E := (algebraMap ChartField E).comp ((MonicChartProbes.planeMap (false,false)).comp
    (Polynomial.mapRingHom (C:L→+*(Polynomial L))))
  have injective:Function.Injective eval := (algebraMap ChartField E).injective.comp
    ((MonicChartProbes.planeMap_injective _).comp (Polynomial.map_injective _ C_injective))
  have zero:eval P=0 := by
    rw [show eval P=∑h,eval (Polynomial.monomial h.val (coeff h)) from map_sum ..]
    apply Eq.trans _ eq
    apply Finset.sum_congr rfl; intro h _
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    change ι (MonicChartProbes.planeMap (false,false) ((C (coeff h)).map C)) *
      ι (MonicChartProbes.planeMap (false,false) ((Polynomial.X:(Polynomial L)).map C))^h.val=_
    rw [Polynomial.map_C,map_X,MonicChartProbes.planeMap_constants,MonicChartProbes.planeMap_abscissa]
    rfl
  have poly := (map_eq_zero_iff _ injective).mp zero
  have c:=congrArg (fun p:(Polynomial L)=>p.coeff j.val) poly
  simpa [P,Polynomial.finsetSum_coeff,coeff_monomial,Finsupp.single_apply,←Fin.ext_iff] using c
theorem family_from_fibres [FiniteDimensional ChartField E] (i n:ℕ) (budget:Budget E i n)
    (T:Finset L) (nz:∀z∈T,z≠0) (J:T→Type) [∀z,Fintype (J z)]
    (v:∀z:T,J z→Axis E true z.val) (regular:∀(z:T)(j:J z),FibreSection (E:=E) i z.val (v z j))
    (independent:∀z,LinearIndependent L (v z))
    (ordinate:Tor E) (word:L→Tor E)
    (sheet:∀(z:T)(j:J z), red E true z.val (ordinate-word z.val)*v z j=0) :
    ∃ m:ℕ, ∃ functions:Fin m→E, LinearIndependent L functions ∧
      (∀j,Column i T ordinate word (functions j)) ∧
      (∑z:T,Fintype.card (J z))+(i+1)≤n+m := by
  classical
  obtain ⟨D,lift,size,regularLift,poles,residue⟩:=lift_fibres E i n budget T nz J v regular independent
  let B:=Module.finBasis L D
  have indep:LinearIndependent L (fun j=>lift (B j)) :=
    B.linearIndependent.map' lift (LinearMap.ker_eq_bot'.mpr (fun d h=>poles d (h ▸ isIntegral_zero)))
  let a:=i+1
  let u (j:Fin a) : E:=(xpow (E:=E) j.val:E)
  let f:=Sum.elim u (fun j=>lift (B j))
  have li:LinearIndependent L f := by
    refine LinearIndependent.sum_type (R:=L) (M:=E) (v:=u) (v':=fun j=>lift (B j))
      (xpow_independent (E:=E) a) indep ?_
    rw [Submodule.disjoint_def]
    intro w ordinary lifted
    have int:IsIntegral torus w := by
      clear lifted
      induction ordinary using Submodule.span_induction with
      | mem v h=>obtain ⟨j,rfl⟩:=h;exact (xpow (E:=E) j.val).property
      | zero=>exact isIntegral_zero
      | add _ _ _ _ h q=>exact h.add q
      | smul c v _ h=>
        have sc:IsIntegral torus (ι (constants c):E):=isIntegral_algebraMap (x:=(⟨_,
          base_torus (false,false) (chart_constant _ c)⟩:torus))
        exact sc.mul h
    have le: Submodule.span L (Set.range (fun j=>lift (B j)))≤lift.range :=
      Submodule.span_le.mpr (fun _ ⟨j,eq⟩=>⟨B j,eq⟩)
    obtain ⟨d,rfl⟩:=le lifted
    rw [poles d int,map_zero]
  have on (j) : Column i T ordinate word (f j) := by
    cases j with
    | inl j =>
      refine ⟨xpow_control T (show j.val ≤ i by have := j.isLt;dsimp [a] at this;omega),
        denominator E T*xpow j.val,rfl,?_⟩
      intro z hz
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.Quotient.eq_zero_iff_mem (I:=axisIdeal E true z)).mp
      rw [map_mul,map_mul,Lower6960.MarkedEvaluation.denom_zero E T z hz,zero_mul,mul_zero]
    | inr j =>
      obtain ⟨w,eq,redW⟩:=residue (B j)
      refine ⟨regularLift (B j),w,eq,?_⟩
      intro z hz
      let zz:T:=⟨z,hz⟩
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.Quotient.eq_zero_iff_mem (I:=axisIdeal E true z)).mp
      rw [map_mul]
      change red E true z (ordinate-word z)*red E true z w=0
      rw [redW zz,mul_smul_comm,Finset.mul_sum]
      have sumzero : (∑ l:J zz,red E true z (ordinate-word z)*((B j).val ⟨zz,l⟩ • v zz l))=0 := by
        apply Finset.sum_eq_zero; intro l _
        rw [mul_smul_comm];change _ • (red E true zz.val (ordinate-word zz.val)*v zz l)=0
        rw [sheet zz l,smul_zero]
      rw [sumzero,smul_zero]
  let index:=Fintype.equivFin ((Fin a)⊕(Fin (finrank L D)))
  refine ⟨_,fun i=>f (index.symm i),li.comp _ index.symm.injective,fun i=>on _,?_⟩
  simp only [Fintype.card_sum,Fintype.card_fin]
  exact (Nat.add_le_add_right size a).trans_eq (by omega)
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedFunctionSpace
section Merged_R6960MarkedColumnPlace
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open MonicFourChartDescent ChartOverlapTests RetainedRestrictionTorus RetainedSurfaceClass RetainedTwistedRestriction
open Polynomial Finset Algebra
open scoped Polynomial BigOperators Lower6960.RetainedSurfaceClass Lower6960.MarkedEvaluation
open scoped Lower6960.MonicChart
local instance : DecidableEq Scalar := Classical.decEq _
local instance : DecidableEq ChartField := Classical.decEq _
local instance (priority := 2200) : Algebra (Polynomial Scalar) ChartField :=
  (inferInstance : Algebra (Polynomial Scalar) (RatFunc Scalar))
local instance (priority := 2200) : SMul (Polynomial Scalar) ChartField :=
  (inferInstance : Algebra (Polynomial Scalar) ChartField).toSMul
open Lower6960.MarkedEvaluation (leading_unit integral_infty)
variable {E Ω:Type} [Field E] [Field Ω] [Algebra ChartField E] [Algebra ChartField Ω]
variable [Algebra (Polynomial Scalar) Ω] [IsScalarTower (Polynomial Scalar) ChartField Ω]
local notation "ι" => algebraMap ChartField Ω
local notation "poly" => algebraMap (Polynomial Scalar) ChartField
local notation "jo" => algebraMap (Polynomial Scalar) Ω
variable (c:L) (ev:E→+*Ω) (base:∀a,ev (algebraMap ChartField E a)=algebraMap ChartField Ω (rowBase c a))
private theorem row_cut (z:L) : rowBase c (divisor true z)=poly (Polynomial.X-C (inner z)) := by
  change rowBase c (scalarCoordinate-constants z)=_
  rw [map_sub,row_parameter,row_constant,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C];rfl
private theorem pole_image (T:Finset L) :
    polePolynomial (T.image inner)=∏z∈T,(Polynomial.X-C (inner z)) := by
  classical
  exact Finset.prod_image (f:=fun z:Scalar=>Polynomial.X-C z) (fun _ _ _ _ h=>inner.injective h)
include base in
theorem mapped_denom (T:Finset L) (b:Bool) :
    ev (chartDenom E T (false,b))=jo (polePolynomial (T.image inner))/
      (if b then ι RatFunc.X else 1)^T.card := by
  classical
  rw [chartDenom,map_prod,pole_image,map_prod,←Finset.prod_const,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl;intro z _
  change ev (algebraMap ChartField E (zcut (false,b) z:ChartField))=_
  rw [base,zcut_value,map_div₀,map_div₀,row_cut,←IsScalarTower.algebraMap_apply]
  cases b <;> simp [localFrame,axisBit,coordinate,row_parameter]
include base in
theorem mapped_finite {i:ℕ} {T:Finset L} {v:E} (reg:controlled E i T v) :
    IsIntegral (Polynomial Scalar) (jo (polePolynomial (T.image inner))*ev v) := by
  have h:IsIntegral (baseChart (false,false)) (chartDenom E T (false,false)*v) := by
    simpa [Regular,fr,localFrame,axisBit] using reg (false,false)
  have v':=integral_section c _ ev base (IsFractionRing.injective (Polynomial Scalar) ChartField) (fun _ h=>finite_base c h) h
  simpa only [map_mul,mapped_denom c ev base,Bool.false_eq_true,ite_false,one_pow,div_one] using v'
include base in
theorem mapped_infty [FiniteDimensional ChartField Ω]
    [Algebra (SheetNorm.Infinity Scalar) Ω] [IsScalarTower (SheetNorm.Infinity Scalar) ChartField Ω]
    {i:ℕ} {T:Finset L} {v:E} (reg:controlled E i T v) :
    IsIntegral (SheetNorm.Infinity Scalar) (ev v) := by
  classical
  let D:=polePolynomial (T.image inner)
  have d:D.natDegree=T.card := (polePolynomial_degree _).trans (card_image_of_injective _ inner.injective)
  have h:IsIntegral (baseChart (false,true)) (chartDenom E T (false,true)*v) := by
    simpa [Regular,fr,localFrame,axisBit] using reg (false,true)
  have v':=integral_section c _ ev base (show Function.Injective (algebraMap (SheetNorm.Infinity Scalar) ChartField)
    from Subtype.val_injective) (fun _ h=>infinity_base c h) h
  rw [map_mul,mapped_denom c ev base,if_pos rfl] at v'
  have u:=Lower6960.MarkedEvaluation.leading_unit (K:=Scalar) D (polePolynomial_monic _).ne_zero
  have inv:=Lower6960.MarkedEvaluation.integral_infty (E:=Ω) u.2
  rw [map_inv₀,map_div₀,←IsScalarTower.algebraMap_apply,map_pow,d] at inv
  have nz:jo D/(ι RatFunc.X)^T.card≠0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap ChartField Ω).injective).mpr RatFunc.X_ne_zero))
    rw [IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω]
    exact (map_ne_zero_iff _ (algebraMap ChartField Ω).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (polePolynomial_monic _).ne_zero)
  change IsIntegral (SheetNorm.Infinity Scalar) ((jo D/(ι RatFunc.X)^T.card)*ev v) at v'
  have t:=inv.mul v';rwa [←mul_assoc,inv_mul_cancel₀ nz,one_mul] at t
private def boundaryPolynomial (c:L) : (Polynomial Scalar) := C (algebraMap (Polynomial L) Scalar Polynomial.X+inner c)*Polynomial.X
private theorem row_boundary : rowBase c (boundary (false,false) (true,true))=poly (boundaryPolynomial c) := by
  change rowBase c (RatFunc.X*scalarCoordinate)=_
  rw [map_mul,row_abscissa,row_parameter,boundaryPolynomial,map_mul,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_add]
  rfl
include base in
theorem torus_mem {z:Scalar} (P:MarkPlace Scalar Ω z) (nz:z≠0) (v:Tor E) : ev (v:E)∈P.V := by
  classical
  obtain ⟨n,regular⟩:=clear_torus (false,false) (v:E) v.property
  have fd:=integral_section c _ ev base (IsFractionRing.injective (Polynomial Scalar) ChartField) (fun _ h=>finite_base c h) regular
  let p:=boundaryPolynomial c
  have hn: (algebraMap (Polynomial L) Scalar Polynomial.X+inner c)≠0 := by
    change algebraMap (Polynomial L) Scalar Polynomial.X+algebraMap (Polynomial L) Scalar (C c)≠0
    rw [←map_add];exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_add_C_ne_zero _)
  have unit:IsUnit (P.lift p) := P.lift_unit (by simpa [p,boundaryPolynomial] using mul_ne_zero hn nz)
  have scaled:=P.integral_mem fd
  rw [map_mul,map_pow,base,show opposite (false,false)=(true,true) from rfl,row_boundary,←P.value] at scaled
  obtain ⟨u,hu⟩:=unit
  let undo: P.V:=↑(u⁻¹)^n
  have val:((undo:P.V):Ω)*(P.lift p:Ω)^n=1 := by
    rw [←hu];change ((↑(u⁻¹):P.V):Ω)^n*((↑u:P.V):Ω)^n=1
    have iu : ((↑(u⁻¹):P.V):Ω)*((↑u:P.V):Ω)=1 := congrArg (fun w:P.V=>(w:Ω)) u.inv_mul
    rw [←mul_pow,iu,one_pow]
  change (P.lift p:Ω)^n * ev (v:E)∈P.V at scaled
  have m:=P.V.toSubring.mul_mem undo.property scaled
  rw [←mul_assoc,val,one_mul] at m
  exact m
def mapped_torus (c:L) (ev:E→+*Ω) (base:∀a,ev (algebraMap ChartField E a)=ι (rowBase c a))
    (z:Scalar) (P:MarkPlace Scalar Ω z) (nz:z≠0) : Tor E→+*P.V :=
  (ev.comp (Tor E).val.toRingHom).codRestrict P.V.toSubring (torus_mem c ev base P nz)
include base in
theorem local_cut (z:L) (P:MarkPlace Scalar Ω (inner z)) (nz:inner z≠0) :
    mapped_torus c ev base _ P nz (cut E true z)=P.pi := by
  apply Subtype.ext
  change ev (algebraMap ChartField E (divisor true z))=(P.lift (Polynomial.X-C (inner z)):Ω)
  rw [base,row_cut,P.value]
include base in
theorem local_annihilation (z:L) (P:MarkPlace Scalar Ω (inner z)) (nz:inner z≠0)
    (u o w:Tor E) (killed:cut E true z∣(o-w)*u) :
    P.pi∣(mapped_torus c ev base _ P nz o-mapped_torus c ev base _ P nz w)*mapped_torus c ev base _ P nz u := by
  have h:=map_dvd (mapped_torus c ev base _ P nz) killed
  rwa [local_cut,map_mul,map_sub] at h
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedColumnPlace
section Merged_R6960MarkedPhysicalRows
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open MonicFourChartDescent RetainedRestrictionTorus RetainedSurfaceClass RetainedTwistedRestriction
open Polynomial Finset Algebra Module
open scoped Polynomial BigOperators Lower6960.RetainedSurfaceClass Lower6960.MarkedEvaluation
local instance : DecidableEq Scalar := Classical.decEq _
local instance : DecidableEq ChartField := Classical.decEq _
local instance (priority := 2200) : SMul (Polynomial Scalar) ChartField :=
  (inferInstance : Algebra (Polynomial Scalar) ChartField).toSMul
variable {E Ω I J:Type} [Field E] [Field Ω] [Algebra ChartField E] [Algebra ChartField Ω]
  [Algebra (Polynomial Scalar) Ω] [IsScalarTower (Polynomial Scalar) ChartField Ω] [FiniteDimensional ChartField Ω] [IsGalois ChartField Ω]
  [Fintype I] [DecidableEq I]
local notation "G" => SheetNorm.Aut Scalar Ω
local notation "ι" => algebraMap ChartField Ω
local notation "jΩ" => algebraMap (Polynomial Scalar) Ω
private theorem same_denominator (T:Finset L) : (denominator E T:E)=chartDenom E T (false,false) := by
  change (Tor E).val (∏z∈T,cut E true z)=_
  rw [map_prod,chartDenom];apply Finset.prod_congr rfl;intro z _
  change algebraMap ChartField E (divisor true z)=algebraMap ChartField E (zcut (false,false) z:ChartField)
  rw [zcut_value,show localFrame (false,false) true=1 from rfl,div_one]
theorem actual_place_rows (T:Finset L) (i e:ℕ) (v:J→E) (o:Tor E) (word:L→Tor E)
    (cols:∀j,Column i T o word (v j))
    (c:I→L) (ev:I→(E→+*Ω)) (base:∀i a,ev i (algebraMap ChartField E a)=ι (rowBase (c i) a))
    (deg:∀i,(minpoly ChartField (ev i (o:E))).natDegree=e)
    (q:I→(Polynomial (Polynomial Scalar))) (root:∀i,(q i).eval₂ (algebraMap (Polynomial Scalar) Ω) (ev i (o:E))=0)
    (z:L) (hz:z∈T) (nz:inner z≠0) (place:MarkPlace Scalar Ω (inner z))
    (sep:∀i,((q i).map (evalRingHom (inner z))).Separable)
    (fixed:∀(g:G) i,g (ev i (word z:E))=ev i (word z:E)) :
    ∃ (A:G→Matrix I J place.V) (row:G→Finset I),
      (∀g i j,(A g i j:Ω)=g (jΩ (polePolynomial (T.image inner))*ev i (v j))) ∧
      (∀g,∀i∈row g,∀j,place.pi∣A g i j) ∧
      e*(∑g:G,(row g).card)=Fintype.card G*((e-1)*Fintype.card I) := by
  classical
  let emb (g:G) (i:I):=g.toRingHom.comp (ev i)
  have overBase (g:G) (i:I) (a:ChartField) : emb g i (algebraMap ChartField E a)=ι (rowBase (c i) a) :=
    (congrArg g (base i a)).trans (g.commutes _)
  let loc (g:G) (i:I):Tor E→+*place.V:=mapped_torus (c i) (emb g i) (overBase g i) _ place nz
  choose u val ann using fun j=>(cols j).2
  let A (g:G) : Matrix I J place.V:=fun i j=>loc g i (u j)
  have realized (g:G) (i:I) (j:J) : (A g i j:Ω)=g (jΩ (polePolynomial (T.image inner))*ev i (v j)) := by
    change g (ev i (u j:E))=_
    rw [val,same_denominator,map_mul,mapped_denom (c i) (ev i) (base i)]
    simp
  let y (i:I):Ω:=ev i (o:E)
  have locmem (i:I) (a:MulAction.orbit G (y i)) : a.val∈place.V := by
    obtain ⟨g,eq⟩:=a.property
    rw [←eq]
    exact (loc g i o).property
  let ys (i:I) (a:MulAction.orbit G (y i)):place.V:=⟨a.val,locmem i a⟩
  let qs (i:I):=(q i).map place.lift
  have vanish (i:I) (a:MulAction.orbit G (y i)) : (qs i).eval (ys i a)=0 := by
    apply Subtype.val_injective (p:=fun t:Ω=>t∈place.V)
    change place.V.subtype ((qs i).eval (ys i a))=0
    rw [←Polynomial.eval₂_at_apply,show qs i=(q i).map place.lift from rfl,eval₂_map]
    have maps:place.V.subtype.comp place.lift=jΩ := RingHom.ext (fun r=>
      (place.value r).trans (IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω r).symm)
    rw [maps]
    obtain ⟨g,eq⟩:=a.property
    change (q i).eval₂ jΩ a.val=0
    rw [←eq]
    have coeff:g.toRingHom.comp jΩ=jΩ := RingHom.ext (fun r=>by
      change g (jΩ r)=jΩ r;rw [IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω,g.commutes])
    have evq:=congrArg g.toRingHom (root i)
    rw [Polynomial.hom_eval₂,coeff,map_zero] at evq
    exact evq
  let words (i:I):place.V:=loc 1 i (word z)
  obtain ⟨row,off,count⟩:=actual_unmarked_rows e y deg place.V.subtype Subtype.val_injective qs
    (fun i=>place.separable (sep i)) ys (fun _ _=>rfl) vanish words place.pi A (by
      intro g i j
      have eq:words i=loc g i (word z) := Subtype.ext (fixed g i).symm
      rw [eq]
      exact local_annihilation (c i) (emb g i) (overBase g i) z place nz (u j) o (word z) (ann j z hz))
  exact ⟨A,row,realized,off,count⟩
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedPhysicalRows
end ZMerged_R6960MarkedPhysicalRows
section ZMerged_R6960MarkedNativeNorm
section Merged_R6960MarkedFamilyFrame
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.MarkedEvaluation
open Polynomial Module Matrix Submodule Algebra
open scoped Polynomial Matrix BigOperators
variable {k E J:Type} [Field k] [Field E] [Fintype J]
local notation "F" => FractionRing (Polynomial k)
variable [Algebra (FractionRing (Polynomial k)) E] [Algebra k E] [IsScalarTower k (FractionRing (Polynomial k)) E]
local notation "ι" => algebraMap (Polynomial k) F
theorem function_frame (v:J→E) (li:LinearIndependent k v) :
    ∃ r:ℕ, r=finrank F (span F (Set.range v)) ∧
      ∃ (w:Fin r→E) (Q:Matrix (Fin r) J (Polynomial k)) (T:Matrix J (Fin r) (Polynomial k)) (pick:Fin r↪J),
        LinearIndependent F w ∧
        (∀j,v j=∑i,ι (Q i j) • w i) ∧ (∀i,w i=∑j,ι (T j i) • v j) ∧
        (Q.submatrix _root_.id pick).det≠0 ∧ Fintype.card J≤r+(Q.submatrix _root_.id pick).det.natDegree := by
  classical
  obtain ⟨I,σ,inj,sp,ind⟩:=exists_linearIndependent' F v
  letI : Finite I:=Finite.of_injective σ inj
  letI : Fintype I:=Fintype.ofFinite I
  let r:=Fintype.card I
  let e:Fin r≃I:=(Fintype.equivFin I).symm
  let sel:Fin r↪J:=e.toEmbedding.trans ⟨σ,inj⟩
  have il:LinearIndependent F (fun i=>v (sel i)):=ind.comp e e.injective
  let U:=span F (Set.range (fun i=>v (sel i)))
  have same : U=span F (Set.range v) := by
    rw [←sp];exact congrArg (span F) (e.surjective.range_comp (v ∘ σ))
  let b : Basis (Fin r) F U:=Basis.span il
  let f (j:J):U:=⟨v j,same ▸ subset_span ⟨j,rfl⟩⟩
  let M:Matrix (Fin r) J F:=fun i j=>b.equivFun (f j) i
  let synth:(Fin r→F)→ₗ[F]E:=U.subtype.comp b.equivFun.symm.toLinearMap
  have evaluation (j:J):synth (M.col j)=v j := by
    change ((b.equivFun.symm (b.equivFun (f j)):U):E)=_
    rw [LinearEquiv.symm_apply_apply]
  have base : M.submatrix _root_.id sel=1 := by
    ext i j
    change b.repr (f (sel j)) i=_
    have ej : f (sel j)=b j := Subtype.ext (Basis.coe_span_apply il j).symm
    rw [ej,b.repr_self,Matrix.one_apply,Finsupp.single_apply]
    simp only [eq_comm]
  have liM : LinearIndependent k M.col :=
    LinearIndependent.of_comp (synth.restrictScalars k) (show LinearIndependent k (synth∘M.col) from
      (show synth∘M.col=v from funext evaluation).symm ▸ li)
  obtain ⟨Q,T,B,pick,_,rep,back,nz,sz⟩ := primitive_minor M ⟨sel,by rw [base,Matrix.det_one];exact one_ne_zero⟩ liM
  have detB:B.det≠0 := by
    have eq:1 = B.det*((Q.map ι).submatrix _root_.id sel).det := by
      have h:=congrArg Matrix.det base.symm
      rw [rep,Matrix.submatrix_mul _ _ _root_.id _root_.id sel Function.bijective_id,Matrix.submatrix_id_id,Matrix.det_mul,Matrix.det_one] at h
      exact h
    exact fun h=>one_ne_zero (eq.trans (by rw [h,zero_mul]))
  let w (j:Fin r):E:=synth (B.col j)
  have sx:Function.Injective synth:=Subtype.val_injective.comp b.equivFun.symm.injective
  have ilB:LinearIndependent F B.col:=Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr detB))
  have sin {A D C:Type} [Fintype D] (N:Matrix A D F) (U':Matrix D C F) (j:C) :
      (N*U').col j=∑l:D,U' l j • N.col l := by
    ext i;rw [Finset.sum_apply];simp only [Matrix.col_apply,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨r,?_,w,Q,T,pick,ilB.map' synth (LinearMap.ker_eq_bot_of_injective sx),?_,?_,nz,?_⟩
  · rw [←same,finrank_eq_card_basis b,Fintype.card_fin]
  · intro j
    calc v j=synth (M.col j):=(evaluation j).symm
         _ = _ := by rw [rep,sin,map_sum];simp only [map_smul,Matrix.map_apply,w]
  · intro i
    change synth (B.col i)=_
    rw [back,sin,map_sum];simp only [map_smul,Matrix.map_apply,evaluation]
  · simpa only [Fintype.card_fin] using sz
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedFamilyFrame
section Merged_R6960MarkedNativeNorm
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (Scalar ChartField)
open MonicFourChartDescent RetainedRestrictionTorus RetainedSurfaceClass CollisionMarked Polynomial Matrix Algebra Finset Module Submodule
open scoped Polynomial Matrix BigOperators Lower6960.MarkedEvaluation Lower6960.RetainedSurfaceClass
local instance : DecidableEq Scalar := Classical.decEq _
local instance : DecidableEq ChartField := Classical.decEq _
local instance (priority:=2200) : SMul (Polynomial Scalar) ChartField := (inferInstance:Algebra (Polynomial Scalar) ChartField).toSMul
variable {E:Type} [Field E] [Algebra ChartField E]
local notation "j" => algebraMap (Polynomial Scalar) ChartField
local notation "aE" => algebraMap ChartField E
def planeFinite : NormalizedFiber.Plane L→+*ChartField :=
  (baseChart (reference true false)).subtype.comp (oriented true false).toRingHom
local notation "πp" => planeFinite
local instance (priority:=2300) : Algebra Scalar ChartField :=
  RatFunc.instAlgebraOfPolynomial Scalar Scalar
scoped instance scalarFieldAlgebra (E:Type) [Field E] [Algebra ChartField E] : Algebra Scalar E :=
  ((algebraMap ChartField E).comp RatFunc.C).toAlgebra
scoped instance scalarFieldTower (E:Type) [Field E] [Algebra ChartField E] : IsScalarTower Scalar ChartField E :=
  IsScalarTower.of_algebraMap_eq (fun r=>rfl)
scoped instance constantScalarTower (E:Type) [Field E] [Algebra ChartField E] : IsScalarTower L Scalar E :=
  IsScalarTower.of_algebraMap_eq (fun r=>rfl)
theorem native_norm {J:Type} [Fintype J] (v:J→E) (li:LinearIndependent L v)
    (i:ℕ) (T:Finset L) (nz:∀z∈T,z≠0) (o:Tor E) (word:L→Tor E)
    (cols:∀h,Column i T o word (v h)) (b:PowerBasis ChartField E) (simple:(minpoly ChartField b.gen).Separable)
    (a:ChartField) (an:a≠0) (ord:(o:E)=aE a*b.gen)
    (q:(Polynomial (NormalizedFiber.Plane L))) (root:q.eval₂ ((algebraMap ChartField E).comp πp) (o:E)=0)
    (sep:∀z∈T,(q.map (genericFibreBase z)).Separable)
    (baseWord:∀z∈T,∃w:ChartField,(word z:E)=aE w) :
    ∃ (r d:ℕ),r=finrank Scalar (span Scalar (Set.range v)) ∧ Fintype.card J≤r+d ∧ b.dim*d≤T.card*r := by
  classical
  have : FiniteDimensional ChartField E:=b.finite
  obtain ⟨r,rank,w,Q,T₀,pick,wli,exp,back,nq,m⟩:=function_frame v li
  obtain ⟨p,ps,c,ev,horizontal,det⟩:=horizontal_frame_over (k:=L) swapBase b simple w wli
  let Ω:=p.SplittingField
  let δ:=algebraMap ChartField Ω
  letI : IsGalois ChartField Ω := IsGalois.of_separable_splitting_field (p:=p) ps
  let jeg:=algebraMap (Polynomial Scalar) Ω
  have extb (n:Fin r) (a:ChartField) : ev n (aE a)=δ (rowBase (c n) a) := horizontal n a
  have cof (n:Fin r) (z:(Polynomial L)) : ev n (algebraMap Scalar E (algebraMap (Polynomial L) Scalar z))=jeg (z.map inner) := by
    change ev n (aE (RatFunc.C _))=_
    rw [extb,row_seed_polynomial];exact (IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω _).symm
  let A:Matrix (Fin r) J Ω:=fun n t=>ev n (v t)
  let B:Matrix (Fin r) (Fin r) Ω:=fun n t=>ev n (w t)
  let inc:=jeg.comp (Polynomial.mapRingHom inner)
  have eqA:A=B*Q.map inc := by
    ext n t;change ev n (v t)=_
    rw [exp,map_sum,Matrix.mul_apply]
    apply Finset.sum_congr rfl;intro h _
    rw [Algebra.smul_def,map_mul,cof,mul_comm];rfl
  have eqB:B=A*T₀.map inc := by
    ext n t;change ev n (w t)=_
    rw [back,map_sum,Matrix.mul_apply]
    apply Finset.sum_congr rfl;intro h _
    rw [Algebra.smul_def,map_mul,cof,mul_comm];rfl
  let labels:=T.image inner
  let place (z:Scalar):=markPlace Scalar Ω z
  let qs (n:Fin r):=q.map (rowPlane (c n))
  have localRoot (n:Fin r) : (qs n).eval₂ jeg (ev n (o:E))=0 := by
    have mapcoef:jeg.comp (rowPlane (c n))=(ev n).comp ((algebraMap ChartField E).comp πp) :=
      RingHom.ext (fun a=>(IsScalarTower.algebraMap_apply (Polynomial Scalar) ChartField Ω _).trans
        ((congrArg δ (row_plane (c n) a)).symm.trans (extb n _).symm))
    rw [show qs n=q.map (rowPlane (c n)) from rfl,eval₂_map,mapcoef,←Polynomial.hom_eval₂,root,map_zero]
  have deg (n:Fin r) : (minpoly ChartField (ev n (o:E))).natDegree=b.dim := by
    rw [ord];exact scaled_row_degree b (rowBase (c n)) (ev n) (extb n) a an
  have records (z:Scalar) (hz:z∈labels) :
      ∃ (A':SheetNorm.Aut Scalar Ω→Matrix (Fin r) J (place z).V) (rows:SheetNorm.Aut Scalar Ω→Finset (Fin r)),
      (∀g n h,(A' g n h:Ω)=g (jeg (polePolynomial labels)*A n h)) ∧
      (∀g,∀n∈rows g,∀h,(place z).pi∣A' g n h) ∧
      b.dim*(∑g,(rows g).card)=Fintype.card (SheetNorm.Aut Scalar Ω)*((b.dim-1)*Fintype.card (Fin r)) := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨wx,wordValue⟩:=baseWord x hx
    apply actual_place_rows T i b.dim v o word cols c ev extb deg qs localRoot x hx
      ((map_ne_zero_iff _ inner.injective).mpr (nz x hx)) (place (inner x))
    · intro n
      change ((q.map (rowPlane (c n))).map _).Separable
      rw [Polynomial.map_map,row_specialization,←Polynomial.map_map]
      exact (sep x hx).map
    · intro g n;rw [wordValue,extb,g.commutes]
  choose A' row fetch off freq using records
  let locals (z:Scalar) := if hz:z∈labels then A' z hz else 0
  let rows (z:Scalar) := if hz:z∈labels then row z hz else fun _=>∅
  have cost:=count_from_original_columns inner labels Q T₀ pick nq A B det eqA eqB
    (fun n h=>mapped_finite (c n) (ev n) (extb n) (cols h).1)
    (fun n h=>mapped_infty (c n) (ev n) (extb n) (cols h).1) b.dim (by
      have :=Module.finrank_pos (R:=ChartField) (M:=E); rwa [b.finrank] at this)
    (fun z=>(place z).V) (fun z=>(place z).lift) (fun z=>(place z).V.subtype)
    (fun _=>Subtype.val_injective) (fun z=>RingHom.ext (place z).value) (fun z=>(place z).pi)
    (fun z _=>⟨(place z).pi_ne,(place z).pi_residue,rfl⟩) locals rows
    (fun z hz g n h=>by rw [show locals z=A' z hz from dif_pos hz];exact fetch z hz g n h)
    (fun z hz=>by simpa only [locals,rows,dif_pos hz] using off z hz)
    (fun z hz=>by simpa only [rows,dif_pos hz] using freq z hz)
  exact ⟨r,_,rank,m,by simpa only [labels,card_image_of_injective _ inner.injective,Fintype.card_fin] using cost⟩
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedNativeNorm
end ZMerged_R6960MarkedNativeNorm
end
end PackLegacyPart237

section PackLegacyPart238
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra
open RetainedRestrictionTorus MarkedEvaluation
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
variable {E : Type} [Field E] [Algebra ChartField E]
local instance multiplesAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
def chartSubring (b:Bool) (z:L) : Subring (Axis E true z) where
  carrier := chartImage E true z b
  zero_mem' := (chartImage E true z b).zero_mem
  one_mem' := ⟨1,isIntegral_one,map_one (Ideal.Quotient.mk (axisIdeal E true z))⟩
  add_mem' := (chartImage E true z b).add_mem
  mul_mem' := by
    rintro _ _ ⟨u,iu,rfl⟩ ⟨v,iv,rfl⟩
    exact ⟨u*v,iu.mul iv,map_mul (Ideal.Quotient.mk (axisIdeal E true z)) _ _⟩
  neg_mem' := (chartImage E true z b).neg_mem
theorem chart_poly_mem [FiniteDimensional ChartField E] (b:Bool) (z:L) (nz:z≠0) (h:(Polynomial L)) :
    polyMap E true z b h∈chartImage E true z b := by
  let : Algebra (Plane L) E := axisPlaneAlgebra b
  let e := axisFibreData (E:=E) b z nz
  refine (e.property.2.2 _).mp ⟨baseMap E z h,?_⟩
  exact axisFibreData_scalar b z nz h
theorem marked_axis_multiple [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
    (z:L) (nz:z≠0) (η:AxisGeneric (E:=E) z)
    (h d : (Polynomial L)) (a:ℕ) (degree:h.natDegree≤a) (unit:d.eval 0≠0)
    (finite : ∃ v∈chartImage E true z false,
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z false h)*η)
    (infinity : ∃ v∈chartImage E true z true,
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z true d)*η) :
    ∃ v:Axis E true z,FibreSection (E:=E) a z v ∧
      axisToGeneric (E:=E) z v=axisToGeneric (E:=E) z (polyMap E true z false h)*η := by
  let U := Axis E true z
  let V := AxisGeneric (E:=E) z
  let Af := chartSubring (E:=E) false z
  let Ai := chartSubring (E:=E) true z
  let ρ := axisToGeneric (E:=E) z
  let ι := ρ.comp (algebraMap L U)
  let xu : Vˣ := Units.map ρ.toMonoidHom (axisX (E:=E) z)
  let φf : Af→+*V := ρ.comp Af.subtype
  let φi : Ai→+*V := ρ.comp Ai.subtype
  let poly := (polyMap E true z true).codRestrict Ai (fun h=>chart_poly_mem true z nz h)
  let : Algebra (Polynomial L) Ai := poly.toAlgebra
  have ev (b:Bool) (p:(Polynomial L)) :
      ρ (polyMap E true z b p)=p.eval₂ ι (if b then (↑xu⁻¹:V) else ↑xu) := by
    rw [axis_polyEval,Polynomial.hom_eval₂]
    cases b <;> rfl
  have scal (p:(Polynomial L)) : φi (algebraMap (Polynomial L) Ai p)=p.eval₂ ι (↑xu⁻¹) := ev true p
  have common (u:Af) : ∃ n:ℕ,∃ v:Ai,φi v=(↑xu⁻¹:V)^n*φf u := by
    let S := Submonoid.powers (Polynomial.X:(Polynomial L))
    let : Module (Polynomial L) U := Module.compHom U (chartEmbedding (k:=L) true).toRingHom
    let nmap := nativeMap E true z true
    let : IsLocalizedModule S nmap := native_localization E true z nz true
    obtain ⟨⟨v,p⟩,rel⟩ := IsLocalizedModule.surj S nmap (u:U)
    obtain ⟨n,pn⟩ := p.property
    let y : Ai := ⟨v.val,v.property⟩
    refine ⟨n,y,?_⟩
    change axisLaurent E true z (chartEmbedding true (p:(Polynomial L)))*(u:U)=v.val at rel
    have axisPow : axisLaurent E true z (chartEmbedding true (p:(Polynomial L)))=((↑(axisX (E:=E) z)⁻¹:U)^n) := by
      rw [show axisLaurent E true z (chartEmbedding true (p:(Polynomial L)))=polyMap E true z true p from
        DFunLike.congr_fun (signed_chart E true z true) _]
      rw [←pn,map_pow,axis_polyEval]
      exact congrArg (·^n) (eval₂_X _ _)
    rw [axisPow] at rel
    have mapped := congrArg ρ rel
    rw [map_mul,map_pow] at mapped
    exact mapped.symm
  obtain ⟨vf,vfm,vfeq⟩ := finite
  obtain ⟨vi,vim,vieq⟩ := infinity
  have fin : ∃ u:Af,φf u=h.eval₂ ι (xu:V)*η :=
    ⟨⟨vf,vfm⟩,vfeq.trans (congrArg (·*η) (ev false h))⟩
  have inf : ∃ u:Ai,φi u=d.eval₂ ι (↑xu⁻¹)*η :=
    ⟨⟨vi,vim⟩,vieq.trans (congrArg (·*η) (ev true d))⟩
  obtain ⟨u,v,ueq,veq⟩ := marked_multiple_two_charts ι xu φf φi scal common η d unit inf h a degree fin
  have target : (v:U)=((↑(axisX (E:=E) z)⁻¹:U)^a)*(u:U) := by
    apply axisToGeneric_injective z nz
    rw [map_mul,map_pow]
    exact veq
  have umf : (u:U)∈chartImage E true z false := u.property
  have vmi : (v:U)∈chartImage E true z true := v.property
  exact ⟨(u:U),fibreSection_of_chart_pair (E:=E) a z (u:U) umf (target ▸ vmi),
    ueq.trans (congrArg (·*η) (ev false h).symm)⟩
end
end Lower6960.CollisionMarked
end

section
section Merged_R6960CollisionMarkedAxisWord
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass LineEuler Polynomial Algebra Module
open RetainedRestrictionTorus
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
variable {E : Type} [Field E] [Algebra ChartField E]
local instance wordAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
local instance wordFibreRing [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (sliceIdeal E z)
private def relocatedPowerBasis (b:PowerBasis ChartField E) :
    let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
    PowerBasis (FractionRing (Plane L)) E := by
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let m := axisFractionBasis (E:=E) false b.basis
  exact { gen := b.gen, dim := b.dim, basis := m.val
          basis_eq_pow := fun i=>(m.property i).trans (b.basis_eq_pow i) }
def axisScaledOrdinate (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0) (g:E)
    (root : let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval g (projectedRaw P)=0) : Tor E := by
  let : Algebra (Plane L) E := axisPlaneAlgebra false
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := axisPlaneTower false
  exact intoTorus E (reference true false)
    (axisPlaneOrder false (scaledRoot (projectedRaw P) g pn root))
def axisScaledWord (P:CurvatureSquares.Ordinate) (z:L) (S:(Polynomial L)) : Tor E :=
  along E true false ((projectedRaw P).leadingCoeff.eval (C z)*S)
theorem actual_axis_projector [FiniteDimensional ChartField E] (p:ℕ)
    [CharP (FractionRing (Polynomial L)) p]
    (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0)
    (large:2≤P.natDegree) (small:P.natDegree<p)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root : let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (z:L) (nz:z≠0) (S:(Polynomial L)) (mark:RetainedCompression.MarkedFiber P z S) :
    ∃ η:AxisGeneric (E:=E) z, IsReduced (AxisGeneric (E:=E) z) ∧ η^2=η ∧ η≠0 ∧
      axisToGeneric (E:=E) z (red E true z
        (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S))*η=0 := by
  let : Algebra (Plane L) E := axisPlaneAlgebra false
  let : Algebra (FractionRing (Plane L)) E := axisFractionAlgebra false
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := axisPlaneTower false
  let c := relocatedPowerBasis b
  let : FiniteDimensional (FractionRing (Plane L)) E := Module.Finite.of_basis c.basis
  let G := axisGenericData (E:=E) false z nz
  let q := (projectedRaw P).integralNormalization.map (genericFibreBase z)
  let g := G.val
  obtain ⟨e,H,_,sep,_,_,_,_,idem,nonzero,_,kills⟩ :=
    projected_word_sheet p P large small c dim root z S mark
  let η := g (e (AdjoinRoot.mk q H))
  have r : IsReduced (AdjoinRoot q) := separable_adjoinRoot_reduced q sep
  let f := g.symm.trans e.toRingEquiv.symm
  have redV : IsReduced (AxisGeneric (E:=E) z) := by
    constructor
    intro x hx
    apply f.injective
    rw [map_zero]
    exact r.eq_zero _ (hx.map f.toRingHom)
  refine ⟨η,redV,?_,fun h=>nonzero (g.map_eq_zero_iff.mp h),?_⟩
  · exact (map_pow g _ 2).symm.trans (congrArg g idem)
  let y := (projectedRaw P).leadingCoeff.eval (C z)*S
  let U := Axis E true z
  let V := FibreGeneric (E:=E) z
  let K := FractionRing (Polynomial L)
  let a := scaledRoot (projectedRaw P) b.gen pn root
  let φ := axisFibreData (E:=E) false z nz
  have wordVal : genericFibreBase z (projectedRaw P).leadingCoeff*RetainedCompression.incl S=
      algebraMap (Polynomial L) K y := by
    rw [map_mul]
    rfl
  have kills' : ((1 ⊗ₜ[(Polynomial L)] quotientMap E z a : V)-algebraMap (Polynomial L) V y)*
      e (AdjoinRoot.mk q H)=0 := by
    rw [wordVal] at kills
    exact kills
  have mapped := congrArg g kills'
  rw [map_mul,map_sub,map_zero,G.property.1,axisGenericData_scalar,φ.property.2.1] at mapped
  change (axisToGeneric (E:=E) z (red E true z (axisScaledOrdinate P pn b.gen root))-
    axisToGeneric (E:=E) z (red E true z (axisScaledWord P z S)))*η=0 at mapped
  change axisToGeneric (E:=E) z (Ideal.Quotient.mk (axisIdeal E true z)
    (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S))*η=0
  rw [map_sub,map_sub]
  exact mapped
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisWord
section Merged_R6960CollisionMarkedAxisFamily
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open K1_14 (L)
open MonicChart (ChartField)
open NormalizedFiber RetainedSurfaceClass RetainedRestrictionTorus MarkedEvaluation Polynomial
open CollisionTame Finset Module
open scoped Lower6960.CollisionMarked Lower6960.RetainedSurfaceClass Polynomial TensorProduct
open Lower6960.CollisionMarked (chart_poly_mem chartSubring)
variable {E : Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E]
  [Algebra.IsSeparable ChartField E]
local instance familyAxisRing (z:L) : CommRing (Axis E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (axisIdeal E true z)
theorem actual_axis_marked_family (p:ℕ) [CharP L p] [CharP (FractionRing (Polynomial L)) p]
    (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0)
    (large:2≤P.natDegree) (small:P.natDegree<p)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root : let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (z:L) (nz:z≠0) (S:(Polynomial L)) (mark:RetainedCompression.MarkedFiber P z S) (s:ℕ)
    (δf δi:Plane L) (nf:δf≠0) (ni:δi≠0)
    (df:axisDiscriminant (E:=E) false=Ideal.span {δf})
    (di:axisDiscriminant (E:=E) true=Ideal.span {δi})
    [DecidableEq L]
    (gi:(Bivariate.swap δi).trailingCoeff.eval z≠0) :
    (branchProduct (Bivariate.swap δf)).map (evalRingHom z)≠0 ∧
    ∃ d:(Polynomial L), d≠0 ∧ d^2∣δf.eval (C z) ∧
      (∀ x∈d.roots,2≤((branchProduct (Bivariate.swap δf)).map (evalRingHom z)).rootMultiplicity x) ∧
      ∃ v:Fin (s+1-d.natDegree)→Axis E true z,
        LinearIndependent L v ∧
        (∀i,FibreSection (E:=E) s z (v i)) ∧
        ∀i,red E true z (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S)*v i=0 := by
  classical
  let U := Axis E true z
  let V := AxisGeneric (E:=E) z
  let ρ := axisToGeneric (E:=E) z
  obtain ⟨η,reduced,idem,nonzero,kills⟩ := actual_axis_projector p P pn large small b dim root z nz S mark
  let : IsReduced V := reduced
  have size : finrank ChartField E<p := by rw [b.finrank,dim]; exact small
  obtain ⟨gf,d,dn,dsquare,dsupport,clearF⟩ := actual_axis_finite_index (E:=E) p size z nz δf nf df
  obtain ⟨D,d0,clearI⟩ := actual_axis_infinity_index (E:=E) p size z nz δi ni di gi
  let J := Fin (s+1-d.natDegree)
  let h (i:J) : (Polynomial L) := d*Polynomial.X^i.val
  have degree (i:J) : (h i).natDegree≤s := by
    unfold h
    rw [natDegree_mul dn (pow_ne_zero _ Polynomial.X_ne_zero),natDegree_X_pow]
    have lt := i.isLt
    change i.val<s+1-d.natDegree at lt
    omega
  obtain ⟨a,am,ae⟩ := clearF η idem
  have clear_prod (i:J) : ∃ v∈chartImage E true z false,
      ρ v=ρ (polyMap E true z false (h i))*η := by
    let c := polyMap E true z false (Polynomial.X^i.val)
    refine ⟨c*a,(Lower6960.CollisionMarked.chartSubring (E:=E) false z).mul_mem
      (Lower6960.CollisionMarked.chart_poly_mem false z nz _) am,?_⟩
    rw [map_mul,ae]
    change ρ (polyMap E true z false (Polynomial.X^i.val))*_=
      ρ (polyMap E true z false (d*Polynomial.X^i.val))*η
    rw [map_mul,map_mul]
    ring
  choose v vreg vvalue using fun i:J=>marked_axis_multiple z nz η (h i) D s (degree i) d0
    (clear_prod i) (clearI η idem)
  refine ⟨gf,d,dn,dsquare,dsupport,v,?_,vreg,?_⟩
  · have units_poly (w:(Polynomial L)) (wne:w≠0) : IsUnit (ρ (polyMap E true z false w)) := by
      let : Algebra (Plane L) E := axisPlaneAlgebra false
      let R := (Polynomial L)
      let K := FractionRing R
      let W := FibreGeneric (E:=E) z
      let e := (axisGenericData (E:=E) false z nz).val
      rw [←axisGenericData_scalar (E:=E) false z nz w]
      have wu := IsUnit.mk0 (algebraMap R K w) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr wne)
      change IsUnit (e (algebraMap R W w))
      rw [IsScalarTower.algebraMap_apply R K W]
      let jW : K→+*W := Algebra.TensorProduct.includeLeftRingHom (R:=R) (A:=K) (B:=Fiber E z)
      have out : IsUnit ((e.toRingHom.comp jW) (algebraMap R K w)) := RingHom.isUnit_map (e.toRingHom.comp jW) wu
      exact out
    apply Fintype.linearIndependent_iff.mpr
    intro c zero i
    let H : (Polynomial L) := ∑ j:J,Polynomial.monomial j.val (c j)
    let f : (Polynomial L)→+*V := ρ.comp (polyMap E true z false)
    have HC (q:L) : f (C q)=ρ (algebraMap L U q) := by
      change ρ (polyMap E true z false (C q))=_
      rw [axis_polyEval,eval₂_C]
    have eq : f (d*H)*η=0 := by
      have mapped := congrArg ρ zero
      rw [map_sum,map_zero] at mapped
      unfold H
      rw [mul_sum,map_sum,Finset.sum_mul]
      apply Eq.trans _ mapped
      apply Finset.sum_congr rfl
      intro j _
      rw [←C_mul_X_pow_eq_monomial]
      have changePoly : d*(C (c j)*Polynomial.X^j.val)=C (c j)*h j := by dsimp [h]; ring
      rw [changePoly,map_mul,HC]
      change ρ (algebraMap L U (c j))*ρ (polyMap E true z false (h j))*η =
        ρ (algebraMap L U (c j)*v j)
      rw [map_mul ρ,show ρ (v j)=ρ (polyMap E true z false (h j))*η from vvalue j]
      ring
    have Hzero : H=0 := by
      by_contra Hn
      have u : IsUnit (f (d*H)) := units_poly _ (mul_ne_zero dn Hn)
      obtain ⟨u,hu⟩ := u
      have k := congrArg (fun x:V=>(↑u⁻¹:V)*x) eq
      rw [mul_zero,←mul_assoc,←hu,Units.inv_mul,one_mul] at k
      exact nonzero k
    have c0 := congrArg (fun f:(Polynomial L)=>f.coeff i.val) Hzero
    simp only [H,Polynomial.finsetSum_coeff,coeff_monomial,Finsupp.single_apply,←Fin.ext_iff,coeff_zero] at c0
    have val : (∑ j:J, if j=i then c j else 0)=c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ ne; simp [ne]
      · simp
    exact val.symm.trans c0
  · intro i
    apply axisToGeneric_injective z nz
    rw [map_mul,map_zero,vvalue]
    calc _ = (ρ (red E true z (axisScaledOrdinate P pn b.gen root-axisScaledWord P z S))*η)*
          ρ (polyMap E true z false (h i)) := by ring
         _ = _ := by rw [kills,zero_mul]
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedAxisFamily
end

section
section Merged_R6960CollisionMarkedGlobalSum
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial LaurentPolynomial CollisionTame Finset
open scoped Polynomial BigOperators
private theorem overlap_degree_one {R:Type} [CommRing R] [IsDomain R]
    (δf δi:(Polynomial R)) (nf:δf≠0) (c:R) (m:ℤ)
    (overlap:δf.toLaurent=LaurentPolynomial.C c*T m*invert δi.toLaurent) :
    (δf.natDegree:ℤ)≤m := by
  let n : ℤ := δf.natDegree
  have left : δf.toLaurent.coeff n≠0 := Finsupp.mem_support_iff.mp (by
    rw [support_coeff_toLaurent]
    exact Finset.mem_map.mpr ⟨_,natDegree_mem_support_of_nonzero nf,rfl⟩)
  by_contra! bad
  change m<n at bad
  have right : δi.toLaurent.coeff (-(n-m))=0 := by
    apply Finsupp.notMem_support_iff.mp
    rw [support_coeff_toLaurent]
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    change (j:ℤ)=-(n-m) at hj
    omega
  have eq := congrArg (fun f:LaurentPolynomial R=>f.coeff n) overlap
  rw [←single_eq_C_mul_T,AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (n-m) (by intro v _; omega),
    invert_apply,right,mul_zero] at eq
  exact left eq
theorem plane_overlap_degree_caps {k:Type} [Field k]
    (δf δi:(Polynomial (Polynomial k))) (nf:δf≠0) (c:k) (cn:c≠0) (m:ℤ)
    (overlap:δf.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δi.toLaurent) :
    (δf.natDegree:ℤ)≤m ∧ (δi.natDegree:ℤ)≤m := by
  refine ⟨overlap_degree_one δf δi nf (C c) m overlap,?_⟩
  have ni : δi≠0 := by
    rintro rfl
    apply nf
    exact Polynomial.toLaurent_injective (by simpa only [map_zero,mul_zero] using overlap)
  have moved := congrArg (invert (R:=(Polynomial k))) overlap
  rw [map_mul,map_mul,invert_C,invert_T,involutive_invert] at moved
  have mirror : δi.toLaurent=LaurentPolynomial.C (Polynomial.C c⁻¹)*T m*invert δf.toLaurent := by
    rw [moved]
    calc _ = (LaurentPolynomial.C (Polynomial.C c⁻¹) * LaurentPolynomial.C (Polynomial.C c)) *
              (T m * T (-m)) * δi.toLaurent := by
                 rw [←map_mul,←map_mul,inv_mul_cancel₀ cn,map_one,map_one,←T_add,add_neg_cancel,T_zero,one_mul,one_mul]
         _ = _ := by ring
  exact overlap_degree_one δi δf ni (C c⁻¹) m mirror
theorem plane_degree_from_line_transition {k:Type} [Field k]
    (δf δi:(Polynomial (Polynomial k))) (nf:δf≠0) (c:k) (cn:c≠0) (m:ℤ)
    (overlap:δf.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δi.toLaurent)
    (z:k) (good:δf.map (evalRingHom z)≠0)
    (df di:(Polynomial k)) (af:Associated df (δf.map (evalRingHom z))) (ai:Associated di (δi.map (evalRingHom z)))
    (G:LaurentPolynomial k) (unit:IsUnit G) (trace:invert di.toLaurent=G^2*df.toLaurent)
    (s:ℕ) (measure:G.degree=((-(s:ℤ):ℤ):WithBot ℤ)) :
    δf.natDegree≤2*s ∧ δi.natDegree≤2*s := by
  obtain ⟨d,gdeg,exponent⟩ := overlap_transition_exponent δf δi c cn m overlap
    (evalRingHom z) good df di af ai G unit trace
  have d_eq := WithBot.coe_injective (gdeg.symm.trans measure)
  obtain ⟨f,i⟩ := plane_overlap_degree_caps δf δi nf c cn m overlap
  omega
theorem native_index_sum {k:Type} [Field k] [IsAlgClosed k] [DecidableEq k]
    (p:ℕ) [CharP (FractionRing (Polynomial k)) p]
    (δ:(Polynomial (Polynomial k))) (nz:δ≠0) (s t:ℕ)
    (xc:CurvatureSquares.height δ≤2*s) (zc:δ.natDegree≤2*t) (tame:2*s<p)
    (U:Finset k) (idx:k→(Polynomial k))
    (good:∀z∈U,(branchProduct (Bivariate.swap δ)).map (evalRingHom z)≠0)
    (support:∀z∈U,∀x∈(idx z).roots,
      2≤((branchProduct (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x)
    (square:∀ z∈U,(idx z)^2∣δ.eval (Polynomial.C z)) :
    (∑ z∈U,(idx z).natDegree)≤8*s*t := by
  let D := Bivariate.swap δ
  have nD : D≠0 := (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
  have xD : D.natDegree≤2*s := xc
  have zD : CurvatureSquares.height D≤2*t := by
    change (Bivariate.swap (Bivariate.swap δ)).natDegree≤2*t
    rwa [Bivariate.swap_swap_apply]
  have small : (branchProduct D).natDegree<p :=
    (natDegree_le_of_dvd (branch_dvd D nD) nD).trans_lt (xD.trans_lt tame)
  have sep := BranchCollisions.tame_separable p (branch_squarefree D) small
  apply branch_index_of_discriminant D nD sep U good idx support ?_ xD zD
  intro z hz
  have eq : δ.eval (Polynomial.C z)=D.map (evalRingHom z) := by
    simpa only [D,Bivariate.swap_swap_apply] using RetainedCompression.eval_swap D z
  exact eq ▸ square z hz
end
end Lower6960.CollisionMarked
end Merged_R6960CollisionMarkedGlobalSum
section Merged_R6960MarkedActualCount
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.MarkedEvaluation
open K1_14 (L)
open MonicChart (ChartField Scalar)
open CollisionMarked NormalizedFiber RetainedRestrictionTorus RetainedSurfaceClass
open RetainedTwistedRestriction Polynomial Finset Algebra Module Submodule
open scoped Polynomial BigOperators Lower6960.MarkedEvaluation Lower6960.RetainedSurfaceClass
open Lower6960.RetainedSurfaceClass (finite_along)
variable {E:Type} [Field E] [Algebra ChartField E] [FiniteDimensional ChartField E] [Algebra.IsSeparable ChartField E]
local notation "aE" => algebraMap ChartField E
theorem actual_good_count (p:ℕ) [CharP L p] [CharP Scalar p] [DecidableEq L]
    (P:CurvatureSquares.Ordinate) (pn:projectedRaw P≠0) (lo:2≤P.natDegree) (hi:P.natDegree<p)
    (b:PowerBasis ChartField E) (dim:b.dim=P.natDegree)
    (root:let : Algebra (Plane L) E := axisPlaneAlgebra false; aeval b.gen (projectedRaw P)=0)
    (s t:ℕ) (positive:0<s) (tame:2*s<p) (surface:Budget E (s-1) (s+s*t))
    (δf δi:Plane L) (nf:δf≠0) (ni:δi≠0)
    (df:axisDiscriminant (E:=E) false=Ideal.span {δf}) (di:axisDiscriminant (E:=E) true=Ideal.span {δi})
    (xc:CurvatureSquares.height δf≤2*s) (zc:δf.natDegree≤2*t)
    (U:Finset L) (nz:∀z∈U,z≠0) (words:L → Polynomial L) (mark:∀z∈U,RetainedCompression.MarkedFiber P z (words z))
    (boundary:∀z∈U,(Bivariate.swap δi).trailingCoeff.eval z≠0)
    (vertical:∀(m:ℕ)(v:Fin m→E),(∀j,controlled E (s-1) U (v j))→
      finrank Scalar (span Scalar (Set.range v))+s≤P.natDegree*s) :
    U.card≤9*P.natDegree*t+P.natDegree*(P.natDegree-1) := by
  classical
  let ord:=axisScaledOrdinate P pn b.gen root
  let word (z:L):Tor E:=axisScaledWord P z (words z)
  have one (z:U):=(actual_axis_marked_family (E:=E) p P pn lo hi b dim root z.val (nz _ z.property) (words z)
    (mark _ z.property) (s-1) δf δi nf ni df di (boundary _ z.property))
  choose good d dn square support v indep reg kills using one
  let index (z:L):(Polynomial L):=if hz:z∈U then d ⟨z,hz⟩ else 1
  have sum:=native_index_sum p δf nf s t xc zc tame U index (fun z hz=>good ⟨z,hz⟩)
    (fun z hz=>by rw [show index z=d ⟨z,hz⟩ from dif_pos hz];exact support ⟨z,hz⟩)
    (fun z hz=>by rw [show index z=d ⟨z,hz⟩ from dif_pos hz];exact square ⟨z,hz⟩)
  let J (z:U):=Fin (s-1+1-(d z).natDegree)
  obtain ⟨m,f,li,columns,lifts⟩:=family_from_fibres (E:=E) (s-1) (s+s*t) surface U nz J v reg indep ord word kills
  let raw:=projectedRaw P
  let a:=planeFinite raw.leadingCoeff
  have scale : (ord:E)=aE a*b.gen := rfl
  have aa : Function.Injective planeFinite:=Subtype.val_injective.comp (oriented true false).injective
  have an : a≠0 := (map_ne_zero_iff _ aa).mpr (leadingCoeff_ne_zero.mpr pn)
  have rr : raw.eval₂ ((algebraMap ChartField E).comp planeFinite) b.gen=0 := root
  have scaledRoot : raw.integralNormalization.eval₂ ((algebraMap ChartField E).comp planeFinite) (ord:E)=0 := by
    let j:Plane L→+*E:=(algebraMap ChartField E).comp planeFinite
    letI := j.toAlgebra
    exact integralNormalization_aeval_eq_zero (z:=b.gen) (show aeval b.gen raw=0 from rr)
      (fun a h=>((algebraMap ChartField E).injective.comp aa) (h.trans (map_zero j).symm))
  have wordBase (z:L) (_:z∈U):∃w:ChartField,(word z:E)=aE w := by
    let w:=raw.leadingCoeff.eval (C z)*words z
    refine ⟨planeFinite (C w),?_⟩
    have eq:=Lower6960.RetainedSurfaceClass.finite_along E true false w
    exact congrArg (fun v:Tor E=>(v:E)) eq.symm
  obtain ⟨r,poles,rank,dimBound,orbit⟩:=native_norm f li (s-1) U nz ord word columns b
    (Algebra.IsSeparable.isSeparable ChartField b.gen) a an scale raw.integralNormalization scaledRoot
    (fun z hz=>normalized_fibre_separable z P _ p (by omega) hi (mark z hz)) wordBase
  have rle := vertical m f (fun j=>(columns j).1)
  rw [←rank] at rle
  let loss:=∑z∈U,(index z).natDegree
  have localSize :
      U.card*s≤loss+∑z:U,Fintype.card (J z) := by
    rw [show U.card*s=∑z:U,s from (by simp)]
    have together := Finset.sum_le_sum (s:=Finset.univ) (fun (z:U) _=>
      show s≤(index z.val).natDegree+Fintype.card (J z) from by
        rw [show index z.val=d z from dif_pos z.property]
        change s≤(d z).natDegree+Fintype.card (Fin (s-1+1-(d z).natDegree))
        rw [Fintype.card_fin];omega)
    rw [Finset.sum_add_distrib] at together
    have matched : ∑ z:U,(index z.val).natDegree=loss := by
      change ∑ z∈U.attach,(index z.val).natDegree=_
      exact Finset.sum_attach U (fun a=>(index a).natDegree)
    rwa [matched] at together
  rw [dim] at orbit
  rw [Fintype.card_fin] at dimBound
  apply price (loss:=loss) (obstructions:=s+s*t) (ordinary:=s) (meromorphic:=m) (rank:=r) (pole:=poles)
    positive (by omega) rle sum le_rfl le_rfl _ dimBound orbit
  omega
end Lower6960.MarkedEvaluation
end
end Merged_R6960MarkedActualCount
end
end PackLegacyPart238
