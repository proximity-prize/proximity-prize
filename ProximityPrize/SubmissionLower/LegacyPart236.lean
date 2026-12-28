import ProximityPrize.SubmissionLower.LegacyPart234
set_option linter.all false
set_option Elab.async false

section AgMerge_LegacyPart235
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
end AgMerge_LegacyPart235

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
