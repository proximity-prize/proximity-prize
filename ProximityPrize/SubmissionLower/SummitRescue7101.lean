import ProximityPrize.SubmissionLower.LegacyPart111
import ProximityPrize.SubmissionLower.LegacyPart138
import ProximityPrize.SubmissionLower.LegacyPart245
import ArkLib.Data.Polynomial.ClassicalWronskian
import ProximityPrize.SubmissionLower.SummitBanks7101
import ProximityPrize.SubmissionLower.SummitRect7101

section PackSummitFactor7101
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
-- Source module LegacyPart246
section
set_option linter.all false
set_option Elab.async false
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
end

-- Source module SummitFactor7101
section
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178305 agreement threshold. -/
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
theorem pure_node_price_summit8 {w s T} (W : Word 178305 142390 w s T)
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
    (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
  let H := Lower6960.certifiedHeight e 142390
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
      (P.coeff j).natDegree+142390*j≤H := by
    rw [coefficient]
    by_cases zero : (view f).coeff j=0
    · rw [zero,natDegree_zero,zero_add,mul_comm 142390]
      unfold H Lower6960.certifiedHeight
      split
      · unfold Lower6960.FarHighCompression.heightCap
        exact Nat.mul_le_mul_right _ (by omega)
      · unfold Lower6960.FarDenseCompression.heightCap
        exact Nat.mul_le_mul_right _ (by omega)
    exact (abscissa_coeff_height f 142390 j zero).trans bounded
  have Hfit : 142390*P.natDegree≤H :=
    (Nat.le_add_left ..).trans (weights _ le_rfl)
  have resBound : (paddedRes P).natDegree≤resultantWidth P.natDegree H 142390 := by
    have h := Lower6960.RetainedCompression.derivative_weighted_add_le P P.natDegree
      H 142390 ep weights
    have eq := resultantWidth_eq (e:=P.natDegree) (d:=142390) (H:=H) ep Hfit
    exact Nat.le_of_add_le_add_right (h.trans_eq eq.symm)
  have room : 2*resultantWidth P.natDegree H 142390<K1.p := by
    rw [deg]
    exact (by decide +kernel : ∀ j : Fin 74,
      2 * resultantWidth j.val (Lower6960.certifiedHeight j.val 142390) 142390 < K1.p) ⟨e, hi⟩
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
  exact common_coboundary_zero_generic b P H 142390 K1.p prim e2 dimension tame weights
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
    (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
    (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
    (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
    (hi : f.degreeOf ordinate<74) (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
    (hi : f.degreeOf ordinate<74) (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
    (hi : f.degreeOf ordinate<74) (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
    (hi : f.degreeOf ordinate<74) (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
    (hi : f.degreeOf ordinate<74) (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
    (hi : f.degreeOf ordinate<74) (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
    (bounded:height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390) (basis:PowerBasis ChartField E)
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
    (bounded:height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390) (basis:PowerBasis ChartField E)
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
    (bounded:height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390) (nonlin:¬RetainedLinear.GeometricallyLinear (view f))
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
  have width (j:ℕ):(Q.coeff j).natDegree≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390 := by
    have d:(Q.coeff j).natDegree=((view f).coeff j).natDegree:=by
      simp only [Q,RetainedLinear.toSeed,Polynomial.coe_mapRingHom,coeff_map,natDegree_map_eq_of_injective (RetainedLinear.incl_injective L)]
    rw [d]
    by_cases z:(view f).coeff j=0
    · rw [z,natDegree_zero];omega
    · exact (Nat.le_add_right _ _).trans ((RetainedCompression.abscissa_coeff_height f 142390 j z).trans bounded)
  have hr (n':ℕ) (eq:n'=Q.natDegree)
      (F':Basis (Fin n') (Polynomial Scalar) (chartOrder (k:=Scalar) (E:=E) false))
      (I':Basis (Fin n') (Polynomial Scalar) (chartOrder (k:=Scalar) (E:=E) true))
      (dd:(normalizedTransition F' I').det.degree=((-(s:ℤ):ℤ):WithBot ℤ)) :
      s≤(Q.natDegree-1)*Lower6960.certifiedHeight (f.degreeOf ordinate) 142390 := by
    subst n'
    obtain ⟨d,dg,db⟩:=actual_horner_budget Q _ (by omega) width b.gen root
      (b.natDegree_minpoly.trans (dim.trans e0.symm)) F' I'
    have eq:d= -(s:ℤ):=WithBot.coe_injective (dg.symm.trans dd)
    rw [eq,neg_neg] at db
    exact_mod_cast db
  have cap:=hr _ (rank.trans e0.symm) F I det
  have tame:2*s<K1.p := by
    have h:2*((f.degreeOf ordinate-1)*Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)<K1.p := by
      exact (by decide +kernel : ∀j:Fin 74,2*((j.val-1)*Lower6960.certifiedHeight j.val 142390)<K1.p) ⟨_,hi⟩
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
    (bounded : height 142390 f≤Lower6960.certifiedHeight (f.degreeOf ordinate) 142390)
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
abbrev agreement : ℕ := 178305
abbrev wordDegree : ℕ := 142390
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
end
end PackSummitFactor7101

section PackSummitRescue7101
set_option Elab.async false
set_option linter.all false

/- Use a regular label and the complement of its marks. For the simple
differential equation one clean evaluation together with the constant
coordinate determines the whole kernel, so two samples suffice. -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Koala7113.Pivot
open Module Polynomial Finset
open scoped Classical

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
  {d : ℕ} {op : K → V →ₗ[K] E}

def Degree (d : ℕ) (op : K → V →ₗ[K] E) : Prop :=
  ∀ (v : V) (l : E →ₗ[K] K), ∃ p : K[X], p.natDegree ≤ d ∧ ∀ z, p.eval z = l (op z v)

theorem minor [FiniteDimensional K V] (hd : Degree d op) (U : Submodule K V) (y : K)
    (hy : Disjoint U (op y).ker) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ finrank K V*d ∧
      ∀ z, P.eval z ≠ 0 → Disjoint U (op z).ker := by
  have hi : ((op y).comp U.subtype).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact Subtype.ext (Submodule.disjoint_def.mp hy _ v.property hv)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ hi
  let f (z : K) := g.comp ((op z).comp U.subtype)
  let b := Module.finBasis K U
  let l (i : Fin (finrank K U)) :=
    (Finsupp.lapply i).comp (b.repr.toLinearMap.comp g)
  choose p hp he using fun i j => hd (U.subtype (b j)) (l i)
  let M := Matrix.of p
  have val (z : K) : M.det.eval z = LinearMap.det (f z) := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact he i j z
  refine ⟨M.det,?_,?_,?_⟩
  · intro h
    have hz := val y
    rw [h,eval_zero,show f y = LinearMap.id from hg,LinearMap.det_id] at hz
    exact zero_ne_one hz
  · rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    refine (natDegree_smul_le ..).trans ((natDegree_prod_le ..).trans ?_)
    refine (Finset.sum_le_sum (s:=univ) (fun i _ => hp (σ i) i)).trans ?_
    simpa using Nat.mul_le_mul_right d (Submodule.finrank_le U)
  · intro z h
    rw [val] at h
    have hk := (LinearMap.isUnit_iff_ker_eq_bot _).mp
      ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    apply Submodule.disjoint_def.mpr
    intro v hv heq
    have vv : (⟨v,hv⟩ : U) ∈ (f z).ker := by
      change g (op z v) = 0
      rw [LinearMap.mem_ker.mp heq, map_zero]
    rw [hk,Submodule.mem_bot] at vv
    exact congrArg Subtype.val vv

theorem regular [FiniteDimensional K V] (hd : Degree d op) (W : Submodule K V)
    (y : K) {s : Finset K} (hs : finrank K V*d < s.card) :
    ∃ z ∈ s, finrank K ↥(W ⊓ (op z).ker) ≤ finrank K ↥(W ⊓ (op y).ker) := by
  let H := W ⊓ (op y).ker
  obtain ⟨D,hD⟩ := H.exists_isCompl
  let U := D ⊓ W
  have hsup : H ⊔ U = W := by
    rw [show U = D ⊓ W from rfl,← sup_inf_assoc_of_le D (show H ≤ W from inf_le_left),
      hD.sup_eq_top,top_inf_eq]
  have hdis : Disjoint U (op y).ker := by
    apply Submodule.disjoint_def.mpr
    exact fun v hv ho => Submodule.disjoint_def.mp hD.disjoint v ⟨hv.2,ho⟩ hv.1
  obtain ⟨P,hn,hp,h⟩ := minor hd U y hdis
  obtain ⟨z,hz,hnz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (((Multiset.toFinset_card_le _).trans (card_roots' P)).trans_lt (hp.trans_lt hs))
  rw [Multiset.mem_toFinset,mem_roots hn] at hnz
  have h0 : Disjoint (W ⊓ (op z).ker) U := (h z hnz).symm.mono_left inf_le_right
  have h1 : Disjoint H U := hD.disjoint.mono_right inf_le_left
  have eq := H.finrank_sup_add_finrank_inf_eq U
  have eq' := (W ⊓ (op z).ker).finrank_sup_add_finrank_inf_eq U
  rw [hsup,h1.eq_bot,finrank_bot] at eq
  rw [h0.eq_bot,finrank_bot] at eq'
  have hm := Submodule.finrank_mono
    (show (W ⊓ (op z).ker) ⊔ U ≤ W from sup_le inf_le_left inf_le_right)
  exact ⟨z,hz,show finrank K ↥(W ⊓ (op z).ker) ≤ finrank K H by omega⟩

def limit (a b D : ℕ) : ℕ → ℕ
  | 0 => D
  | n+1 => max D (1 + (b * limit a b D n)/a)

theorem sample [FiniteDimensional K V] {I : Type} (hd : Degree d op)
    {Γ : Finset K} {a b D : ℕ} (ha : 0 < a) (hD : finrank K V*d ≤ D)
    (v : K → V) (miss : K → Finset I) (H : I → Submodule K V)
    (nonzero : ∀ z ∈ Γ, v z ≠ 0)
    (solve : ∀ z ∈ Γ, op z (v z) = 0)
    (small : ∀ z ∈ Γ, (miss z).card ≤ b)
    (avoid : ∀ z ∈ Γ, ∀ i ∈ miss z, v z ∉ H i)
    (overlap : ∀ z ∈ Γ, ∀ x ∈ Γ, x ≠ z → a ≤ ((miss z).filter fun i => v x ∈ H i).card)
    (n : ℕ) (W : Submodule K V) (y : K)
    (hy : finrank K ↥(W ⊓ (op y).ker) ≤ n) (s : Finset K) (hs : s ⊆ Γ)
    (ok : ∀ z ∈ s, v z ∈ W) :
    s.card ≤ limit a b D n := by
  induction n generalizing W s y with
  | zero =>
    by_contra! ht
    obtain ⟨z,hz,he⟩ := regular hd W y (s:=s) (hD.trans_lt ht)
    have eq := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (he.trans hy))
    have hm : v z ∈ W ⊓ (op z).ker := ⟨ok z hz, solve z (hs hz)⟩
    rw [eq,Submodule.mem_bot] at hm
    exact nonzero z (hs hz) hm
  | succ n ih =>
    rw [limit]
    by_cases ht : s.card ≤ D
    · exact ht.trans (le_max_left ..)
    obtain ⟨z,hz,he⟩ := regular hd W y (s:=s) (hD.trans_lt (not_le.mp ht))
    have count (i : I) (hi : i ∈ miss z) :
        ((s.erase z).filter fun x => v x ∈ H i).card ≤ limit a b D n := by
      have hl : (W ⊓ H i) ⊓ (op z).ker < W ⊓ (op z).ker := by
        refine lt_of_le_not_ge (inf_le_inf_right _ inf_le_left) ?_
        intro sub
        exact avoid z (hs hz) i hi
          (sub (show v z ∈ W ⊓ (op z).ker from ⟨ok z hz,solve z (hs hz)⟩)).1.2
      have hu := Submodule.finrank_lt_finrank_of_lt hl
      apply ih (W ⊓ H i) z (by omega)
      · exact (filter_subset _ _).trans ((erase_subset ..).trans hs)
      intro x hx
      have m := mem_filter.mp hx
      exact ⟨ok x (mem_of_mem_erase m.1),m.2⟩
    have total : (s.erase z).card*a ≤ b*limit a b D n := by
      calc
        _ = ∑ _x ∈ s.erase z, a := by simp
        _ ≤ ∑ x ∈ s.erase z, ∑ i ∈ miss z, if v x ∈ H i then 1 else 0 := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.sum_boole,Nat.cast_id]
          exact overlap z (hs hz) x (hs (mem_of_mem_erase hx)) (mem_erase.mp hx).1
        _ = ∑ i ∈ miss z, ((s.erase z).filter fun x => v x ∈ H i).card := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_boole,Nat.cast_id]
        _ ≤ ∑ _i ∈ miss z, limit a b D n := sum_le_sum count
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (limit a b D n) (small z (hs hz))
    have bound := (Nat.le_div_iff_mul_le ha).mpr total
    rw [card_erase_of_mem hz] at bound
    exact le_max_of_le_right (by omega)

end Koala7113.Pivot
end

noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset Koala7113.Pivot
open scoped Classical
variable {F E I Γ : Type} [Field F] [Field E] [Algebra F E]
  (j : F[X] →ₐ[F] E) (A B C₀ : E[X]) (z₀ : F)
  (node word : I → F) (d : ℕ)

def pivotCap (n a d D : ℕ) := limit (a-d) (n-a) ((d+2)*D) 2

theorem pivot_count [Fintype I] (hj : Function.Injective j) (nodes : Function.Injective node)
    {p : ℕ} [CharP F p] (small : d < p) (slope : A.eval (algebraMap F E z₀) ≠ 0)
    {a D : ℕ} (da : d < a) (an : a ≤ Fintype.card I)
    (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D) (hC : C₀.natDegree ≤ D)
    (T : Finset Γ) (label : Γ → F) (linj : Function.Injective label)
    (P : Γ → F[X]) (pinj : Set.InjOn P T) (s : Γ → Finset I)
    (size : ∀ γ ∈ T, a ≤ (s γ).card) (val : ∀ γ ∈ T, ∀ k ∈ s γ, (P γ).eval (node k) = word k)
    (deg : ∀ γ ∈ T, (P γ).natDegree ≤ d)
    (ode : ∀ γ ∈ T, equation j A B C₀ (label γ) (P γ) 1 = 0) :
    T.card ≤ pivotCap (Fintype.card I) a d D := by
  classical
  rcases T.eq_empty_or_nonempty with rfl|hT
  · simp
  letI : Nonempty Γ := ⟨hT.choose⟩
  let V := ↥(degreeLT F (d+1)) × F
  let op (z : F) : V →ₗ[F] E :=
    (LinearMap.fst F E (F × F)).comp (system j A B C₀ d 0 0 0 0 z)
  have hd : Degree D op := by
    intro v l
    let g : F[X] := v.1
    let Q := C (j g.derivative) * A + C (j g) * B + C (algebraMap F E v.2) * C₀
    have bound : Q.natDegree ≤ D := natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hA)
        ((natDegree_C_mul_le _ _).trans hB)) ((natDegree_C_mul_le _ _).trans hC)
    obtain ⟨R,hR,he⟩ := polynomial_entry l Q D bound
    refine ⟨R,hR,fun z => ?_⟩
    rw [he]
    congr 1
    change Q.eval _ = equation j A B C₀ z g v.2
    simp only [Q,equation,eval_add,eval_mul,eval_C]
    ring
  have hr : finrank F V = d+2 := by
    unfold V
    rw [finrank_prod, (degreeLTEquiv F (d+1)).finrank_eq, finrank_self, finrank_pi, Fintype.card_fin]
  have hexc : ∃ i, clean j A B C₀ z₀ node d i := by
    by_contra! hn
    have h := bad_count j A B C₀ z₀ node d hj nodes small slope univ (fun i _ => hn i)
    rw [card_univ] at h
    omega
  obtain ⟨i,hi⟩ := hexc
  let test (i : I) : V →ₗ[F] F :=
    (LinearMap.fst F F F).comp ((LinearMap.snd F E (F × F)).comp
      (system j A B C₀ d (node i) (word i) 0 0 z₀))
  have hk : finrank F ↥(op z₀).ker ≤ 2 := by
    let tag : V →ₗ[F] F := LinearMap.snd _ _ _
    let c : ↥(op z₀).ker →ₗ[F] F × F := ((test i).prod tag).comp (op z₀).ker.subtype
    have h : c.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨⟨g,x⟩,ho⟩ hh
      change ((g : F[X]).eval (node i) - x*word i, x) = (0,0) at hh
      obtain ⟨hv,rfl⟩ := Prod.mk.inj hh
      rw [zero_mul, sub_zero] at hv
      have hg : (g : F[X]).natDegree ≤ d := by
        by_cases h : (g : F[X]) = 0
        · simp [h]
        exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp g.property))
      exact Subtype.ext (Prod.ext (Subtype.ext (hi g hg ho hv)) rfl)
    have eq := LinearMap.finrank_range_add_finrank_ker (K := F) (V := ↥(op z₀).ker) (V₂ := F × F) c
    rw [h, finrank_bot, add_zero] at eq
    have le := c.range.finrank_le
    rw [eq] at le
    simpa only [finrank_prod, finrank_self] using le
  let S := T.image label
  let f := Function.invFun label
  have hf (z : F) (hz : z ∈ S) : f z ∈ T ∧ label (f z) = z := by
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hz
    rw [show f (label γ) = γ from Function.leftInverse_invFun linj γ]
    exact ⟨hγ,rfl⟩
  let g (z : F) (hz : z ∈ S) : ↥(degreeLT F (d+1)) :=
    ⟨P (f z), mem_degreeLT.mpr (degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (deg _ (hf z hz).1))))⟩
  let v (z : F) : V := if hz : z ∈ S then (g z hz,1) else 0
  have vv (z : F) (hz : z ∈ S) : v z = (g z hz,1) := dif_pos hz
  let hit (z : F) := univ.filter fun i => (P (f z)).eval (node i) = word i
  have mass (z : F) (hz : z ∈ S) : a ≤ (hit z).card :=
    (size _ (hf z hz).1).trans (card_le_card (fun i hi =>
      mem_filter.mpr ⟨mem_univ _, val _ (hf z hz).1 i hi⟩))
  have good (z : F) (hz : z ∈ S) (i : I) : v z ∈ (test i).ker ↔ i ∈ hit z := by
    rw [vv z hz]
    change (P (f z)).eval (node i) - 1*word i = 0 ↔ _
    simp [hit,sub_eq_zero]
  rw [← card_image_of_injective T linj]
  refine sample (Γ := S) hd (Nat.sub_pos_of_lt da) (by rw [hr]) v
    (fun z => (hit z)ᶜ) (fun i => (test i).ker) ?_ ?_ ?_ ?_ ?_ 2 ⊤ z₀
    (by rw [top_inf_eq]; exact hk) S (Subset.refl _) (fun z _ => Submodule.mem_top)
  · intro z hz h
    rw [vv z hz] at h
    exact one_ne_zero (congrArg Prod.snd h)
  · intro z hz
    rw [vv z hz]
    have h := ode _ (hf z hz).1
    rw [(hf z hz).2] at h
    exact h
  · intro z hz
    rw [card_compl]
    exact Nat.sub_le_sub_left (mass z hz) _
  · exact fun z hz i hi h => mem_compl.mp hi ((good z hz i).mp h)
  · intro z hz x hx hne
    have ne : P (f x) ≠ P (f z) := by
      intro e
      apply hne
      rw [← (hf x hx).2, ← (hf z hz).2, pinj (hf x hx).1 (hf z hz).1 e]
    have hi : (hit x ∩ hit z).card ≤ d := by
      refine (root_count _ nodes.injOn (sub_ne_zero.mpr ne) ?_).trans
        ((natDegree_sub_le ..).trans (max_le (deg _ (hf x hx).1) (deg _ (hf z hz).1)))
      intro i h
      obtain ⟨ha,hb⟩ := mem_inter.mp h
      rw [eval_sub, (mem_filter.mp ha).2, (mem_filter.mp hb).2, sub_self]
    have eq : ((hit z)ᶜ.filter fun i => v x ∈ (test i).ker) = hit x \ hit z := by
      ext i
      simp only [mem_filter, mem_compl, good x hx, mem_sdiff, and_comm]
    rw [eq]
    have hmass := mass x hx
    have hc := card_sdiff_add_card_inter (hit x) (hit z)
    omega
end Lower6960.ShortOde
end

noncomputable section
namespace Lower6960.ShortOde
open Polynomial Finset K1 K1_14 K1_14_2_2_2_1
private theorem pivot_slope_form {G : Jet} (jg : jetDegree G ≤ 1) :
    G.coeff 1 = C ((G.coeff 1).coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  apply Nat.eq_zero_of_le_zero
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  by_contra nz
  have h := (jetDegree_le _ _).mp jg 1 r nz
  omega
def pivotJetCap (a d u : ℕ) := max (u+p*u) (pivotCap 262144 a d (u+p*u))
theorem pivot_jet_count {a d u : ℕ} (da : d < a) (an : a ≤ 262144) (up : u < p)
    {w : I → K} {s : K → K[X]} {T : Finset K}
    (fam : RetainedShortening.Word a d w s T) (label : K → K) (inj : Function.Injective label)
    {G : Jet} (jg : jetDegree G ≤ 1) (ng : G.natDegree = 1) (sg : seedDegree G ≤ u)
    (zero : ∀ γ ∈ T, jetAt G (label γ) (s γ) = 0) :
    T.card ≤ pivotJetCap a d u := by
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
    have main := pivot_count embed (view 1 0) (view 0 1) (view 0 0) z node w d
      embed_injective ProximityPrize.Benchmark.IRSProfile.domain.injective small hz da
      (by rw [size];exact an) (width 1 0) (width 0 1) (width 0 0)
      T label inj s fam.distinct S sz hit fam.degree
      (fun γ h=>jet_equation jg ng (zero γ h))
    rw [size] at main
    exact main.trans (le_max_right _ _)
  · push Not at exists_ref
    have nz : (G.coeff 1).coeff 0 ≠ 0 := by
      intro h
      have eq : G.coeff 1 = 0 := (pivot_slope_form jg).trans (by rw [h,map_zero])
      have lead : G.leadingCoeff = 0 := by rw [leadingCoeff,ng,eq]
      simp [leadingCoeff_eq_zero.mp lead] at ng
    have good : view 1 0 ≠ 0 := frobeniusGraph_ne_zero p (by decide) _ nz
      ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans_lt (((seedDegree_le _ _).mp sg 1 0).trans_lt up))
    have distinct : Function.Injective (fun γ => algebraMap K FX (label γ)) :=
      (algebraMap K FX).injective.comp inj
    exact (root_count T distinct.injOn good (fun _ _=>exists_ref _)).trans
      ((width 1 0).trans (le_max_left _ _))

theorem pivot_price : pivotJetCap 178305 142389 19 ≤ 41000000000000000 := by decide +kernel
end Lower6960.ShortOde
end
end
/- Adapted from eylonyogev’s 71.00 proof for the 178305 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeRescue71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
section Z6969Source2533
set_option autoImplicit true
namespace Research7000.FarSummitRetained
open Polynomial Finset
open K1 (I K p)
open K1_14 (Equation FX Seeds L atMark atX graphEval liftPoly seedEmbedding)
open KoalaRect (axisDegree axisDegree_le_iff)
open Lower6960
open FarSummitTerminal (witness)
open RetainedCompression (MarkedFiber integral_project specialize incl)
open CurvatureSquares (zView Ordinate)
open RetainedShortening (Word)
open Research6969.FarSummitFactorPrice (agreement wordDegree rate)
open scoped Polynomial Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
abbrev cap : ℕ := 154000000000000000
def axisCap (e : ℕ) : ℕ := (witness e).order 1-1
private theorem budget (i : Fin 74) :
    (rate (max 3 i.val)+(2*i.val-1))*(p+1)*axisCap i.val+(max 3 i.val-1)*i.val≤cap ∧
      (2*i.val-1)*axisCap i.val<p := by
  fin_cases i <;> decide +kernel
private def determinant (f : Equation) : Seeds := f.resultant f.derivative f.natDegree (f.natDegree-1)
private theorem det_axis (f : Equation) (i : Fin 2) :
    (determinant f).degreeOf i≤(2*f.natDegree-1)*axisDegree f i := by
  have coeffs := (axisDegree_le_iff f i _).mp le_rfl
  have der (j : ℕ) : (f.derivative.coeff j).degreeOf i≤axisDegree f i := by
    rw [coeff_derivative]
    have eq : ((j:Seeds)+1)=MvPolynomial.C ((j:FX)+1) := by simp
    rw [eq]
    apply (MvPolynomial.degreeOf_mul_le ..).trans
    rw [MvPolynomial.degreeOf_C,Nat.add_zero]
    exact coeffs (j+1)
  exact (ThirdPole.resultant_axis f f.derivative _ _ _ _ i coeffs der).trans
    (by rw [←Nat.add_mul]; apply Nat.mul_le_mul_right; omega)
private theorem singular (f : Equation) (sep : (f.map (algebraMap Seeds K1_14_2.SeedField)).Separable)
    (T : Finset K) (label : K→K) (inj : Function.Injective label)
    (small : (2*f.natDegree-1)*axisDegree f 0<p) :
    (T.filter (fun γ=>graphEval (label γ) (determinant f)=0)).card≤
      (2*f.natDegree-1)*(axisDegree f 0+p*axisDegree f 1) := by
  classical
  let B:=T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
  let coord (γ : K) := seedEmbedding (label γ)
  have eq : (B.image coord).card=B.card := card_image_of_injective _ (seedEmbedding.injective.comp inj)
  have nz : determinant f≠0 := resultant_derivative_ne_zero_of_separable_map_fractionField f sep
  have bound := K1_10.frobenius_coefficient_exception_count p _ _ (by decide) _ nz
    (det_axis f 0) small (det_axis f 1) (B.image coord) (by
      intro z hz
      obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hγ).2)
  rw [eq] at bound
  exact bound.trans_eq (by ring)
theorem count {w : I→K} {s : K→K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K→K) (inj : Function.Injective label)
    (f : Equation) (pos : 0<f.natDegree) (small : f.natDegree<74)
    (sep : (f.map (algebraMap Seeds K1_14_2.SeedField)).Separable)
    (axis : ∀ j : Fin 2, axisDegree f j<(witness f.natDegree).order 1)
    (roots : ∀ γ∈T, atMark f (label γ) (s γ)=0) :
    T.card≤cap := by
  classical
  let e := f.natDegree
  let n := max 3 e
  let v := axisDegree f 0+p*axisDegree f 1
  have axis' (j : Fin 2) : axisDegree f j≤axisCap e := by
    have bound := axis j
    change axisDegree f j < (witness e).order 1 at bound
    change axisDegree f j≤(witness e).order 1-1
    omega
  obtain ⟨price, tame⟩ := budget ⟨e,small⟩
  change (rate n+(2*e-1))*(p+1)*axisCap e+(n-1)*e≤cap at price
  change (2*e-1)*axisCap e<p at tame
  have smallAxis := (Nat.mul_le_mul_left (2*e-1) (axis' 0)).trans_lt tame
  have fn : f≠0 := fun z=>by rw [z,natDegree_zero] at pos; omega
  have ep : 1≤2*e-1 := by dsimp only [e];omega
  have fp : axisDegree f 0<p := by
    have z := Nat.mul_le_mul_right (axisDegree f 0) ep
    rw [Nat.one_mul] at z
    exact z.trans_lt smallAxis
  obtain ⟨D,P,dn,pn,degree,seed,calls⟩ :=
    integral_project f fn fp ((axisDegree_le_iff f 0 _).mp le_rfl)
      ((axisDegree_le_iff f 1 _).mp le_rfl)
  let B := T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
  let S := T\B
  have bad : B.card≤(2*e-1)*v := singular f sep T label inj smallAxis
  let z (γ : K) := algebraMap K L (label γ)
  have lift_inj : Function.Injective z := (algebraMap K L).injective.comp inj
  have dnon : incl D≠0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) FX)).mpr dn
  have marks (γ : K) (mem : γ∈S) : MarkedFiber P (z γ) (liftPoly (s γ)) := by
    obtain ⟨tg,good⟩:=mem_sdiff.mp mem
    have safe : graphEval (label γ) (determinant f)≠0 :=
      fun eq=>good (mem_filter.mpr ⟨tg,eq⟩)
    have full := natDegree_map_eq_of_resultant_derivative_padded_ne_zero (graphEval (label γ)) f le_rfl safe
    have separable := separable_map_of_resultant_derivative_padded_ne_zero (graphEval (label γ)) f le_rfl pos safe
    have root : (f.map (graphEval (label γ))).eval (atX (s γ))=0 := by rw [eval_map]; exact roots γ tg
    have eq := calls (label γ)
    have smap : ((specialize P (z γ)).map incl).natDegree=(specialize P (z γ)).natDegree :=
      natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial L) FX) _
    refine ⟨?_,?_,?_⟩
    · rw [← smap,eq,natDegree_C_mul dnon,full,degree]
    · rw [eq]; exact separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr dnon))
    · apply (IsFractionRing.injective (Polynomial L) FX)
      rw [← Polynomial.eval_map_apply,eq,map_zero,eval_mul,eval_C]
      exact mul_eq_zero.mpr (Or.inr root)
  have sub : S⊆T := sdiff_subset
  have wordS : Word agreement wordDegree w s S :=
    ⟨words.distinct.mono sub,fun γ hγ=>words.degree γ (sub hγ),fun γ hγ=>words.hits γ (sub hγ)⟩
  have ord : P.natDegree≤n := degree.trans_le (le_max_right _ _)
  have nsmall : n<74 := max_lt (by decide) small
  have counted := Research6969.FarSummitFactorPrice.price wordS z lift_inj P pn n v (le_max_left _ _) nsmall ord seed marks
  have eq : S.card+B.card=T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have axisSum : v≤(p+1)*axisCap e := by
    unfold v
    exact (Nat.add_le_add (axis' 0) (Nat.mul_le_mul_left p (axis' 1))).trans_eq (by ring)
  rw [←eq]
  calc
    _ ≤ rate n*v+(n-1)*e+(2*e-1)*v := Nat.add_le_add (by simpa only [degree] using counted) bad
    _ = (rate n+(2*e-1))*v+(n-1)*e := by rw [Nat.add_mul]; ring
    _ ≤ _ := (Nat.add_le_add_right (Nat.mul_le_mul_left _ axisSum) _).trans
      (by simpa only [Nat.mul_assoc] using price)
end
end Research7000.FarSummitRetained
end Z6969Source2533
section Z6969Source2534
set_option autoImplicit true
section Merged_R6960RescueGeometryTariffs
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial ProximityPrize.Benchmark
open P1 (K I node p)
open K1_14 (Shape FX Seeds)
open K1_14_2 (ODE fixedAt RootSeedSection SeedField)
open K1_14_2_2 (ODECaps)
open K1_14_2_4 (taylorPower ordinateBound)
open P1_7_3 (persistentNodes hits_persistent section_bounds regular_chart persistent_taylor)
open P1_7_4 (ODEGuard)
open P1_7_4_3 (mix mix_eq cast_mixed short_cut)
open K1_13 (Geom Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_2_5 (clear_equation factor_cover)
open K1_14_3_6 (power totalCap topCap)
open scoped Classical BigOperators
private abbrev agreement : ℕ := 178305
private abbrev blockLength : ℕ := 262144
abbrev endpointDegree : ℕ := 142389
structure FixedWord (w : I → K) (U : Finset K) (s : K → (Polynomial K)) (d : ℕ) : Prop where
  distinct : Set.InjOn s (U : Set K)
  degree : ∀ γ ∈ U, (s γ).natDegree ≤ d
  hits : ∀ γ ∈ U, ∃ B : Finset I, agreement ≤ B.card ∧ ∀ i ∈ B, (s γ).eval (node i) = w i
theorem persistent_card_le {w U s d} (hw : FixedWord w U s d) (hU : 1 < U.card) :
    (persistentNodes w U s).card ≤ d := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hU
  let P := s a - s b
  have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (hw.distinct ha hb eq)
  refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective P hp _ ?_).trans
    ((natDegree_sub_le _ _).trans (max_le (hw.degree a ha) (hw.degree b hb)))
  intro i hi
  change ((s a) - (s b)).eval (node i) = 0
  rw [Polynomial.eval_sub, hits_persistent ha hi, hits_persistent hb hi, sub_self]
theorem section_incidence {w U s d} (hw : FixedWord w U s d) (D : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ U, (s γ).eval (node i) ≠ w i) →
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤ D) :
    (agreement - (persistentNodes w U s).card) * U.card ≤
      (blockLength - (persistentNodes w U s).card) * D := by
  classical
  let sites := persistentNodes w U s
  let nodes : Finset I := univ \ sites
  let hits (γ : K) := nodes.filter fun i => (s γ).eval (node i) = w i
  let occ (i : I) := U.filter fun γ => (s γ).eval (node i) = w i
  have hhit (γ : K) (hγ : γ ∈ U) : agreement - sites.card ≤ (hits γ).card := by
    obtain ⟨B, hB, hvals⟩ := hw.hits γ hγ
    let good : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
    have hgood : agreement ≤ good.card :=
      hB.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hvals i hi⟩)
    have hZG : sites ⊆ good := fun i hi => mem_filter.mpr ⟨mem_univ _, hits_persistent hγ hi⟩
    have heq : hits γ = good \ sites := by
      ext i
      simp only [hits, nodes, good, mem_filter, mem_sdiff, mem_univ, true_and]
      exact and_comm
    rw [heq, card_sdiff_of_subset hZG]
    exact Nat.sub_le_sub_right hgood _
  have hnodes : nodes.card = blockLength - sites.card := by
    rw [card_sdiff_of_subset (subset_univ sites), card_univ, IRSProfile.card_index]
  calc
    _ = ∑ γ ∈ U, (agreement - sites.card) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ γ ∈ U, (hits γ).card := sum_le_sum hhit
    _ = ∑ i ∈ nodes, (occ i).card := by simp only [hits, occ, card_filter]; rw [sum_comm]
    _ ≤ ∑ _i ∈ nodes, D := by
      apply sum_le_sum
      intro i hi
      apply hsection i
      by_contra! h
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ = _ := by rw [sum_const, smul_eq_mul, hnodes]
private def rho (s : ℕ) : ℚ :=
  ((blockLength - s : ℕ) : ℚ) / ((agreement - s : ℕ) : ℚ)
abbrev density : ℚ := (blockLength : ℚ) / agreement
private theorem weights {s d : ℕ} (hs : s ≤ d) (hd : d < agreement)
    (haux : rho d ≤ density * d) :
    rho s ≤ rho d ∧ rho s * (max 1 (d-s) : ℕ) ≤ density * d := by
  have hAN : agreement ≤ blockLength := by decide
  have hsA := hs.trans_lt hd
  have hdN := hd.le.trans hAN
  have hsN := hs.trans hdN
  have hAs : (0 : ℚ) < (agreement : ℚ) - s := sub_pos.mpr (by exact_mod_cast hsA)
  have hAd : (0 : ℚ) < (agreement : ℚ) - d := sub_pos.mpr (by exact_mod_cast hd)
  have hmain : rho s ≤ rho d := by
    unfold rho
    rw [Nat.cast_sub hsN, Nat.cast_sub hsA.le, Nat.cast_sub hdN, Nat.cast_sub hd.le]
    apply (div_le_div_iff₀ hAs hAd).mpr
    have h := mul_nonneg (sub_nonneg.mpr (show (s : ℚ) ≤ d by exact_mod_cast hs))
      (sub_nonneg.mpr (show (agreement : ℚ) ≤ blockLength by exact_mod_cast hAN))
    nlinarith only [h]
  refine ⟨hmain, ?_⟩
  by_cases heq : s = d
  · subst s
    simpa using haux
  have hpos : 1 ≤ d - s := by omega
  rw [max_eq_right hpos]
  have hden : (0 : ℚ) < (agreement : ℚ) := by exact_mod_cast (by decide : 0 < agreement)
  have hfrac : ((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ) ≤ (d : ℚ) / agreement := by
    rw [Nat.cast_sub hs, Nat.cast_sub hsA.le]
    apply (div_le_div_iff₀ hAs hden).mpr
    have h := mul_nonneg (Nat.cast_nonneg s : (0 : ℚ) ≤ s) hAd.le
    nlinarith only [h]
  calc
    _ = ((blockLength-s : ℕ) : ℚ) * (((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ)) := by
      unfold rho
      ring
    _ ≤ (blockLength : ℚ) * ((d : ℚ) / agreement) :=
      mul_le_mul (by exact_mod_cast Nat.sub_le blockLength s) hfrac (by positivity) (by positivity)
    _ = density * d := by ring
private theorem rho_at_endpoint {d : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 142389) :
    rho d ≤ density * d := by
  have hdA : d < agreement := hh.trans_lt (by decide)
  have hdN : d ≤ blockLength := hh.trans (by decide)
  have hrho : rho d ≤ 17 := by
    unfold rho
    have hp : (0 : ℚ) < ((agreement - d : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hdA
    apply (div_le_iff₀ hp).mpr
    rw [Nat.cast_sub hdN, Nat.cast_sub hdA.le]
    change (262144 : ℚ) - d ≤ 17 * ((178305 : ℚ) - d)
    have hQ : (d : ℚ) ≤ 142389 := by exact_mod_cast hh
    linarith only [hQ]
  have hDensity : 1 ≤ density := by
    apply (le_div_iff₀ (show (0 : ℚ) < (agreement : ℚ) by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (by decide : agreement ≤ blockLength)
  exact hrho.trans (calc
    (17 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 17 ≤ d by omega)
    _ = 1 * (d : ℚ) := (one_mul _).symm
    _ ≤ density * d := mul_le_mul_of_nonneg_right hDensity (Nat.cast_nonneg _))
private theorem taylorPower_cast {g : ℕ} (hg : 0 < g) :
    (taylorPower g : ℚ) = 2 * (g : ℚ) - 1 := by
  unfold taylorPower
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl
private theorem regular_count {n g H d : ℕ} {U : Finset K} {s : K → Polynomial K} {w}
    (A : K1_14_2_4.RegularChart U s g H n) (hw : FixedWord w U s d)
    (hg : 0 < g) (hl : 131071 ≤ d) (hh : d ≤ 142389) :
    (U.card : ℚ) ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * H + 1 := by
  have hbound : 0 ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * (H : ℚ) := by
    unfold rho
    positivity
  by_cases hc : U.card ≤ 1
  · have h : (U.card : ℚ) ≤ 1 := by exact_mod_cast hc
    linarith only [h, hbound]
  let sites := persistentNodes w U s
  let t := max 1 (d-sites.card)
  have hd : d < agreement := hh.trans_lt (by decide)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : 0 < t := (by decide : 0 < 1).trans_le (le_max_left _ _)
  have htp : t < p := (max_le (by omega : 1 ≤ d) (Nat.sub_le _ _)).trans_lt
    (hh.trans_lt (by decide))
  have hdt : d ≤ sites.card + t := by
    have h := le_max_right 1 (d-sites.card)
    omega
  obtain ⟨C, hreconstruct⟩ := persistent_taylor sites w hdt htp hg A.equation A.equation_degree
  let D := taylorPower t * (g * H) + ordinateBound t g * H
  have hsection := section_bounds (w := w) A ht hw.distinct C fun γ hγ =>
    hreconstruct _ _ (hw.degree γ hγ) (fun _ hi => hits_persistent hγ hi) (A.root γ hγ) (A.simple γ hγ)
  have hinc : ((agreement - sites.card : ℕ) : ℚ) * U.card ≤ ((blockLength - sites.card : ℕ) : ℚ) * D := by
    exact_mod_cast section_incidence hw D hsection
  have hden : (0 : ℚ) < ((agreement - sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hcard : (U.card : ℚ) ≤ rho sites.card * (D : ℚ) := by
    rw [rho, div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).mpr
    calc
      _ = ((agreement - sites.card : ℕ) : ℚ) * U.card := mul_comm _ _
      _ ≤ _ := hinc
  obtain ⟨hρ, hρt⟩ := weights hs hd (rho_at_endpoint hl hh)
  have hρb : rho sites.card * (taylorPower t : ℚ) ≤ 2 * density * d := by
    have hb : (taylorPower t : ℚ) ≤ 2 * (t : ℚ) := by
      exact_mod_cast (Nat.sub_le (2*t) 1 : taylorPower t ≤ 2*t)
    have hρ0 : 0 ≤ rho sites.card := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h := mul_le_mul_of_nonneg_left hb hρ0
    nlinarith only [h, hρt]
  have hsum : g + (g - 1) = taylorPower g := by unfold taylorPower; omega
  have hD : D = (taylorPower t * taylorPower g + 1) * H := by
    rw [← hsum]
    dsimp [D, ordinateBound]
    ring
  refine hcard.trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  calc
    _ = (rho sites.card * (taylorPower t : ℚ) * (taylorPower g : ℚ) + rho sites.card) * H := by
      rw [hD]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hρb (Nat.cast_nonneg _)) hρ) (Nat.cast_nonneg _)
theorem fixed_word {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.E.natDegree≤11318) {T : Finset K} (hT : T⊆Γ) :
    FixedWord M.word T F.scalar endpointDegree where
  distinct := F.distinct.mono hT
  degree := by
    intro γ hγ
    rcases (F.mark γ (hT hγ)).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ)≤131071+M.overhead at bound
      unfold P1.ModelAt.overhead at bound
      change (F.scalar γ).natDegree≤142389
      omega
  hits := by
    intro γ hγ
    let A := F.mark γ (hT hγ)
    exact ⟨A.bad.support,A.bad.agreement,A.scalar_hits⟩
def curveUnit (g : ℕ) : ℚ :=
  (2*(g : ℚ)-1)*(1+2*density*endpointDegree)+rho endpointDegree
def CurveTariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) : Prop :=
  ∀ T⊆Γ,∀ J g H,0<g → g≤80 →
    K1_14_2.SmallRootCurve J g H →
    Module.finrank SeedField (RootSeedSection J)<p →
    (∀ γ∈T,K1_14_2.OnRoot J (M.label γ) (F.scalar γ)) →
    (T.card : ℚ)≤curveUnit g*H+g
theorem curve_tariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.E.natDegree≤11318) : CurveTariff F := by
  intro T hT J g H hg hgLimit hcurve _ hmarks
  obtain ⟨U,hU,hexc,n,⟨A⟩⟩ := regular_chart T M.label F.scalar J g H hg
    (hgLimit.trans_lt (by decide)) hcurve (label_injective M).injOn hmarks
  have hregular := regular_count A (fixed_word F hi (hU.trans hT)) hg (by decide) (by decide)
  have hgQ : (1 : ℚ)≤g := by exact_mod_cast hg
  have hexcQ : ((T \ U).card : ℚ)≤(taylorPower g : ℚ)*H := by exact_mod_cast hexc
  calc
    (T.card : ℚ) = ((T \ U).card : ℚ)+(U.card : ℚ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card hU).symm
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+1) :=
      add_le_add hexcQ hregular
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+g) :=
      add_le_add le_rfl (add_le_add le_rfl hgQ)
    _ = curveUnit g*H+g := by rw [taylorPower_cast hg]; unfold curveUnit; ring
theorem section_bound {w : I → K} {T : Finset K} {s : K → (Polynomial K)} {d a v : ℕ}
    (hw : FixedWord w T s d) (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) (ha : 0 < a) (hv : 0 < v)
    (i : I) (hmiss : ∃ γ ∈ T, (s γ).eval (node i) ≠ w i)
    (cut : MvPolynomial (Fin 2) CenterField)
    (hcut : cut ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 a v)
    (heval : ∀ γ ∈ T, MvPolynomial.aeval (marked (extend (s γ))) cut = 0 ↔
      (s γ).eval (node i) = w i) :
    (T.filter fun γ => (s γ).eval (node i) = w i).card ≤
      MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) a v := by
  classical
  let x (γ : K) := marked (extend (s γ))
  have hx : Set.InjOn x (T : Set K) := fun _ ha _ hb heq =>
    hw.distinct ha hb (Polynomial.map_injective _ embed.injective (marked_injective heq))
  have hroot (γ : K) (hγ : γ ∈ T) : MvPolynomial.aeval (x γ) (plane f) = 0 := by
    dsimp only [x]
    rw [aeval_plane, (hreg γ hγ).1, map_zero]
  have hproper : cut ∉ Ideal.span {plane f} := by
    obtain ⟨η, hη, hbad⟩ := hmiss
    intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    exact hbad ((heval η hη).mp (by rw [hq, map_mul, hroot η hη, zero_mul]))
  let hits := T.filter fun γ => (s γ).eval (node i) = w i
  have hplane : plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (f.degreeOf 1) := by
    intro m hm
    have hm' := MvPolynomial.support_map_subset toCenter f hm
    exact ⟨MvPolynomial.le_totalDegree hm', MvPolynomial.monomial_le_degreeOf 1 hm'⟩
  have hc := capped_cut_card ha hv (plane_ne_zero hf.ne_zero) (plane_prime hf hfpos)
    hplane hcut hproper (hits.image x) (by
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hγT, hγi⟩ := Finset.mem_filter.mp hγ
      exact ⟨hroot γ hγT, (heval γ hγT).mpr hγi⟩)
  rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hc
theorem fixed_bound {w T s d B J} (hw : FixedWord w T s d) (guard : ODEGuard B J)
    (G : ODE) (hG : ODECaps G B J) (hroot : ∀ γ ∈ T, fixedAt G (s γ) = 0)
    (a v : ℚ) (hv : 0 ≤ v) (hva : v ≤ a)
    (count : ∀ U ⊆ T, ∀ f : Row 2, Irreducible f → 0 < f.degreeOf 1 →
      f.totalDegree ≤ B → f.degreeOf 1 ≤ J →
      (∀ γ ∈ U, RegularAt 1 f (extend (s γ))) →
      (U.card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1) :
    (T.card : ℚ) ≤ mix B J a v + (B^2 : ℕ) := by
  classical
  obtain ⟨q, hq, hb, hj, hsolve⟩ := clear_equation G hG.1 hG.2.1 hG.2.2
  obtain ⟨A, R, hA, hAb, hAj, hR, hRd, hcover⟩ :=
    factor_cover q hq guard.bmin guard.small hb hj
  let ordinary := T.filter fun γ => R.eval (extend (s γ)) = 0
  let reg (g : Row 2) := T.filter fun γ => RegularAt 1 g (extend (s γ))
  have hord : ordinary.card ≤ B * (B - 1) := by
    let v (γ : K) := extend (s γ)
    have hinj : Set.InjOn v (ordinary : Set K) := fun _ ha _ hb he =>
      hw.distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective he)
    have hcard : (ordinary.image v).card ≤ R.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      exact (Polynomial.mem_roots hR).mpr (Finset.mem_filter.mp hγ).2
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact hcard.trans hRd
  have htotal : T.card ≤ ordinary.card + ∑ g ∈ A, (reg g).card := by
    have hsub : T ⊆ ordinary ∪ A.biUnion reg := by
      intro γ hγ
      rcases hcover _ (hsolve _ (hroot γ hγ)) with hr | ⟨g, ha, hr⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨g, ha, Finset.mem_filter.mpr ⟨hγ, hr⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hnum : A.card ≤ B := by
    calc
      A.card = ∑ _ ∈ A, 1 := by simp
      _ ≤ ∑ g ∈ A, g.totalDegree := Finset.sum_le_sum fun g hg =>
        (hA g hg).2.trans_le (g.degreeOf_le_totalDegree 1)
      _ ≤ B := hAb
  have hlocal (f : Row 2) (hf : f ∈ A) :
      ((reg f).card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1 :=
    count (reg f) (Finset.filter_subset _ _) f (hA f hf).1 (hA f hf).2
      ((Finset.single_le_sum (fun g _ => Nat.zero_le g.totalDegree) hf).trans hAb)
      ((Finset.single_le_sum (fun g _ => Nat.zero_le (g.degreeOf 1)) hf).trans hAj)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hreg : (∑ g ∈ A, ((reg g).card : ℚ)) ≤ mix B J a v + B := by
    refine (Finset.sum_le_sum hlocal).trans ?_
    simp only [mix_eq (MvPolynomial.degreeOf_le_totalDegree _ _), mix_eq guard.jb,
      Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbt : (∑ g ∈ A, (g.totalDegree : ℚ)) ≤ B := by exact_mod_cast hAb
    have hjt : (∑ g ∈ A, (g.degreeOf 1 : ℚ)) ≤ J := by exact_mod_cast hAj
    have hnr : (A.card : ℚ) ≤ B := by exact_mod_cast hnum
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hbt hv)
      (mul_le_mul_of_nonneg_right hjt (sub_nonneg.mpr hva))) hnr
  have hbox : B * (B-1) + B = B^2 := by
    calc
      _ = B * ((B-1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans guard.bmin), pow_two]
  have hs : (T.card : ℚ) ≤ ordinary.card + ∑ g ∈ A, ((reg g).card : ℚ) := by exact_mod_cast htotal
  have ho : (ordinary.card : ℚ) ≤ (B * (B-1) : ℕ) := by exact_mod_cast hord
  have hboxQ : (↑(B * (B-1) : ℕ) : ℚ) + B = (B^2 : ℕ) := by exact_mod_cast hbox
  linarith only [hs,ho,hreg,hboxQ]
private theorem word_subset {w T s d} (hw : FixedWord w T s d) {U : Finset K}
    (hU : U ⊆ T) : FixedWord w U s d :=
  ⟨hw.distinct.mono hU, fun γ hγ => hw.degree γ (hU hγ), fun γ hγ => hw.hits γ (hU hγ)⟩
def siteRatio (m : ℕ) : ℚ :=
  ((blockLength - m : ℕ) : ℚ) / ((agreement - m : ℕ) : ℚ)
def persistentTotal (d B : ℕ) : ℚ := siteRatio d + 2 * density * d * (B-1 : ℕ)
def persistentTop (d B J : ℕ) : ℚ :=
  min (persistentTotal d B) (density * d * (2*J-1 : ℕ))
private theorem persistentTotal_nonneg (d B : ℕ) : 0 ≤ persistentTotal d B := by
  unfold persistentTotal siteRatio
  positivity
private theorem caps_weighted {d m B J : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 142389)
    (hm : m ≤ d) (hJ : 0 < J) :
    let t := max 1 (d-m)
    siteRatio m * totalCap t B ≤ persistentTotal d B ∧
      siteRatio m * topCap t B J ≤ persistentTop d B J := by
  let t := max 1 (d-m)
  have hd : d < agreement := hh.trans_lt (by decide)
  obtain ⟨hMu, hLambda⟩ := weights hm hd (rho_at_endpoint hl hh)
  change siteRatio m ≤ siteRatio d at hMu
  change siteRatio m * t ≤ density * d at hLambda
  have hRatio : 0 ≤ siteRatio m := by unfold siteRatio; positivity
  have hp : (power t : ℚ) ≤ 2 * (t : ℚ) := by
    exact_mod_cast (Nat.sub_le (2 * t) 3)
  have hpow : siteRatio m * power t ≤ 2 * (density * d) := by
    have h := mul_le_mul_of_nonneg_left hp hRatio
    linarith only [h,hLambda]
  have htot : siteRatio m * totalCap t B ≤ persistentTotal d B := by
    unfold totalCap persistentTotal
    push_cast
    rw [mul_add, mul_one, ← mul_assoc, show 2 * density * (d : ℚ) = 2 * (density * d) from
      mul_assoc _ _ _]
    exact add_le_add hMu (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  refine ⟨htot, ?_⟩
  unfold persistentTop
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show topCap t B J ≤ totalCap t B from min_le_left _ _)) hRatio).trans htot
  · have hcap : topCap t B J ≤ t * (2*J-1) := by
      apply (min_le_right _ _).trans
      rw [show 2*J-1 = 2*(J-1)+1 by omega, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (Nat.sub_le (2*t) 3)).trans_eq (by ring)) _
    calc
      _ ≤ siteRatio m * ((t * (2*J-1) : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcap) hRatio
      _ = (siteRatio m * t) * (2*J-1 : ℕ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLambda (Nat.cast_nonneg _)
private theorem persistent_regular {w T s d B J} (hw : FixedWord w T s d)
    (hl : 131071 ≤ d) (hh : d ≤ 142389) (hJ : 0 < J)
    (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hb : f.totalDegree ≤ B) (hj : f.degreeOf 1 ≤ J)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) :
    (T.card : ℚ) ≤
      mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) + 1 := by
  have hpos : 0 ≤ mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) := by
    have ha : 0 ≤ persistentTotal d B := persistentTotal_nonneg d B
    have hv : 0 ≤ persistentTop d B J := le_min ha (by positivity)
    unfold mix
    positivity
  by_cases hsmall : T.card ≤ 1
  · exact (show (T.card : ℚ) ≤ 1 from by exact_mod_cast hsmall).trans (by linarith only [hpos])
  let sites := persistentNodes w T s
  let t := max 1 (d-sites.card)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : t ≤ d := max_le (by omega) (Nat.sub_le _ _)
  have htpos : 0 < t := (Nat.le_max_left _ _)
  have hsum : d ≤ sites.card + t := by
    have h := Nat.le_max_right 1 (d-sites.card)
    omega
  have hd : d < agreement := hh.trans_lt (by decide)
  have hdp := hd.trans (by decide : agreement < p)
  have ha : 0 < totalCap t B := by simp [totalCap]
  have hv : 0 < topCap t B J := lt_min ha ((Nat.le_add_left _ _).trans' htpos)
  let D := MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) (totalCap t B) (topCap t B J)
  have hcount := section_incidence hw D (fun i hi => by
    obtain ⟨cut, hc, he⟩ := short_cut f hdp ht hJ hb hj sites hsum w i
    exact section_bound hw f hf hfpos hreg ha hv i hi cut hc
      (fun γ hγ => he _ (hw.degree γ hγ) (hreg γ hγ) (fun _ hj => hits_persistent hγ hj)))
  have hgap : (0 : ℚ) < ((agreement-sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hratio : (T.card : ℚ) ≤ siteRatio sites.card * D := by
    unfold siteRatio
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hgap).mpr
    rw [mul_comm (T.card : ℚ)]
    exact_mod_cast hcount
  have hvle : topCap t B J ≤ totalCap t B := min_le_left _ _
  dsimp only [D] at hratio
  rw [cast_mixed (f.degreeOf_le_totalDegree 1) hvle] at hratio
  obtain ⟨hcapA, hcapV⟩ := caps_weighted (B := B) hl hh hs hJ
  refine hratio.trans ?_
  unfold mix
  calc
    _ = (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * (siteRatio sites.card * topCap t B J) +
        f.degreeOf 1 * (siteRatio sites.card * totalCap t B) := by ring
    _ ≤ (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * persistentTop d B J +
        f.degreeOf 1 * persistentTotal d B :=
      add_le_add (mul_le_mul_of_nonneg_left hcapV (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hcapA (Nat.cast_nonneg _))
    _ ≤ _ := le_add_of_nonneg_right (by decide)
def fixedFee (B J : ℕ) : ℕ :=
  (mix B J (persistentTotal endpointDegree B) (persistentTop endpointDegree B J)).ceil.toNat+B^2
theorem fixed_count {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.E.natDegree≤11318) {B J : ℕ} (guard : ODEGuard B J)
    (G : ODE) (caps : ODECaps G B J) {T : Finset K} (hT : T⊆Γ)
    (roots : ∀ γ∈T,fixedAt G (F.scalar γ)=0) :
    T.card≤fixedFee B J := by
  have hw := fixed_word F hi hT
  let a := persistentTotal endpointDegree B
  let v := persistentTop endpointDegree B J
  have ha : 0≤a := persistentTotal_nonneg _ _
  have hv : 0≤v := le_min ha (by positivity)
  have h := fixed_bound hw guard G caps roots a v hv (min_le_left _ _)
    (fun U hU=>persistent_regular (word_subset hw hU) (by decide) (by decide) guard.jpos)
  let r := mix B J a v
  have hceil : r≤(r.ceil.toNat : ℕ) := by
    have hs : (r.ceil : ℚ)≤(r.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat r.ceil
    exact Rat.le_ceil.trans hs
  change T.card≤r.ceil.toNat+B^2
  have bound : (T.card : ℚ)≤(r.ceil.toNat : ℚ)+(B^2 : ℕ) :=
    h.trans (add_le_add hceil le_rfl)
  exact_mod_cast bound
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryTariffs
section Merged_R6960RescueGeometryRates
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Seeds graphEval)
open K1_14_2 (Ambient OnJet SeedField RootSeedSection)
open K1_14_2_2 (CutCover CurveGeometry)
open K1_14_2_3 (SeedSlice seedImage rootImage constantCoefficients DefinedOverConstants seedLength yLength)
open K1_14_2_3 (on_root on_seed moving_graph_count seed_graph_count equal_image_degree union_card_le)
open scoped Classical BigOperators
structure RateOK (a h : ℚ) : Prop where
  degree : ((p+1 : ℕ) : ℚ)/81≤a
  height : 0≤h
  interpolation : ∀ g : ℕ,0<g → g≤80 →
    max 0 (1-a*g/((p+1 : ℕ) : ℚ))*curveUnit g≤h
def curveMarks {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) (C : CutCover) : Finset K :=
  C.curves.biUnion (fun J=>Γ.filter (OnMark F J))
theorem mem_curveMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {C : CutCover} {J : Ideal Ambient} {γ : K} (mark : γ∈Γ)
    (curve : J∈C.curves) (on : OnMark F J γ) : γ∈curveMarks F C :=
  mem_biUnion.mpr ⟨J,curve,mem_filter.mpr ⟨mark,on⟩⟩
private theorem projected_curve : K1_14_2_3.c2 :=
  K1_14_2_3_2.of_children K1_14_2_3_2_1.proof K1_14_2_3_2_2.proof
private theorem seed_slice {I : Ideal Ambient} (h : CurveGeometry I) : SeedSlice I :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
private theorem mark_graph {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : seedImage I = Ideal.span {C}) :
    ∀ z ∈ (Γ.filter (OnMark F I)).image M.label, graphEval z C = 0 := by
  intro z hz
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
  apply on_seed (Finset.mem_filter.mp hγ).2
  rw [hC]
  exact Ideal.mem_span_singleton_self C
private theorem translated_card {u del} (M : Model u del) (T : Finset K) :
    (T.image M.label).card = T.card :=
  Finset.card_image_of_injective _ (fun _ _ hab => sub_left_inj.mp hab)
private theorem direct_count {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : C ≠ 0) (hI : seedImage I = Ideal.span {C})
    (hp : C.totalDegree < p) :
    (Γ.filter (OnMark F I)).card ≤ (p+1)*C.totalDegree := by
  have h := seed_graph_count C hC hp ((Γ.filter (OnMark F I)).image M.label) (mark_graph F hI)
  rwa [translated_card] at h
private theorem interpolate (g : ℕ) (a h d H T : ℚ) (hg : 0 < g)
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hu : RateOK a h)
    (direct : T ≤ ((p+1 : ℕ) : ℚ)*d)
    (tariff : g ≤ 80 → T ≤ curveUnit g * H + g) :
    T ≤ a*(d*g) + h*H + g := by
  let q : ℚ := (p+1 : ℕ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.succ_pos p)
  have ha : 0 ≤ a := (show 0 ≤ q/81 by positivity).trans hu.degree
  by_cases large : q ≤ a*g
  · calc
      T ≤ q*d := direct
      _ ≤ (a*g)*d := mul_le_mul_of_nonneg_right large hd
      _ = a*(d*g) := by ring
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        have hgq : (0 : ℚ) ≤ g := Nat.cast_nonneg _
        linarith
  · have hgsmall : g ≤ 80 := by
      by_contra! h
      have hgQ : (81 : ℚ) ≤ g := by exact_mod_cast Nat.succ_le_of_lt h
      have he : q/81*81 = q := by ring
      apply large
      rw [← he]
      exact mul_le_mul hu.degree hgQ (by norm_num) ha
    let θ := a*g/q
    have hθ : 0 ≤ θ := div_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) hq.le
    have hc : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa using (le_of_lt (lt_of_not_ge large))))
    have hh : (1-θ)*curveUnit g ≤ h := by
      have hf := hu.interpolation g hg hgsmall
      rw [max_eq_right hc] at hf
      exact hf
    calc
      T = θ*T+(1-θ)*T := by ring
      _ ≤ θ*(q*d)+(1-θ)*(curveUnit g*H+g) :=
        add_le_add (mul_le_mul_of_nonneg_left direct hθ)
          (mul_le_mul_of_nonneg_left (tariff hgsmall) hc)
      _ = a*(d*g)+((1-θ)*curveUnit g)*H+(1-θ)*g := by
        dsimp only [θ]
        field_simp [hq.ne']; ring
      _ ≤ _ := by
        have hlast : (1-θ)*(g : ℚ) ≤ g := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (sub_le_self 1 hθ) (Nat.cast_nonneg (α := ℚ) g)
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hH)) hlast
private theorem rated_component {u del} {M : Model u del} {Γ} (F : Family M Γ)
    (tariff : CurveTariff F) {a h globalCap localCap : ℚ} (hu : RateOK a h)
    (hmin : min globalCap localCap ≤ a) {I : Ideal Ambient} (geom : CurveGeometry I)
    (hglobal : (seedLength I : ℚ) ≤ globalCap) (hlocal : (seedLength I : ℚ) ≤ localCap)
    (hp : seedLength I < p) :
    ((Γ.filter (OnMark F I)).card : ℚ) ≤
      a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
  let T := Γ.filter (OnMark F I)
  let D := seedLength I
  let H := yLength I
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  have hH : (0 : ℚ) ≤ H := Nat.cast_nonneg _
  have ha : 0 ≤ a := (show (0 : ℚ) ≤ ((p+1 : ℕ) : ℚ)/81 by positivity).trans hu.degree
  obtain ⟨f, hf, he, hpos, hd⟩ := K1_14_2_3_1.proof I (seed_slice geom)
  have hdq : (f.totalDegree : ℚ) ≤ D := by exact_mod_cast hd
  by_cases hconst : DefinedOverConstants (seedImage I)
  · obtain ⟨Q, hQ, heQ⟩ := hconst
    have hdeg : f.totalDegree = Q.totalDegree := equal_image_degree f hf.ne_zero Q (he.symm.trans heQ)
    obtain ⟨g, hg, hroot, hgD⟩ := projected_curve I Q (seed_slice geom) geom.2.2.2.2 hQ heQ
    have hgcap : g ≤ D := (Nat.le_mul_of_pos_left g (hdeg ▸ hpos)).trans hgD
    have hp' : Module.finrank SeedField (RootSeedSection (rootImage I)) < p := by
      obtain ⟨_, Q', hQ', hQ'proj, _, hlen, _, _⟩ := hroot
      have heQ' : seedImage I = Ideal.span {MvPolynomial.map constantCoefficients Q'} := hQ'proj
      have hdeg' := equal_image_degree f hf.ne_zero Q' (he.symm.trans heQ')
      rw [hlen, ← hdeg', hdeg]
      exact hgD.trans_lt hp
    have hdir : (T.card : ℚ) ≤ ((p+1 : ℕ) : ℚ)*(Q.totalDegree : ℚ) := by
      have hcount := direct_count F hf.ne_zero he (hd.trans_lt hp)
      rw [hdeg] at hcount
      exact_mod_cast hcount
    have htar (hgi : g ≤ 80) : (T.card : ℚ) ≤ curveUnit g * H + g :=
      tariff T (Finset.filter_subset _ _) (rootImage I) g H hg hgi hroot hp'
        (fun _ hz => on_root (Finset.mem_filter.mp hz).2)
    have hfirst := interpolate g a h Q.totalDegree H T.card hg hH
      (Nat.cast_nonneg _) hu hdir htar
    have hgDq : (Q.totalDegree : ℚ)*g ≤ D := by exact_mod_cast hgD
    have hgcapq : (g : ℚ) ≤ D := by exact_mod_cast hgcap
    exact hfirst.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgDq ha) le_rfl)
      hgcapq)
  · have hmov := moving_graph_count p f hf (he ▸ hconst)
      (T.image M.label) (mark_graph F he)
    rw [translated_card] at hmov
    have hcard : (T.card : ℚ) ≤ (f.totalDegree : ℚ)^2 := by exact_mod_cast hmov
    have hd0 : (0 : ℚ) ≤ f.totalDegree := Nat.cast_nonneg _
    have har : (f.totalDegree : ℚ) ≤ a :=
      (le_min (hdq.trans hglobal) (hdq.trans hlocal)).trans hmin
    calc
      _ ≤ (f.totalDegree : ℚ)^2 := hcard
      _ ≤ a*D := by rw [pow_two]; exact mul_le_mul har hdq hd0 ha
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        linarith
theorem rated_curve_count {u del} {M : Model u del} {Γ}
    (F : Family M Γ) (tariff : CurveTariff F)
    {a h globalCap : ℚ} (hu : RateOK a h) (C : CutCover)
    (hglobal : (C.cost 0 : ℚ) ≤ globalCap)
    (hdegree : min globalCap (C.cost 0 : ℚ) ≤ a) (hp : C.cost 0 < p) :
    ((curveMarks F C).card : ℚ) ≤ a*(C.cost 0 : ℚ)+h*(C.cost 1 : ℚ)+C.cost 0 := by
  have hsum : ∑ I ∈ C.curves, seedLength I = C.cost 0 := rfl
  have hsumH : ∑ I ∈ C.curves, yLength I = C.cost 1 := rfl
  have hcount (I : Ideal Ambient) (hI : I ∈ C.curves) :
      ((Γ.filter (OnMark F I)).card : ℚ) ≤
        a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
    have hn : seedLength I ≤ C.cost 0 := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hI
    have hq : (seedLength I : ℚ) ≤ (C.cost 0 : ℚ) := by exact_mod_cast hn
    exact rated_component F tariff hu hdegree (C.geometric I hI) (hq.trans hglobal) hq (hn.trans_lt hp)
  calc
    _ ≤ ∑ I ∈ C.curves, ((Γ.filter (OnMark F I)).card : ℚ) := union_card_le _ _
    _ ≤ ∑ I ∈ C.curves, (a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I) :=
      Finset.sum_le_sum hcount
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum, hsumH]
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryRates
end Z6969Source2534
section Z7000FarGeo0
set_option autoImplicit true
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitRescueGeometry
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open scoped Classical BigOperators
def degreeRates : List (List ℕ) :=
  [[86967573, 85874933, 75835430, 86604738, 93487988, 99823668, 40261069, 39958295, 56030396, 55337786, 105041654, 170456376, 99016697, 115173257, 128387595, 115173257, 152037587], [94698021, 96459448, 82762883, 94698021, 93857839, 103936848, 41953415, 37166232, 50904493, 51504245, 93926109, 154330624, 115173257, 135587029, 150708626, 118956263, 170456376], [69138485, 68052075, 63949645, 61759589, 58375502, 58375502, 52610022, 42473728, 65656972, 80403986, 89721957, 76246004, 133679236, 116327109, 103537126, 128423899, 162169553], [60028961, 59864688, 61254222, 61345900, 58375502, 62805786, 58375502, 58350051, 57508443, 69859204, 70072466, 76812623, 202924226, 170456376, 202924226, 146945168, 192954028]]
def heightRates : List (List ℕ) :=
  [[4913147, 4982926, 5671655, 4936319, 4559517, 4261231, 10869207, 10954345, 7751317, 7847073, 4033278, 2394885, 4297860, 3655013, 3257729, 3655013, 2724242], [4493892, 4413938, 5181670, 4493892, 4539459, 4074526, 10421569, 11792884, 8553712, 8452242, 4535756, 2683239, 3655013, 3083128, 2748006, 3541279, 2394885], [6240707, 6346593, 6767004, 7008429, 7427364, 7427364, 8265159, 10291583, 6580030, 5332315, 4763765, 5641159, 3128114, 3620323, 4092670, 3256638, 2543066], [7222673, 7243009, 7070991, 7059642, 7427364, 6893100, 7427364, 7430880, 7547139, 6170463, 6152233, 5599072, 1973807, 2394885, 1973807, 2815302, 2103111]]
def degreeRate (rect : Fin 4) (i : ℕ) : ℕ := (degreeRates.getD rect.val []).getD i 0
def heightRate (rect : Fin 4) (i : ℕ) : ℕ := (heightRates.getD rect.val []).getD i 0
private theorem curveUnit_le_nat (g : ℕ) (hg : 0 < g) :
    curveUnit g ≤ (((2 * g - 1) * 418685 + 8 : ℕ) : ℚ) := by
  have h1 : (1 : ℚ) + 2 * density * endpointDegree ≤ (418685 : ℚ) := by
    norm_num [density, endpointDegree]
  have h2 : rho endpointDegree ≤ (8 : ℚ) := by
    norm_num [rho, endpointDegree]
  have hpos : (0 : ℚ) ≤ (2 * (g : ℚ) - 1) := by
    have : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
    linarith
  have hm : (2 * (g : ℚ) - 1) * (1 + 2 * density * endpointDegree) ≤ (2 * (g : ℚ) - 1) * 418685 :=
    mul_le_mul_of_nonneg_left h1 hpos
  have hcast : (((2 * g - 1) * 418685 + 8 : ℕ) : ℚ) = (2 * (g : ℚ) - 1) * 418685 + 8 := by
    have hge : 1 ≤ 2 * g := by omega
    push_cast [Nat.cast_sub hge]
    ring
  rw [hcast]
  unfold curveUnit
  linarith
def heightCheckNat (a r : ℕ) : Bool :=
  (List.range 80).all fun i =>
    let g := i + 1
    decide ((p + 1 - a * g) * ((2 * g - 1) * 418685 + 8) ≤ r * (p + 1))
theorem height_of_checkNat (a r : ℕ) (hc : heightCheckNat a r = true) (g : ℕ) (pos : 0 < g) (small : g ≤ 80) :
    max 0 (1 - (a : ℚ) * g / ((p + 1 : ℕ) : ℚ)) * curveUnit g ≤ (r : ℚ) := by
  have hp_pos : (0 : ℚ) < ((p + 1 : ℕ) : ℚ) := by positivity
  by_cases hle : p + 1 ≤ a * g
  · have hsub : 1 - (a : ℚ) * g / ((p + 1 : ℕ) : ℚ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hp_pos]
      exact_mod_cast hle
    rw [max_eq_left hsub, zero_mul]
    exact Nat.cast_nonneg r
  · have hlt : a * g < p + 1 := by omega
    have hmem : g - 1 ∈ List.range 80 := List.mem_range.mpr (by omega)
    have hnat := of_decide_eq_true (List.all_eq_true.mp hc (g - 1) hmem)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ g)] at hnat
    have h1 : 1 - (a : ℚ) * g / ((p + 1 : ℕ) : ℚ) = ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hlt.le, sub_div, div_self hp_pos.ne']
      push_cast
      rfl
    have hnonneg : (0 : ℚ) ≤ ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by positivity
    rw [h1, max_eq_right hnonneg]
    calc
      ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) * curveUnit g
        ≤ ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) * (((2 * g - 1) * 418685 + 8 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (curveUnit_le_nat g pos) hnonneg
      _ = (((p + 1 - a * g) * ((2 * g - 1) * 418685 + 8) : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by
          push_cast; ring
      _ ≤ ((r * (p + 1) : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hnat) hp_pos.le
      _ = (r : ℚ) := by rw [Nat.cast_mul, mul_div_cancel_right₀ _ hp_pos.ne']
private theorem running_eq_table (v : ℕ → Mass) (T : List Mass)
    (h0 : ∀ k, T.getD 0 (fun _ => 0) k = 0)
    (hstep : ∀ i : ℕ, i + 1 < T.length → ∀ k,
      max (T.getD i (fun _ => 0) k) (v i k) = T.getD (i + 1) (fun _ => 0) k) :
    ∀ i < T.length, ∀ k, P1_7_4.running v i k = T.getD i (fun _ => 0) k := by
  intro i
  induction i with
  | zero => intro _ k; exact (h0 k).symm
  | succ i ih =>
    intro hi k
    change max (P1_7_4.running v i k) (v i k) = T.getD (i + 1) (fun _ => 0) k
    rw [ih (by omega) k]
    exact hstep i hi k
private theorem weightedBill_eq_of_tables (n : ℕ) (v hist : ℕ → Mass) (R H : List Mass)
    (hR : ∀ i ≤ n, ∀ k, P1_7_4.running v i k = R.getD i (fun _ => 0) k)
    (hH : ∀ i < n, ∀ k, hist i k = H.getD i (fun _ => 0) k) :
    weightedBill n v hist =
      ∑ i ∈ range n, dotQ (fun k => R.getD (i + 1) (fun _ => 0) k - R.getD i (fun _ => 0) k)
        (H.getD i (fun _ => 0)) := by
  unfold weightedBill
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < n := mem_range.mp hi
  unfold dotQ
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [hR (i + 1) (by omega) k, hR i (by omega) k, hH i hlt k]
private def rescueHistTables : List (List Mass) := [
[![762, 20450, 42364, 79688],
![(865 : ℚ) / 2, (24895 : ℚ) / 2, 25725, 48590],
![(865 : ℚ) / 2, (24895 : ℚ) / 2, 25725, 48590],
![388, (24895 : ℚ) / 2, 25725, 48590],
![(905 : ℚ) / 3, (30494 : ℚ) / 3, 20904, 39816],
![(997 : ℚ) / 5, (45753 : ℚ) / 5, (93394 : ℚ) / 5, (180212 : ℚ) / 5],
![183, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(1378 : ℚ) / 11, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(1219 : ℚ) / 10, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(1434 : ℚ) / 13, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(439 : ℚ) / 4, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(595 : ℚ) / 6, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(2635 : ℚ) / 28, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(2635 : ℚ) / 28, (15755 : ℚ) / 3, (292214 : ℚ) / 27, (554620 : ℚ) / 27],
![(2635 : ℚ) / 28, (180466 : ℚ) / 35, (371296 : ℚ) / 35, (100968 : ℚ) / 5],
![(2635 : ℚ) / 28, (208993 : ℚ) / 41, (429654 : ℚ) / 41, (819044 : ℚ) / 41],
![(2635 : ℚ) / 28, (208993 : ℚ) / 41, (429654 : ℚ) / 41, (819044 : ℚ) / 41]],
[![762, 26698, 81944, 1279356],
![(865 : ℚ) / 2, (31693 : ℚ) / 2, 47878, 779727],
![(865 : ℚ) / 2, (31693 : ℚ) / 2, 47878, 779727],
![388, (30857 : ℚ) / 2, 45326, 779727],
![(905 : ℚ) / 3, (36809 : ℚ) / 3, (107236 : ℚ) / 3, 636610],
![(997 : ℚ) / 5, (50473 : ℚ) / 5, (137762 : ℚ) / 5, (2872194 : ℚ) / 5],
![183, 8686, 24158, 482820],
![(1378 : ℚ) / 11, 8686, 24158, 482820],
![(1219 : ℚ) / 10, 8686, 24158, 482820],
![(1434 : ℚ) / 13, 8686, 24158, 482820],
![(439 : ℚ) / 4, 8686, 24158, 482820],
![(595 : ℚ) / 6, 8686, 24158, 482820],
![(2635 : ℚ) / 28, 8686, 24158, 482820],
![(2635 : ℚ) / 28, (175286 : ℚ) / 27, (518740 : ℚ) / 27, (2965456 : ℚ) / 9],
![(2635 : ℚ) / 28, (218906 : ℚ) / 35, (127982 : ℚ) / 7, (11337456 : ℚ) / 35],
![(2635 : ℚ) / 28, (251099 : ℚ) / 41, (729724 : ℚ) / 41, (13148850 : ℚ) / 41],
![(2635 : ℚ) / 28, (251099 : ℚ) / 41, (729724 : ℚ) / 41, (13148850 : ℚ) / 41]],
[![1062, 30022, 101677, 969595],
![(1217 : ℚ) / 2, 17549, 58604, (1169855 : ℚ) / 2],
![(1217 : ℚ) / 2, 17549, 58604, (1169855 : ℚ) / 2],
![(1217 : ℚ) / 2, 17549, 58604, (1169855 : ℚ) / 2],
![(1414 : ℚ) / 3, (41059 : ℚ) / 3, (136429 : ℚ) / 3, 460105],
![(1728 : ℚ) / 5, (51573 : ℚ) / 5, (168108 : ℚ) / 5, 360876],
![(2057 : ℚ) / 7, 8915, (201125 : ℚ) / 7, (2233800 : ℚ) / 7],
![(2718 : ℚ) / 11, (84500 : ℚ) / 11, (267760 : ℚ) / 11, (3122050 : ℚ) / 11],
![(383 : ℚ) / 2, (84500 : ℚ) / 11, (212273 : ℚ) / 10, (3122050 : ℚ) / 11],
![(2195 : ℚ) / 13, (84500 : ℚ) / 11, (275023 : ℚ) / 13, (3122050 : ℚ) / 11],
![(2195 : ℚ) / 13, (109899 : ℚ) / 16, (320869 : ℚ) / 16, (3122050 : ℚ) / 11],
![(2195 : ℚ) / 13, (53243 : ℚ) / 8, (320869 : ℚ) / 16, (6005165 : ℚ) / 24],
![(2143 : ℚ) / 14, (53243 : ℚ) / 8, (512971 : ℚ) / 28, (6005165 : ℚ) / 24],
![(2143 : ℚ) / 14, (19955 : ℚ) / 3, (512971 : ℚ) / 28, (2198525 : ℚ) / 9],
![(2143 : ℚ) / 14, (219764 : ℚ) / 35, (512971 : ℚ) / 28, (2198525 : ℚ) / 9],
![(5751 : ℚ) / 41, (219764 : ℚ) / 35, (512971 : ℚ) / 28, (2198525 : ℚ) / 9],
![(5751 : ℚ) / 41, (219764 : ℚ) / 35, (512971 : ℚ) / 28, (2198525 : ℚ) / 9]],
[![1422, 20541, 120855, 799110],
![(1615 : ℚ) / 2, 11872, 70039, 469716],
![(1615 : ℚ) / 2, 11872, 70039, 469716],
![(1451 : ℚ) / 2, 10973, 64955, 445224],
![565, (25777 : ℚ) / 3, (152437 : ℚ) / 3, 349778],
![(1872 : ℚ) / 5, (30347 : ℚ) / 5, 36199, (1302366 : ℚ) / 5],
![343, (38364 : ℚ) / 7, 32670, (1629576 : ℚ) / 7],
![(2583 : ℚ) / 11, (46930 : ℚ) / 11, (285610 : ℚ) / 11, (2194296 : ℚ) / 11],
![(2269 : ℚ) / 10, 4265, (285610 : ℚ) / 11, (2194296 : ℚ) / 11],
![(2689 : ℚ) / 13, (52421 : ℚ) / 13, (322175 : ℚ) / 13, 197058],
![(3291 : ℚ) / 16, (62351 : ℚ) / 16, (381857 : ℚ) / 16, (1497795 : ℚ) / 8],
![(1485 : ℚ) / 8, (87893 : ℚ) / 24, (541931 : ℚ) / 24, (721799 : ℚ) / 4],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, 177489],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, 177489],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, 177489],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, (7207512 : ℚ) / 41],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, (7207512 : ℚ) / 41]]]
private def rescueHistTable (rect : Fin 4) : List Mass := rescueHistTables.getD rect.val []
private theorem rescueHist_zero (rect : Fin 4) (k : Fin 4) :
    history rect 0 k = (rescueHistTable rect).getD 0 (fun _ => 0) k := by
  fin_cases rect <;> fin_cases k <;> decide +kernel
private theorem rescueHist_step (rect : Fin 4) (i : Fin 16) (k : Fin 4) :
    let j : Fin 17 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min ((rescueHistTable rect).getD i.val (fun _ => 0) k)
        ((K1_14_2_2_4.pairCap (primeShape rect) (FarSummitRescueSource.bank rect j).shape k : ℚ) /
          (FarSummitRescueSource.reserve j + 1)) =
      (rescueHistTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel
private theorem history_eq_table (rect : Fin 4) {i : ℕ} (hi : i < 17) (k : Fin 4) :
    history rect i k = (rescueHistTable rect).getD i (fun _ => 0) k := by
  induction i with
  | zero => exact rescueHist_zero rect k
  | succ i ih =>
    simp only [history, dite_eq_left hi]
    rw [ih (by omega)]
    exact rescueHist_step rect ⟨i, by omega⟩ k
private def seedRunTables : List (List Mass) := [
[![0, 0, 0, 0],
![24295, 565, 150, 0],
![24453, 578, 154, 0],
![24752, 578, 154, 0],
![29862, 589, 158, 0],
![45053, 647, 175, 0],
![52883, 833, 224, 0],
![116724, 896, 241, 0],
![116724, 896, 241, 0],
![225266, 932, 251, 0],
![225266, 1142, 307, 0],
![392886, 1550, 415, 0],
![490551, 1723, 456, 0],
![490551, 2941, 785, 0],
![490551, 3534, 943, 0],
![490551, 3975, 1058, 0],
![490551, 3975, 1058, 0],
![550000, 3975, 1058, 0]],
[![0, 0, 0, 0],
![19993, 565, 150, 0],
![20102, 578, 154, 0],
![20327, 578, 154, 0],
![24485, 589, 158, 0],
![36823, 647, 175, 0],
![43330, 833, 224, 0],
![95557, 896, 241, 0],
![95557, 896, 241, 0],
![184277, 932, 251, 0],
![184277, 1142, 307, 0],
![322172, 1550, 415, 0],
![403820, 1723, 456, 0],
![403820, 2941, 785, 0],
![403820, 3534, 943, 0],
![403820, 3975, 1058, 0],
![403820, 3975, 1058, 0],
![550000, 3975, 1058, 0]],
[![0, 0, 0, 0],
![13763, 966, 251, 0],
![13963, 1019, 265, 0],
![14255, 1083, 282, 0],
![16239, 1122, 292, 0],
![21228, 1371, 357, 0],
![26280, 1632, 425, 0],
![36730, 2156, 562, 0],
![49498, 2156, 562, 0],
![88448, 2156, 562, 0],
![88448, 2482, 645, 0],
![88448, 4020, 1048, 0],
![148661, 4020, 1048, 0],
![148661, 4596, 1200, 0],
![148661, 5284, 1379, 0],
![347195, 5284, 1379, 0],
![347195, 5819, 1533, 0],
![550000, 5819, 1533, 0]],
[![0, 0, 0, 0],
![12044, 565, 150, 0],
![12189, 578, 154, 0],
![12189, 578, 154, 0],
![13453, 589, 158, 0],
![16697, 647, 175, 0],
![20892, 833, 224, 0],
![28132, 896, 241, 0],
![28132, 896, 241, 0],
![32843, 932, 251, 0],
![38405, 1142, 307, 0],
![55523, 1550, 415, 0],
![63714, 1723, 456, 0],
![65472, 2941, 785, 0],
![80870, 3534, 943, 0],
![92404, 3975, 1058, 0],
![92404, 3975, 1058, 0],
![550000, 3975, 1058, 0]]]
private def seedRunTable (rect : Fin 4) : List Mass := seedRunTables.getD rect.val []
private theorem seedRun_zero (rect : Fin 4) (k : Fin 4) :
    (seedRunTable rect).getD 0 (fun _ => 0) k = 0 := by
  fin_cases rect <;> fin_cases k <;> decide +kernel
private theorem seedRun_step (rect : Fin 4) (i : Fin 17) (k : Fin 4) :
    max ((seedRunTable rect).getD i.val (fun _ => 0) k) (cutWeight rect 0 i.val k) =
      (seedRunTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel
private theorem seedRun_len (rect : Fin 4) : (seedRunTable rect).length = 18 := by
  fin_cases rect <;> decide
private def seedLimitVals : List ℚ := [(75994875443 : ℚ) / 540, (196121624131 : ℚ) / 1260, (2226870653205959 : ℚ) / 9849840, (10930090329343 : ℚ) / 60060]
private def seedLimitVal (rect : Fin 4) : ℚ := seedLimitVals.getD rect.val 0
private theorem seedLimit_eq_val (rect : Fin 4) : seedLimit rect = seedLimitVal rect := by
  have hR : ∀ i ≤ 17, ∀ k, P1_7_4.running (cutWeight rect 0) i k = (seedRunTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    have hlen := seedRun_len rect
    exact running_eq_table (cutWeight rect 0) (seedRunTable rect) (seedRun_zero rect)
      (fun j hj => seedRun_step rect ⟨j, by omega⟩) i (by omega) k
  have hbill := weightedBill_eq_of_tables 17 (cutWeight rect 0) (history rect)
    (seedRunTable rect) (rescueHistTable rect) hR (fun i hi k => history_eq_table rect hi k)
  change weightedBill 17 (cutWeight rect 0) (history rect) = seedLimitVal rect
  rw [hbill]
  fin_cases rect <;> decide +kernel
private theorem checked_rates (rect : Fin 4) (i : Fin 17) :
    p + 1 ≤ 81 * degreeRate rect i.val ∧
    min (seedLimit rect) (dotQ (cutWeight rect 0 i.val) (history rect i.val)) ≤ (degreeRate rect i.val : ℚ) ∧
    heightCheckNat (degreeRate rect i.val) (heightRate rect i.val) = true := by
  have hhist : dotQ (cutWeight rect 0 i.val) (history rect i.val) =
      dotQ (cutWeight rect 0 i.val) ((rescueHistTable rect).getD i.val (fun _ => 0)) := by
    unfold dotQ
    refine sum_congr rfl fun k _ => ?_
    rw [history_eq_table rect i.isLt k]
  rw [seedLimit_eq_val rect, hhist]
  fin_cases rect <;> fin_cases i <;> decide +kernel
theorem rate_spec (rect : Fin 4) {i : ℕ} (hi : i < 17) :
    RateOK (degreeRate rect i) (heightRate rect i) ∧
      min (seedLimit rect) (dotQ (cutWeight rect 0 i) (history rect i)) ≤ degreeRate rect i := by
  obtain ⟨base, degree, height⟩ := checked_rates rect ⟨i, hi⟩
  have hbase : ((p + 1 : ℕ) : ℚ) / 81 ≤ (degreeRate rect i : ℚ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 81)]
    have hq : ((p + 1 : ℕ) : ℚ) ≤ ((81 * degreeRate rect i : ℕ) : ℚ) := by exact_mod_cast base
    push_cast at hq ⊢; linarith
  exact ⟨⟨hbase, Nat.cast_nonneg _, fun g hp hg => height_of_checkNat _ _ height g hp hg⟩, degree⟩
def lambda : ℚ := ((262144 : ℚ)/178305)*endpointDegree
def mu : ℚ := ((262144-endpointDegree : ℕ) : ℚ)/(178305-endpointDegree : ℕ)
def rankB (rect : Fin 4) : ℕ := initialCap rect 2+2
def rankJ (rect : Fin 4) : ℕ := initialCap rect 1+1
def tau : ℚ := 49/100
def pivot (rect : Fin 4) : ℚ := min (47843/5) (tau*rankB rect)
def rankWeight (rect : Fin 4) : Mass :=
  ![0,4*lambda*rankB rect*tau+mu-4*lambda*pivot rect,
    4*lambda*rankJ rect*(1-tau)+rankB rect,0]
def rankRound (rect : Fin 4) : ℚ :=
  rankWeight rect 1+2*rankWeight rect 2+2*lambda*pivot rect^2+1
def lossWeight (rect : Fin 4) (i : ℕ) : Mass :=
  fun k=>(degreeRate rect i : ℚ)*cutWeight rect 0 i k+(heightRate rect i : ℚ)*cutWeight rect 1 i k
def lossLimit (rect : Fin 4) : ℚ :=
  weightedBill 18 (beforeCuts (rankWeight rect) (lossWeight rect))
    (beforeCuts (initialMass rect) (history rect))+seedLimit rect+rankRound rect
def rescueFee (rect : Fin 4) : ℕ :=
  (lossLimit rect).ceil.toNat+(pointLimit rect).ceil.toNat+initialSeedLimit rect+initialCap rect 0
private def lossRunTables : List (List Mass) := [
[![0, 0, 0, 0],
![0, (rankWeight 0 1), (rankWeight 0 2), 0],
![2112877186035, 168501585110, 13045135950, 736972050],
![2112877186035, 171483200752, 13224739682, 767370604],
![2112877186035, 178757532140, 13224739682, 767370604],
![2586190686156, 198418548660, 13683548604, 779938402],
![4211914323364, 265906647637, 16360397900, 797915475],
![5278975034844, 308499794417, 22360501632, 954515744],
![5278975034844, 1304771235692, 22360501632, 2619478887],
![5278975034844, 1304771235692, 22360501632, 2619478887],
![12621743185336, 1798328504394, 22360501632, 2619478887],
![12621743185336, 1798328504394, 22360501632, 2619478887],
![41269395273444, 1798328504394, 43592286410, 2619478887],
![83617545703176, 1798328504394, 77728107456, 2619478887],
![83617545703176, 1798328504394, 77728107456, 3373820100],
![83617545703176, 1798328504394, 108608381351, 3446677259],
![83617545703176, 1798328504394, 135834075510, 3446677282],
![83617545703176, 1798328504394, 135834075510, 3446677282],
![83620672850000, 1914459975619, 135834075510, 3446677282]],
[![0, 0, 0, 0],
![0, (rankWeight 1 1), (rankWeight 1 2), 0],
![1893297533853, 143350764621, 14204703150, 674083800],
![1939027823696, 144482542620, 14854754992, 679746452],
![1939027823696, 147205824888, 14854754992, 699525450],
![2318681044185, 165810079989, 14962287318, 710034936],
![3456127205497, 227882520590, 16425121825, 794405325],
![4503583623840, 263128605964, 23281853952, 912693824],
![4503583623840, 1033444128773, 23281853952, 2511598129],
![4503583623840, 1125938730240, 23281853952, 2511598129],
![9380527256561, 1623695373700, 23281853952, 2511598129],
![9380527256561, 1623695373700, 23281853952, 2594838294],
![30260362388748, 1623695373700, 38979335235, 2594838294],
![62321792583680, 1623695373700, 70374764544, 2594838294],
![62321792583680, 1623695373700, 90411006745, 2869185205],
![62321792583680, 1623695373700, 127858568347, 2907389704],
![62321792583680, 1623695373700, 159449726308, 2907390348],
![62321792583680, 1623695373700, 159449726308, 2907390348],
![93751006800000, 1783725851112, 159449726308, 2907390348]],
[![0, 0, 0, 0],
![0, (rankWeight 2 1), (rankWeight 2 2), 0],
![951552969055, 152678626951, 17353759735, 1566417457],
![951552969055, 157962542484, 18033799875, 1681847145],
![951552969055, 165721107555, 18033799890, 1908295128],
![1002913965771, 183104137389, 18033799988, 2046461268],
![1239195156456, 237700896234, 20840054214, 2651568948],
![1534108192560, 290459945184, 24809588350, 3156629700],
![1932366108060, 417006497502, 29566832364, 4645019358],
![2102364588544, 573972841894, 29566832364, 4645019358],
![5807227859456, 696364938664, 29742608316, 4645019358],
![5807227859456, 696364938664, 51860570970, 4645019358],
![6338766540093, 697237500625, 94028610936, 4992425720],
![11334807200644, 1097932997703, 94028610936, 4992425720],
![11334807200644, 1097932997703, 160415083200, 4992425720],
![11929228700841, 1097932997703, 160415083311, 4992425720],
![35947572461570, 1893601540840, 160415083311, 4992425720],
![35947572461570, 1893601540840, 196873837167, 4992426054],
![89193254150000, 1893601540840, 196873837167, 4992426054]],
[![0, 0, 0, 0],
![0, (rankWeight 3 1), (rankWeight 3 2), 0],
![722988806284, 120906236577, 9004344150, 1083400950],
![729690682032, 122886826365, 9219161952, 1115423386],
![729690682032, 122886826365, 9219161952, 1115423386],
![825286392700, 131106098926, 9692652200, 1115423436],
![974695756894, 161783646502, 10215712850, 1299788700],
![1312138481112, 196327864938, 14068496064, 1544054400],
![1642219622264, 261251053840, 14068496064, 1789994724],
![1642219622264, 261251053840, 14068496064, 1789994724],
![1888749793449, 301468555053, 14434619193, 1894331889],
![2682942729620, 316755842483, 21446775628, 1894332141],
![3890633529718, 450202755159, 29080073390, 2553176695],
![4894039461822, 489087422837, 35026556088, 2553176832],
![13285854924672, 726029240570, 159295517410, 2553176832],
![13784807127120, 796067182734, 160740362568, 2553176832],
![18751010179304, 989011460378, 214693831108, 2553176832],
![18751010179304, 989011460378, 214693831108, 2553176832],
![106124715400000, 1684826224636, 214693831108, 2553176832]]]
private def lossRunTable (rect : Fin 4) : List Mass := lossRunTables.getD rect.val []
private def pointRunTables : List (List Mass) := [
[![0, 0, 0, 0],
![0, 0, 24295, 715],
![0, 0, 24453, 732],
![0, 0, 24752, 732],
![0, 0, 29862, 747],
![0, 0, 45053, 822],
![0, 0, 52883, 1057],
![0, 0, 116724, 1137],
![0, 0, 116724, 1137],
![0, 0, 225266, 1183],
![0, 0, 225266, 1449],
![0, 0, 392886, 1965],
![0, 0, 490551, 2179],
![0, 0, 490551, 3726],
![0, 0, 490551, 4477],
![0, 0, 490551, 5033],
![0, 0, 490551, 5033],
![0, 0, 550000, 5033]],
[![0, 0, 0, 0],
![0, 0, 19993, 715],
![0, 0, 20102, 732],
![0, 0, 20327, 732],
![0, 0, 24485, 747],
![0, 0, 36823, 822],
![0, 0, 43330, 1057],
![0, 0, 95557, 1137],
![0, 0, 95557, 1137],
![0, 0, 184277, 1183],
![0, 0, 184277, 1449],
![0, 0, 322172, 1965],
![0, 0, 403820, 2179],
![0, 0, 403820, 3726],
![0, 0, 403820, 4477],
![0, 0, 403820, 5033],
![0, 0, 403820, 5033],
![0, 0, 550000, 5033]],
[![0, 0, 0, 0],
![0, 0, 13763, 1217],
![0, 0, 13963, 1284],
![0, 0, 14255, 1365],
![0, 0, 16239, 1414],
![0, 0, 21228, 1728],
![0, 0, 26280, 2057],
![0, 0, 36730, 2718],
![0, 0, 49498, 2718],
![0, 0, 88448, 2718],
![0, 0, 88448, 3127],
![0, 0, 88448, 5068],
![0, 0, 148661, 5068],
![0, 0, 148661, 5796],
![0, 0, 148661, 6663],
![0, 0, 347195, 6663],
![0, 0, 347195, 7352],
![0, 0, 550000, 7352]],
[![0, 0, 0, 0],
![0, 0, 12044, 715],
![0, 0, 12189, 732],
![0, 0, 12189, 732],
![0, 0, 13453, 747],
![0, 0, 16697, 822],
![0, 0, 20892, 1057],
![0, 0, 28132, 1137],
![0, 0, 28132, 1137],
![0, 0, 32843, 1183],
![0, 0, 38405, 1449],
![0, 0, 55523, 1965],
![0, 0, 63714, 2179],
![0, 0, 65472, 3726],
![0, 0, 80870, 4477],
![0, 0, 92404, 5033],
![0, 0, 92404, 5033],
![0, 0, 550000, 5033]]]
private def pointRunTable (rect : Fin 4) : List Mass := pointRunTables.getD rect.val []
private theorem lossRun_zero (rect : Fin 4) (k : Fin 4) :
    (lossRunTable rect).getD 0 (fun _ => 0) k = 0 := by
  fin_cases rect <;> fin_cases k <;> decide +kernel
private theorem lossRun_step (rect : Fin 4) (i : Fin 18) (k : Fin 4) :
    max ((lossRunTable rect).getD i.val (fun _ => 0) k)
      (beforeCuts (rankWeight rect) (lossWeight rect) i.val k) =
      (lossRunTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel
private theorem lossRun_len (rect : Fin 4) : (lossRunTable rect).length = 19 := by
  fin_cases rect <;> decide
private theorem pointRun_zero (rect : Fin 4) (k : Fin 4) :
    (pointRunTable rect).getD 0 (fun _ => 0) k = 0 := by
  fin_cases rect <;> fin_cases k <;> decide +kernel
private theorem pointRun_step (rect : Fin 4) (i : Fin 17) (k : Fin 4) :
    max ((pointRunTable rect).getD i.val (fun _ => 0) k) (cutWeight rect 2 i.val k) =
      (pointRunTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel
private theorem pointRun_len (rect : Fin 4) : (pointRunTable rect).length = 18 := by
  fin_cases rect <;> decide
private theorem lossLimit_eq_fast (rect : Fin 4) :
    lossLimit rect =
      (∑ i ∈ range 18,
        dotQ (fun k => (lossRunTable rect).getD (i + 1) (fun _ => 0) k - (lossRunTable rect).getD i (fun _ => 0) k)
          (((initialMass rect) :: rescueHistTable rect).getD i (fun _ => 0))) +
      seedLimitVal rect + rankRound rect := by
  unfold lossLimit
  have hR : ∀ i ≤ 18, ∀ k,
      P1_7_4.running (beforeCuts (rankWeight rect) (lossWeight rect)) i k =
        (lossRunTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    have hlen := lossRun_len rect
    exact running_eq_table _ (lossRunTable rect) (lossRun_zero rect)
      (fun j hj => lossRun_step rect ⟨j, by omega⟩) i (by omega) k
  have hH : ∀ i < 18, ∀ k,
      beforeCuts (initialMass rect) (history rect) i k =
        ((initialMass rect) :: rescueHistTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    cases i with
    | zero => rfl
    | succ j => exact history_eq_table rect (by omega) k
  rw [weightedBill_eq_of_tables 18 _ _ (lossRunTable rect) ((initialMass rect) :: rescueHistTable rect) hR hH,
      seedLimit_eq_val rect]
private theorem pointLimit_eq_fast (rect : Fin 4) :
    pointLimit rect =
      ∑ i ∈ range 17,
        dotQ (fun k => (pointRunTable rect).getD (i + 1) (fun _ => 0) k - (pointRunTable rect).getD i (fun _ => 0) k)
          (initialMass rect) := by
  unfold pointLimit weightedBill
  have hR : ∀ i ≤ 17, ∀ k,
      P1_7_4.running (cutWeight rect 2) i k = (pointRunTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    have hlen := pointRun_len rect
    exact running_eq_table _ (pointRunTable rect) (pointRun_zero rect)
      (fun j hj => pointRun_step rect ⟨j, by omega⟩) i (by omega) k
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < 17 := mem_range.mp hi
  unfold dotQ
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [hR (i + 1) (by omega) k, hR i (by omega) k]
theorem rescue_fee_bound (rect : Fin 4) : rescueFee rect ≤ 41000000000000000 := by
  unfold rescueFee
  rw [lossLimit_eq_fast rect, pointLimit_eq_fast rect]
  fin_cases rect <;> decide +kernel
theorem rank_guard (rect : Fin 4) :
    rankB rect < p ∧ 0≤rankWeight rect 1 ∧ 0≤rankWeight rect 2 := by
  fin_cases rect <;> decide +kernel
end Lower6960.FarSummitRescueGeometry
end
end Z7000FarGeo0
section Z7000FarGeo1
set_option autoImplicit true
section Merged_R6960RescueGeometryFee
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open P1_7_4_3 (mix)
open HighCore82268JointRank (fixed_fee_linear)
open Lower6960.FarSummitRescueGeometry (persistentTotal persistentTop siteRatio density)
open scoped Classical BigOperators
def Initial.rankMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) : Finset K :=
  Γ.filter (fun γ=>∃ J∈ini.rankExit,OnMark F J γ)
theorem fixedFee_eq (B J : ℕ) :
    fixedFee B J = (mix B J (mu+2*lambda*(B-1 : ℕ))
      (min (mu+2*lambda*(B-1 : ℕ)) (lambda*(2*J-1 : ℕ)))).ceil.toNat+B^2 := by
  have he : 2*density*(endpointDegree : ℚ)=2*lambda := by unfold lambda density; ring
  have hl : density*(endpointDegree : ℚ)=lambda := rfl
  have hm : siteRatio endpointDegree=mu := rfl
  unfold fixedFee persistentTop persistentTotal
  rw [he,hl,hm]
theorem Initial.rank_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) (hi : M.E.natDegree≤11318) :
    (ini.rankMarks.card : ℚ)≤dotQ (rankWeight rect) (massQ ini.rankExit)+rankRound rect := by
  let S := ini.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := ini.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ initialCap rect k :=
    (mass_mono (subset_union_left : S⊆ini.rankExit∪ini.parents) k).trans (ini.fits k)
  have hBm : B≤mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J≤mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B≤rankB rect := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J≤rankJ rect := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
  have hB2 : 2≤B := le_max_left _ _
  have hJ1 : 1≤J := le_max_left _ _
  have hJB : J≤B := max_le (by omega) (min_le_right _ _)
  have degree : E.natDegree≤B := by
    have top : E.coeff E.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
    have hn : (E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree≠0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr top
    exact (Nat.le_add_left _ _).trans ((caps.2.2 _ _ hn).trans (le_max_right _ _))
  have ocaps : ODECaps E B J := ⟨caps.1,(le_min caps.2.1 degree).trans (le_max_right _ _),
    fun j i hz => (caps.2.2 j i hz).trans (le_max_right _ _)⟩
  obtain ⟨small,cJ,cB⟩ := rank_guard rect
  have guard : ODEGuard B J := ⟨hB2,hJ1,hJB,hB.trans_lt small⟩
  have count : ini.rankMarks.card≤fixedFee B J :=
    fixed_count F hi guard E ocaps (filter_subset _ _)
      (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := fixed_fee_linear lambda mu tau (pivot rect) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hJB hB hJ
  have fee : (fixedFee B J : ℚ) ≤
      rankWeight rect 1 * J + rankWeight rect 2 * B + 2*lambda*pivot rect^2+1 := by
    rw [fixedFee_eq]
    exact lin
  have hJq : (J : ℚ)≤(mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ)≤(mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ (rankWeight rect) (massQ ini.rankExit) =
      rankWeight rect 1 * (mass S 1 : ℚ)+rankWeight rect 2 * (mass S 2 : ℚ) := by
    simp [dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,rankRound]
  linarith only [hjfee,hbfee]
private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ)≤q) : a≤q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) (hiM : M.E.natDegree≤11318) {i : ℕ} (hi : i<17) :
    ((curveMarks F (C.cover i)).card : ℚ)≤
      dotQ (lossWeight R.rect i) (massQ (R.lost i))+((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ)≤seedLimit R.rect :=
    (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ)≤ dotQ (cutWeight R.rect 0 i) (history R.rect i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
      (fun k=>(massQ_mono sdiff_subset k).trans (R.live_history hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt (seed_limit_small R.rect)
  obtain ⟨ok,degree⟩ := rate_spec R.rect hi
  have count := rated_curve_count F (curve_tariff F hiM) ok (C.cover i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  calc
    _ ≤ (degreeRate R.rect i : ℚ)*((C.cover i).cost 0 : ℚ) +
          (heightRate R.rect i : ℚ)*((C.cover i).cost 1 : ℚ)+((C.cover i).cost 0 : ℚ) := count
    _ ≤ (degreeRate R.rect i : ℚ)*dotQ (cutWeight R.rect 0 i) (massQ (R.lost i)) +
          (heightRate R.rect i : ℚ)*dotQ (cutWeight R.rect 1 i) (massQ (R.lost i)) +
          ((C.cover i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl
def CutBooks.lossMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G} (C : CutBooks R) :
    Finset K := R.initial.rankMarks ∪ (range 17).biUnion (fun i=>curveMarks F (C.cover i))
theorem CutBooks.loss_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) (hi : M.E.natDegree≤11318) : C.lossMarks.card ≤ (lossLimit R.rect).ceil.toNat := by
  apply card_round
  have cum : (C.lossMarks.card : ℚ) ≤ (R.initial.rankMarks.card : ℚ) +
      ∑ i∈range 17,((curveMarks F (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ R.initial.rankMarks.card +
      ∑ i∈range 17,(curveMarks F (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have sum_cuts := sum_le_sum (fun _ mem=>C.curve_bin_count hi (mem_range.mp mem))
    (s:=range 17)
  rw [sum_add_distrib] at sum_cuts
  have both := add_le_add (R.initial.rank_count hi) sum_cuts
  have joint := R.joint_bill (rankWeight R.rect) (lossWeight R.rect)
  have seed := C.seed_bill
  have total := cum.trans both
  unfold lossLimit
  linarith only [total,joint,seed]
def CutBooks.paid {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G} (C : CutBooks R) :
    Finset K := ((C.lossMarks ∪ C.pointMarks) ∪ R.initial.seedMarks) ∪ R.initial.ordinateMarks
theorem CutBooks.paid_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) (hi : M.E.natDegree≤11318) : C.paid.card≤rescueFee R.rect := by
  have h1 := card_union_le ((C.lossMarks∪C.pointMarks)∪R.initial.seedMarks) R.initial.ordinateMarks
  have h2 := card_union_le (C.lossMarks∪C.pointMarks) R.initial.seedMarks
  have h3 := card_union_le C.lossMarks C.pointMarks
  have rate := C.loss_count hi
  have points := card_round C.point_bill
  have seeds := R.initial.seed_count
  have ordinates := R.initial.ordinate_count
  unfold rescueFee CutBooks.paid
  omega
theorem exceptional_prefix {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D)
    (lo : 5527≤M.E.natDegree) (hi : M.E.natDegree≤11318)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (common : PrefixRows.Common
      (evaluated Crt (word M) FarSummitHelperSource.helperBank.shape (FarSummitHelperSource.helperCutoff M.E.natDegree)) G) :
    ∃ (paid : Finset K) (S : Finset Surface),
      paid.card ≤ 41000000000000000 ∧
      (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 → γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  classical
  by_cases small : K1_14_2_2_2_1.jetDegree G ≤ 1 ∧ K1_14_2_2_2_1.seedDegree G ≤ 19
  · let T := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ)=0)
    have sub : T ⊆ Γ := Finset.filter_subset _ _
    have words : RetainedShortening.Word 178305 142389 M.word F.scalar T := by
      refine ⟨F.distinct.mono sub,?_,?_⟩
      · intro γ hγ
        rcases (F.mark γ (sub hγ)).scalar_degree with zero|degree
        · simp [zero]
        · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at degree
          unfold P1.ModelAt.overhead at degree
          omega
      · intro γ hγ
        let mark := F.mark γ (sub hγ)
        exact ⟨mark.bad.support,mark.bad.agreement,mark.scalar_hits⟩
    have ng := (FarSummitHelperSource.helper_common_caps Crt (word M) lo (by omega)
      common.1 common.2.2.1 common.2.1 common.2.2.2).1
    have priced := Lower6960.ShortOde.pivot_jet_count (a:=178305) (d:=142389) (u:=19)
      (by decide) (by decide) (by decide) words M.label (label_injective M) small.1 ng small.2
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)
    refine ⟨T,∅,priced.trans Lower6960.ShortOde.pivot_price,?_,?_⟩
    · simp
    · intro γ hγ zero
      exact Or.inl (Finset.mem_filter.mpr ⟨hγ,zero⟩)
  obtain ⟨R,C,S,geom,cover⟩ := inventory F Crt lo (by omega) noPole residues common small
  refine ⟨C.paid,S,(C.paid_count (by omega)).trans (rescue_fee_bound R.rect),geom,?_⟩
  intro γ hγ zero
  rcases cover γ hγ zero with seed | ordinate | rank | point | ⟨i,hi,curve,mem,on⟩ | retained
  · exact Or.inl (mem_union_left _ (mem_union_right _ seed))
  · exact Or.inl (mem_union_right _ ordinate)
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ point)))
  · have cuts : γ∈(range 17).biUnion (fun i=>curveMarks F (C.cover i)) :=
      mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=F) hγ mem on⟩
    exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ cuts))))
  · exact Or.inr retained
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryFee
end Z7000FarGeo1
end
end PackSummitRescue7101
