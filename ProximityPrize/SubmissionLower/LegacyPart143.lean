-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart142
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_7_2_2_3
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_7_2 K1_14_2_2_7_2_2 MvPolynomial
open scoped Polynomial RatFunc TensorProduct
noncomputable section
attribute [local instance] Polynomial.algebra
private abbrev SlopeField := RatFunc SeedField
private abbrev InterceptField := RatFunc SlopeField
private local instance (priority := high) jetEval (I : Ideal Ambient) : Algebra (Polynomial SlopeField) (SlopeRing I) :=
  (Polynomial.aeval (jetForm I) : _ →ₐ[SlopeField] SlopeRing I).toRingHom.toAlgebra
private local instance (priority := high) jetModule (I : Ideal Ambient) :
    Module (Polynomial SlopeField) (SlopeRing I) :=
  (jetEval I).toModule
private abbrev Fibre (I : Ideal Ambient) :=
  letI : Algebra (Polynomial SlopeField) (SlopeRing I) := jetEval I
  InterceptField ⊗[(Polynomial SlopeField)] SlopeRing I
private abbrev mixedIdeal (I : Ideal Ambient) : Ideal SectionAmbient :=
  I.map sectionBase ⊔ Ideal.span {sectionSeedLine, sectionJetLine}
private def mixedMk (I : Ideal Ambient) : SectionAmbient →+* OverMixed I :=
  Ideal.Quotient.mk (mixedIdeal I)
private theorem mixedMk_seed (I : Ideal Ambient) : mixedMk I sectionSeedLine = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
private theorem mixedMk_jet (I : Ideal Ambient) : mixedMk I sectionJetLine = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
private abbrev scalarToMixed (I : Ideal Ambient) : InterceptField →+* OverMixed I :=
  (algebraMap SectionField (OverMixed I)).comp coefficients.toRingHom
private theorem scalarToMixed_C_C (I : Ideal Ambient) (a : FX) :
    scalarToMixed I (RatFunc.C (RatFunc.C (algebraMap FX SeedField a))) =
      mixedMk I (C (algebraMap FX SectionField a)) := by
  change mixedMk I (C (coefficients (RatFunc.C (RatFunc.C (algebraMap FX SeedField a))))) = _
  rw [coefficients_ground]
private theorem scalarToMixed_seed (I : Ideal Ambient) (i : Fin 2) :
    scalarToMixed I (RatFunc.C (RatFunc.C (generic i))) =
      mixedMk I (C (sliceParameter (![0, 2] i))) := by
  change mixedMk I (C (coefficients (RatFunc.C (RatFunc.C (generic i))))) = _
  rw [coefficients_seed]
private theorem scalarToMixed_slope (I : Ideal Ambient) :
    scalarToMixed I (RatFunc.C RatFunc.X) = mixedMk I (C (sliceParameter 1)) := by
  change mixedMk I (C (coefficients (RatFunc.C RatFunc.X))) = _
  rw [coefficients_slope]
private theorem scalarToMixed_intercept (I : Ideal Ambient) :
    scalarToMixed I RatFunc.X = mixedMk I (C (sliceParameter 3)) := by
  change mixedMk I (C (coefficients RatFunc.X)) = _
  rw [coefficients_intercept]
private def seedEvalMixed (I : Ideal Ambient) : SeedAmbient →+* OverMixed I :=
  eval₂Hom ((scalarToMixed I).comp (RatFunc.C.comp RatFunc.C)) (fun i => mixedMk I (MvPolynomial.X i))
private theorem seedEvalMixed_base (I : Ideal Ambient) :
    (seedEvalMixed I).comp seedBase = (mixedMk I).comp sectionBase := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa only [RingHom.comp_apply, seedBase, sectionBase, map_C, seedEvalMixed, eval₂Hom_C]
      using scalarToMixed_C_C I a
  · intro i
    simp [seedEvalMixed, seedBase, sectionBase]
private def seedToMixed (I : Ideal Ambient) : JetSeedSection I →+* OverMixed I :=
  Ideal.Quotient.lift (seedIdeal I) (seedEvalMixed I) <| by
    change seedIdeal I ≤ RingHom.ker (seedEvalMixed I)
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, seedEvalMixed_base]
      intro p hp
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem sectionBase hp))
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp only [seedLine, map_sub, map_add, map_mul, seedEvalMixed, eval₂Hom_C, eval₂Hom_X']
      change mixedMk I (MvPolynomial.X 0) +
        scalarToMixed I (RatFunc.C (RatFunc.C (generic 0))) * mixedMk I (MvPolynomial.X 1) -
        scalarToMixed I (RatFunc.C (RatFunc.C (generic 1))) = 0
      rw [scalarToMixed_seed I 0, scalarToMixed_seed I 1]
      change mixedMk I (MvPolynomial.X 0) + mixedMk I (C (sliceParameter 0)) *
        mixedMk I (MvPolynomial.X 1) - mixedMk I (C (sliceParameter 2)) = 0
      simpa only [sectionSeedLine, map_sub, map_add, map_mul] using mixedMk_seed I
private theorem seedToMixed_mk (I : Ideal Ambient) (p : SeedAmbient) :
    seedToMixed I (Ideal.Quotient.mk (seedIdeal I) p) = seedEvalMixed I p :=
  rfl
private def tensorLift {R A B T : Type} [CommRing R] [CommRing A] [CommRing B]
    [CommRing T] [Algebra R A] [Algebra R B]
    (f : A →+* T) (g : B →+* T)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) : A ⊗[R] B →+* T := by
  letI : Algebra R T := (f.comp (algebraMap R A)).toAlgebra
  let f' : A →ₐ[R] T := { f with commutes' := fun _ => rfl }
  let g' : B →ₐ[R] T := { g with commutes' := fun r => (RingHom.congr_fun h r).symm }
  exact (Algebra.TensorProduct.lift (S := R) f' g' (fun _ _ => Commute.all _ _)).toRingHom
private theorem tensorLift_tmul {R A B T : Type} [CommRing R] [CommRing A] [CommRing B]
    [CommRing T] [Algebra R A] [Algebra R B]
    (f : A →+* T) (g : B →+* T) (h : f.comp (algebraMap R A) = g.comp (algebraMap R B))
    (a : A) (b : B) : tensorLift f g h (a ⊗ₜ[R] b) = f a * g b :=
  rfl
private def slopeToMixed (I : Ideal Ambient) : SlopeRing I →+* OverMixed I :=
  tensorLift ((scalarToMixed I).comp RatFunc.C) (seedToMixed I) <| by
    apply RingHom.ext
    intro a
    change scalarToMixed I (RatFunc.C (algebraMap SeedField SlopeField a)) =
      seedToMixed I (Ideal.Quotient.mk (seedIdeal I) (C a))
    rw [seedToMixed_mk, seedEvalMixed, eval₂Hom_C, RatFunc.algebraMap_eq_C]
    rfl
private theorem slopeToMixed_form (I : Ideal Ambient) :
    slopeToMixed I (jetForm I) = scalarToMixed I RatFunc.X := by
  apply sub_eq_zero.mp
  simp only [rationalLine, map_add, slopeToMixed, tensorLift_tmul, map_one, one_mul,
    seedCoord, seedToMixed_mk, seedEvalMixed, eval₂Hom_X']
  change mixedMk I (MvPolynomial.X 2) +
    scalarToMixed I (RatFunc.C RatFunc.X) * mixedMk I (MvPolynomial.X 3) -
    scalarToMixed I RatFunc.X = 0
  rw [scalarToMixed_slope, scalarToMixed_intercept]
  simpa only [sectionJetLine, map_sub, map_add, map_mul] using mixedMk_jet I
private def toMixed (I : Ideal Ambient) : Fibre I →+* OverMixed I :=
  tensorLift (R := (Polynomial SlopeField)) (scalarToMixed I) (slopeToMixed I) <| by
    apply Polynomial.ringHom_ext
    · intro a
      change scalarToMixed I (algebraMap (Polynomial SlopeField) InterceptField (Polynomial.C a)) =
        slopeToMixed I (Polynomial.aeval (jetForm I) (Polynomial.C a))
      rw [RatFunc.algebraMap_C, Polynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply]
      simp only [slopeToMixed, tensorLift_tmul, map_one, mul_one]
      rfl
    · change scalarToMixed I (algebraMap (Polynomial SlopeField) InterceptField Polynomial.X) =
        slopeToMixed I (Polynomial.aeval (jetForm I) Polynomial.X)
      rw [RatFunc.algebraMap_X, Polynomial.aeval_X, slopeToMixed_form]
private abbrev fibreScalar (I : Ideal Ambient) : InterceptField →+* Fibre I :=
  algebraMap InterceptField (Fibre I)
private abbrev fibreSlope (I : Ideal Ambient) : SlopeRing I →+* Fibre I :=
  Algebra.TensorProduct.includeRight.toRingHom
private abbrev slopeSeed (I : Ideal Ambient) : JetSeedSection I →+* SlopeRing I :=
  Algebra.TensorProduct.includeRight.toRingHom
private abbrev fibreSeed (I : Ideal Ambient) : JetSeedSection I →+* Fibre I :=
  (fibreSlope I).comp (slopeSeed I)
private theorem fibreSlope_scalar (I : Ideal Ambient) (a : SlopeField) :
    fibreSlope I (algebraMap SlopeField (SlopeRing I) a) =
      fibreScalar I (RatFunc.C a) := by
  have h : fibreScalar I (algebraMap (Polynomial SlopeField) InterceptField (Polynomial.C a)) =
      fibreSlope I (algebraMap (Polynomial SlopeField) (SlopeRing I) (Polynomial.C a)) :=
    RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := (Polynomial SlopeField)) (A := InterceptField) (B := SlopeRing I)) (Polynomial.C a)
  rw [RatFunc.algebraMap_C,
    show algebraMap (Polynomial SlopeField) (SlopeRing I) (Polynomial.C a) =
      algebraMap SlopeField (SlopeRing I) a from Polynomial.aeval_C _ _] at h
  exact h.symm
private theorem fibreSeed_scalar (I : Ideal Ambient) (a : SeedField) :
    fibreSeed I (Ideal.Quotient.mk (seedIdeal I) (C a)) =
      fibreScalar I (RatFunc.C (RatFunc.C a)) := by
  have h := RingHom.congr_fun
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := SeedField)
      (A := SlopeField) (B := JetSeedSection I)) a
  change fibreSlope I (Algebra.TensorProduct.includeRight (algebraMap SeedField (JetSeedSection I) a)) = _
  rw [← show Algebra.TensorProduct.includeLeftRingHom (algebraMap SeedField SlopeField a) =
      (Algebra.TensorProduct.includeRight (B := JetSeedSection I) (A := SlopeField))
        (algebraMap SeedField (JetSeedSection I) a) from h]
  exact (fibreSlope_scalar I _).trans (by rw [RatFunc.algebraMap_eq_C])
private theorem fibreSlope_form (I : Ideal Ambient) :
    fibreSlope I (jetForm I) = fibreScalar I RatFunc.X := by
  have h : fibreScalar I (algebraMap (Polynomial SlopeField) InterceptField Polynomial.X) =
      fibreSlope I (algebraMap (Polynomial SlopeField) (SlopeRing I) Polynomial.X) :=
    RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := (Polynomial SlopeField)) (A := InterceptField) (B := SlopeRing I)) Polynomial.X
  rw [RatFunc.algebraMap_X,
    show algebraMap (Polynomial SlopeField) (SlopeRing I) Polynomial.X =
      jetForm I from Polynomial.aeval_X _] at h
  exact h.symm
private abbrev scalarToFibre (I : Ideal Ambient) : SectionField →+* Fibre I :=
  (fibreScalar I).comp coefficients.symm.toRingHom
private def sectionEvalFibre (I : Ideal Ambient) : SectionAmbient →+* Fibre I :=
  eval₂Hom (scalarToFibre I) (fun i => fibreSeed I (seedCoord I i))
private theorem scalarToFibre_seed (I : Ideal Ambient) (i : Fin 2) :
    scalarToFibre I (sliceParameter (![0, 2] i)) =
      fibreScalar I (RatFunc.C (RatFunc.C (generic i))) := by
  change fibreScalar I (coefficients.symm (sliceParameter (![0, 2] i))) = _
  rw [← coefficients_seed i, RingEquiv.symm_apply_apply]
private theorem sectionEvalFibre_base (I : Ideal Ambient) :
    (sectionEvalFibre I).comp sectionBase = (fibreSeed I).comp (seedRestrict I) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change sectionEvalFibre I (MvPolynomial.map (algebraMap FX SectionField) (C a)) =
      fibreSeed I (Ideal.Quotient.mk (seedIdeal I) (MvPolynomial.map (algebraMap FX SeedField) (C a)))
    rw [map_C, map_C, sectionEvalFibre, eval₂Hom_C, fibreSeed_scalar]
    change fibreScalar I (coefficients.symm (algebraMap FX SectionField a)) = _
    rw [← coefficients_ground a, RingEquiv.symm_apply_apply]
  · intro i
    change sectionEvalFibre I (MvPolynomial.map (algebraMap FX SectionField) (MvPolynomial.X i)) =
      fibreSeed I (Ideal.Quotient.mk (seedIdeal I)
        (MvPolynomial.map (algebraMap FX SeedField) (MvPolynomial.X i)))
    rw [map_X, map_X, sectionEvalFibre, eval₂Hom_X']
    rfl
private theorem sectionEvalFibre_seed (I : Ideal Ambient) :
    sectionEvalFibre I sectionSeedLine = 0 := by
  have h : Ideal.Quotient.mk (seedIdeal I) (seedLine 0 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have h₀ : scalarToFibre I (sliceParameter 0) = fibreScalar I (RatFunc.C (RatFunc.C (generic 0))) :=
    scalarToFibre_seed I 0
  have h₂ : scalarToFibre I (sliceParameter 2) = fibreScalar I (RatFunc.C (RatFunc.C (generic 1))) :=
    scalarToFibre_seed I 1
  have h' := congrArg (fibreSeed I) h
  simp only [seedLine, map_add, map_mul, map_sub, map_zero, fibreSeed_scalar] at h'
  simpa only [sectionSeedLine, sectionEvalFibre, map_add, map_mul, map_sub, eval₂Hom_C,
    eval₂Hom_X', h₀, h₂, seedCoord] using h'
private theorem sectionEvalFibre_jet (I : Ideal Ambient) :
    sectionEvalFibre I sectionJetLine = 0 := by
  have h₁ : scalarToFibre I (sliceParameter 1) = fibreScalar I (RatFunc.C RatFunc.X) := by
    change fibreScalar I (coefficients.symm (sliceParameter 1)) = _
    rw [← coefficients_slope, RingEquiv.symm_apply_apply]
  have h₃ : scalarToFibre I (sliceParameter 3) = fibreScalar I RatFunc.X := by
    change fibreScalar I (coefficients.symm (sliceParameter 3)) = _
    rw [← coefficients_intercept, RingEquiv.symm_apply_apply]
  have h := sub_eq_zero.mpr (fibreSlope_form I)
  have hm : jetForm I = slopeSeed I (seedCoord I 2) +
      algebraMap SlopeField (SlopeRing I) RatFunc.X * slopeSeed I (seedCoord I 3) := by
    simp [rationalLine, Algebra.TensorProduct.algebraMap_apply]
  rw [hm, map_add, map_mul, fibreSlope_scalar] at h
  simpa only [sectionJetLine, sectionEvalFibre, map_add, map_mul, map_sub, eval₂Hom_C,
    eval₂Hom_X', h₁, h₃, fibreSeed, RingHom.comp_apply] using h
private def toFibre (I : Ideal Ambient) : OverMixed I →+* Fibre I :=
  Ideal.Quotient.lift (mixedIdeal I) (sectionEvalFibre I) <| by
    change mixedIdeal I ≤ RingHom.ker (sectionEvalFibre I)
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, sectionEvalFibre_base]
      intro p hp
      have hz : Ideal.Quotient.mk (seedIdeal I) (seedBase p) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_sup_left (Ideal.mem_map_of_mem seedBase hp))
      change fibreSeed I (seedRestrict I p) = 0
      exact (congrArg (fibreSeed I) hz).trans (map_zero _)
    · rw [Ideal.span_insert, sup_le_iff]
      exact ⟨(Ideal.span_singleton_le_iff_mem _).mpr (sectionEvalFibre_seed I),
        (Ideal.span_singleton_le_iff_mem _).mpr (sectionEvalFibre_jet I)⟩
private theorem toMixed_scalar (I : Ideal Ambient) (a : InterceptField) :
    toMixed I (fibreScalar I a) = scalarToMixed I a := by
  change toMixed I (a ⊗ₜ[(Polynomial SlopeField)] 1) = _
  simp only [toMixed, tensorLift_tmul, map_one, mul_one]
private theorem toMixed_slope (I : Ideal Ambient) (b : SlopeRing I) :
    toMixed I (fibreSlope I b) = slopeToMixed I b := by
  change toMixed I (1 ⊗ₜ[(Polynomial SlopeField)] b) = _
  simp only [toMixed, tensorLift_tmul, map_one, one_mul]
private theorem slopeToMixed_seed (I : Ideal Ambient) (b : JetSeedSection I) :
    slopeToMixed I (slopeSeed I b) = seedToMixed I b := by
  change slopeToMixed I (1 ⊗ₜ[SeedField] b) = _
  simp only [slopeToMixed, tensorLift_tmul, map_one, one_mul]
private theorem slopeToMixed_scalar (I : Ideal Ambient) (a : SlopeField) :
    slopeToMixed I (algebraMap SlopeField (SlopeRing I) a) = scalarToMixed I (RatFunc.C a) := by
  change slopeToMixed I (a ⊗ₜ[SeedField] 1) = _
  simp only [slopeToMixed, tensorLift_tmul, map_one, mul_one]
  rfl
private theorem toMixed_seed (I : Ideal Ambient) (b : JetSeedSection I) :
    toMixed I (fibreSeed I b) = seedToMixed I b := by
  change toMixed I (fibreSlope I (slopeSeed I b)) = _
  rw [toMixed_slope, slopeToMixed_seed]
private theorem toMixed_coord (I : Ideal Ambient) (i : Fin 4) :
    toMixed I (fibreSeed I (seedCoord I i)) = mixedMk I (MvPolynomial.X i) := by
  rw [toMixed_seed, seedCoord, seedToMixed_mk, seedEvalMixed, eval₂Hom_X']
private theorem toFibre_mk (I : Ideal Ambient) (p : SectionAmbient) :
    toFibre I (mixedMk I p) = sectionEvalFibre I p :=
  rfl
private theorem toFibre_scalar (I : Ideal Ambient) (a : SectionField) :
    toFibre I (algebraMap SectionField (OverMixed I) a) = fibreScalar I (coefficients.symm a) :=
  eval₂Hom_C _ _ _
private theorem toFibre_scalarToMixed (I : Ideal Ambient) (a : InterceptField) :
    toFibre I (scalarToMixed I a) = fibreScalar I a := by
  change toFibre I (algebraMap SectionField (OverMixed I) (coefficients a)) = _
  rw [toFibre_scalar, RingEquiv.symm_apply_apply]
private def fibreEquiv (I : Ideal Ambient) : Fibre I ≃+* OverMixed I :=
  RingEquiv.ofRingHom (toMixed I) (toFibre I)
    (by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change toMixed I (toFibre I (algebraMap SectionField (OverMixed I) a)) =
          algebraMap SectionField (OverMixed I) a
        rw [toFibre_scalar, toMixed_scalar]
        simp [scalarToMixed]
      · intro i
        change toMixed I (toFibre I (mixedMk I (MvPolynomial.X i))) = mixedMk I (MvPolynomial.X i)
        rw [toFibre_mk, sectionEvalFibre, eval₂Hom_X', toMixed_coord])
    (by
      apply Algebra.TensorProduct.ringHom_ext
      · apply RingHom.ext
        intro a
        change toFibre I (toMixed I (fibreScalar I a)) = fibreScalar I a
        rw [toMixed_scalar, toFibre_scalarToMixed]
      · apply Algebra.TensorProduct.ringHom_ext
        · apply RingHom.ext
          intro a
          change toFibre I (toMixed I (fibreSlope I (algebraMap SlopeField (SlopeRing I) a))) = _
          rw [toMixed_slope, slopeToMixed_scalar, toFibre_scalarToMixed]
          exact (fibreSlope_scalar I a).symm
        · apply Ideal.Quotient.ringHom_ext
          apply MvPolynomial.ringHom_ext
          · intro a
            change toFibre I (toMixed I (fibreSeed I (Ideal.Quotient.mk (seedIdeal I) (C a)))) =
              fibreSeed I (Ideal.Quotient.mk (seedIdeal I) (C a))
            rw [toMixed_seed, seedToMixed_mk, seedEvalMixed, eval₂Hom_C, fibreSeed_scalar]
            exact toFibre_scalarToMixed I _
          · intro i
            change toFibre I (toMixed I (fibreSeed I (seedCoord I i))) = fibreSeed I (seedCoord I i)
            rw [toMixed_coord, toFibre_mk, sectionEvalFibre, eval₂Hom_X'])
theorem proof : K1_14_2_2_7_2_2.c3 := by
  intro I
  change Module.finrank InterceptField (Fibre I) = Module.finrank SectionField (OverMixed I)
  apply Algebra.finrank_eq_of_equiv_equiv coefficients (fibreEquiv I)
  apply RingHom.ext
  intro a
  change scalarToMixed I a = toMixed I (fibreScalar I a)
  exact (toMixed_scalar I a).symm
end
end K1_14_2_2_7_2_2_3
end
end

section
section Merged_Fast061
set_option autoImplicit true
section
namespace K1_14_3_4
noncomputable section
open K1 K1_14 K1_14_3 K1_14_3_2 Polynomial
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
def c2 : Prop :=
  ∀ (f : Equation), Irreducible f → 0 < f.natDegree → f.natDegree < p →
    ∃ (g : ClearedEquation) (a : (Polynomial L)), IsClearing f g a ∧
      ProperPair (C f) (graphCutter g) ∧
      RowCaps (C f) ⟨0, f.natDegree, 0, ordinarySeedDegree f⟩ ∧
      RowCaps (graphCutter g) ⟨0, f.natDegree, 1, ordinarySeedDegree f⟩
end
end K1_14_3_4
end
section
namespace K1_14_3_4_2
noncomputable section
open K1 K1_14 K1_14_3 K1_14_3_2 K1_14_3_4 Polynomial
private theorem ordinary_caps (f : Equation) (j : ℕ) :
    RowCaps (C f) ⟨0, f.natDegree, j, ordinarySeedDegree f⟩ := by
  intro v y hv
  cases v with
  | zero =>
    rw [coeff_C_zero] at hv
    change y + 0 ≤ f.natDegree ∧ 0 ≤ j ∧
      (((C f : Jet).coeff 0).coeff y).totalDegree ≤ ordinarySeedDegree f
    rw [coeff_C_zero, Nat.add_zero]
    exact ⟨le_natDegree_of_ne_zero hv, Nat.zero_le j,
      Finset.le_sup (f := fun i => (f.coeff i).totalDegree)
        (Polynomial.mem_support_iff.mpr hv)⟩
  | succ v =>
    rw [coeff_C_succ, coeff_zero] at hv
    exact (hv rfl).elim
theorem proof : K1_14_3_4.c2 := by
  intro f hi hd hp
  obtain ⟨g, a, ha, hproper, _⟩ := K1_14_3R.ordinary_graph f hi hd hp
  refine ⟨g, a, ha, hproper, ordinary_caps f 0, ?_⟩
  change RowCaps (K1_14_3R.chainCutter g) ⟨0, f.natDegree, 1, ordinarySeedDegree f⟩
  exact K1_14_3R.chainCutter_caps_of_dvd hproper.left_ne (ordinary_caps f 1)
    le_rfl (dvd_refl (C f : Jet)) ha
end
end K1_14_3_4_2
end
end Merged_Fast061
end
