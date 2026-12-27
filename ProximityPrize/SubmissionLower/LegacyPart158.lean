-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart149
import ProximityPrize.SubmissionLower.LegacyPart150
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
namespace K1_14_2_3_2
open K1_14_2 K1_14_2_3
def c1 : Prop :=
  ∀ I : Ideal Ambient, I.IsPrime → Nontrivial (JetSeedSection I) →
    IsDomain (JetSeedSection I) ∧
      ∃ (f : PlaneSeedSection (seedImage I) →ₐ[SeedField] RootSeedSection (rootImage I))
        (j : RootSeedSection (rootImage I) →ₐ[SeedField] JetSeedSection I),
        Function.Injective f ∧ Function.Injective j
def c2 : Prop :=
  ∀ I : Ideal Ambient,
    ∃ j : RootYSection (rootImage I) →ₐ[SeedField] JetYSection I, Function.Injective j
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_3.c2 :=
  assemble h1 plane_degree h2
end K1_14_2_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_3_2_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_3 K1_14_2_3_1
open scoped Polynomial
local instance (n : ℕ) (I : Ideal (Raw n)) : CommRing (Polynomial (CoordinateRing I)) :=
  @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private theorem clear_denominator {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    (x : Slice I i j) :
    ∃ (q : (Polynomial (CoordinateRing I))) (d : SeedField), d ≠ 0 ∧
      x * algebraMap SeedField (Slice I i j) d = slopeToSlice I i j q := by
  let : Algebra (MvPolynomial (Fin n) Seeds) (Over n) := MvPolynomial.algebraMvPolynomial
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨g, m⟩, hgm⟩ := IsLocalization.surj
    (M := (nonZeroDivisors Seeds).map (MvPolynomial.C (σ := Fin n))) f
  obtain ⟨d, hd, hdm⟩ := m.property
  let lift : MvPolynomial (Fin n) Seeds →+* (Polynomial (CoordinateRing I)) :=
    MvPolynomial.eval₂Hom (parameterMap I i j) (fun k => Polynomial.C (coord I k))
  have hcomp : (slopeToSlice I i j).comp lift =
      (Ideal.Quotient.mk (sectionIdeal I i j)).comp
        (MvPolynomial.map (algebraMap Seeds SeedField)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lift, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact RingHom.congr_fun (parameter_commutes I i j) a
    · intro k
      simp [lift, slopeToSlice, toSlice, RingHom.comp_apply]
  refine ⟨lift g, algebraMap Seeds SeedField d, ?_, ?_⟩
  · exact fun h => mem_nonZeroDivisors_iff_ne_zero.mp hd
      (IsFractionRing.injective Seeds SeedField (h.trans (map_zero _).symm))
  · have hgm' : f * MvPolynomial.C (algebraMap Seeds SeedField d) =
        MvPolynomial.map (algebraMap Seeds SeedField) g := by
      simpa only [MvPolynomial.algebraMap_def, ← hdm, MvPolynomial.map_C] using hgm
    calc
      _ = Ideal.Quotient.mk (sectionIdeal I i j)
          (f * MvPolynomial.C (algebraMap Seeds SeedField d)) := (map_mul _ _ _).symm
      _ = _ := (congrArg (Ideal.Quotient.mk (sectionIdeal I i j)) hgm').trans
        (RingHom.congr_fun hcomp g).symm
private theorem cancel_denominator {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    {x : Slice I i j} {d : SeedField} (hd : d ≠ 0)
    (h : x * algebraMap SeedField (Slice I i j) d = 0) : x = 0 :=
  ((isUnit_iff_ne_zero.mpr hd).map (algebraMap SeedField (Slice I i j))).mul_right_cancel
    (h.trans (zero_mul _).symm)
private theorem slice_isDomain {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [I.IsPrime] [Nontrivial (Slice I i j)] : IsDomain (Slice I i j) := by
  let : NoZeroDivisors (Slice I i j) := by
    constructor
    intro x y hxy
    obtain ⟨q, d, hd, hq⟩ := clear_denominator I i j x
    obtain ⟨r, e, he, hr⟩ := clear_denominator I i j y
    let d' : Slice I i j := algebraMap SeedField (Slice I i j) d
    let e' : Slice I i j := algebraMap SeedField (Slice I i j) e
    have hqr : slopeToSlice I i j (q * r) = 0 := calc
      _ = slopeToSlice I i j q * slopeToSlice I i j r := map_mul _ q r
      _ = (x * d') * (y * e') := congrArg₂ (· * ·) hq.symm hr.symm
      _ = (x * y) * (d' * e') := mul_mul_mul_comm x d' y e'
      _ = 0 := by rw [hxy, zero_mul]
    have hz : q * r = 0 := slope_injective I i j (hqr.trans (map_zero _).symm)
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (cancel_denominator I i j hd (by simpa only [h, map_zero] using hq))
    · exact Or.inr (cancel_denominator I i j he (by simpa only [h, map_zero] using hr))
  exact NoZeroDivisors.to_isDomain _
private abbrev extendCoeffs (n : ℕ) : Raw n →+* Over n :=
  MvPolynomial.map (algebraMap FX SeedField)
private abbrev contraction {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m)) :
    Ideal (Raw n) :=
  I.comap (MvPolynomial.rename e).toRingHom
private theorem rename_coeffs {n m : ℕ} (e : Fin n → Fin m) :
    ((MvPolynomial.rename e : Over n →ₐ[SeedField] Over m).toRingHom).comp
        (extendCoeffs n) =
      (extendCoeffs m).comp (MvPolynomial.rename e : Raw n →ₐ[FX] Raw m).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [RingHom.comp_apply]
  · intro k
    simp [RingHom.comp_apply]
private theorem sectionIdeal_le {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m))
    (i j : Fin n) :
    sectionIdeal (contraction e I) i j ≤
      (sectionIdeal I (e i) (e j)).comap (MvPolynomial.rename e : Over n →ₐ[SeedField] Over m) := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    change (((MvPolynomial.rename e : Over n →ₐ[SeedField] Over m).toRingHom).comp
      (extendCoeffs n)) p ∈ sectionIdeal I (e i) (e j)
    rw [rename_coeffs]
    exact (show I.map (extendCoeffs m) ≤ sectionIdeal I (e i) (e j) from le_sup_left)
      (Ideal.mem_map_of_mem (extendCoeffs m) hp)
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change MvPolynomial.rename e (seedLine i j) ∈ sectionIdeal I (e i) (e j)
    have h : MvPolynomial.rename e (seedLine i j) = seedLine (e i) (e j) := by
      simp [seedLine]
    rw [h]
    exact (show Ideal.span {seedLine (e i) (e j)} ≤ sectionIdeal I (e i) (e j) from le_sup_right)
      (Ideal.mem_span_singleton_self _)
private def sliceRename {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m))
    (i j : Fin n) : Slice (contraction e I) i j →ₐ[SeedField] Slice I (e i) (e j) :=
  Ideal.quotientMapₐ (sectionIdeal I (e i) (e j)) (MvPolynomial.rename e) (sectionIdeal_le e I i j)
private def quotientRename {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m)) :
    CoordinateRing (contraction e I) →+* CoordinateRing I :=
  Ideal.quotientMap I (MvPolynomial.rename e).toRingHom le_rfl
private theorem slice_slope_commutes {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m))
    (i j : Fin n) :
    (sliceRename e I i j).toRingHom.comp (slopeToSlice (contraction e I) i j) =
      (slopeToSlice I (e i) (e j)).comp (Polynomial.mapRingHom (quotientRename e I)) := by
  apply Polynomial.ringHom_ext
  · intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, slopeToSlice,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_mapRingHom, Polynomial.map_C,
      toSlice, quotientRename, Ideal.quotientMap_mk, sliceRename, Ideal.quotient_map_mkₐ,
      Ideal.Quotient.mkₐ_eq_mk]
    exact congrArg (Ideal.Quotient.mk (sectionIdeal I (e i) (e j)))
      (RingHom.congr_fun (rename_coeffs e) a)
  · simp [slopeToSlice, RingHom.comp_apply]
private theorem sliceRename_injective {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m))
    (i j : Fin n) [I.IsPrime] [Nontrivial (Slice I (e i) (e j))] :
    Function.Injective (sliceRename e I i j) := by
  apply (injective_iff_map_eq_zero (sliceRename e I i j)).mpr
  intro x hx
  obtain ⟨q, d, hd, hq⟩ := clear_denominator (contraction e I) i j x
  have hq' : sliceRename e I i j (slopeToSlice (contraction e I) i j q) = 0 := by
    rw [← hq, map_mul, hx, zero_mul]
  have hs : slopeToSlice I (e i) (e j) (Polynomial.map (quotientRename e I) q) = 0 :=
    (RingHom.congr_fun (slice_slope_commutes e I i j) q).symm.trans hq'
  have hq0 : q = 0 := (Polynomial.map_eq_zero_iff
      (show Function.Injective (quotientRename e I) from Ideal.quotientMap_injective)).mp
    ((injective_iff_map_eq_zero _).mp (slope_injective I (e i) (e j)) _ hs)
  exact cancel_denominator (contraction e I) i j hd (by simpa only [hq0, map_zero] using hq)
theorem proof : K1_14_2_3_2.c1 := by
  intro I hI hJet
  let e : Fin 2 → Fin 3 := Fin.castLE (by decide)
  let t : Fin 3 → Fin 4 := Fin.castLE (by decide)
  let j : K1_14_2.RootSeedSection (rootImage I) →ₐ[SeedField] JetSeedSection I :=
    sliceRename t I 0 1
  have hj : Function.Injective j := @sliceRename_injective 3 4 t I 0 1 hI hJet
  have hRootPrime : (rootImage I).IsPrime := hI.comap rootIncl
  have hRoot : Nontrivial (RootSeedSection (rootImage I)) := by
    let : Nontrivial (JetSeedSection I) := hJet
    exact j.toRingHom.domain_nontrivial
  let f : K1_14_2_3_2.PlaneSeedSection (seedImage I) →ₐ[SeedField] RootSeedSection (rootImage I) :=
    sliceRename e (rootImage I) 0 1
  exact ⟨@slice_isDomain 4 I 0 1 hI hJet, f, j,
    @sliceRename_injective 2 3 e (rootImage I) 0 1 hRootPrime hRoot, hj⟩
end
end K1_14_2_3_2_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1000000
namespace K1_14_2_3_2_2
noncomputable section
open K1_14 K1_14_2
abbrev Raw (n : ℕ) := MvPolynomial (Fin n) FX
abbrev Integral (n : ℕ) := MvPolynomial (Fin n) Seeds
abbrev Over (n : ℕ) := MvPolynomial (Fin n) SeedField
local instance (n : ℕ) (I : Ideal (Raw n)) : CommRing (Polynomial (CoordinateRing I)) :=
  @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
abbrev rawToIntegral (n : ℕ) : Raw n →+* Integral n :=
  MvPolynomial.map MvPolynomial.C
abbrev relation {n : ℕ} (i : Fin n) : Integral n :=
  MvPolynomial.X i - MvPolynomial.C (MvPolynomial.X (1 : Fin 2))
abbrev integralIdeal {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) : Ideal (Integral n) :=
  I.map (rawToIntegral n) ⊔ Ideal.span {relation i}
abbrev integralQuot {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :=
  Integral n ⧸ integralIdeal I i
abbrev coord {n : ℕ} (I : Ideal (Raw n)) (k : Fin n) : CoordinateRing I :=
  Ideal.Quotient.mk I (MvPolynomial.X k)
def parameter {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    Seeds →+* Polynomial (CoordinateRing I) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX (CoordinateRing I)))
    ![Polynomial.X, Polynomial.C (coord I i)]
def eliminate {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    Integral n →+* Polynomial (CoordinateRing I) :=
  MvPolynomial.eval₂Hom (parameter I i) (fun k => Polynomial.C (coord I k))
private theorem eliminate_raw {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    (eliminate I i).comp (rawToIntegral n) = Polynomial.C.comp (Ideal.Quotient.mk I) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [eliminate, parameter]
    rfl
  · intro k
    simp [eliminate]
private def rawQuotToIntegralQuot {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    CoordinateRing I →+* integralQuot I i :=
  Ideal.quotientMap (integralIdeal I i) (rawToIntegral n)
    (Ideal.map_le_iff_le_comap.mp le_sup_left)
private def restore {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    Polynomial (CoordinateRing I) →+* integralQuot I i :=
  Polynomial.eval₂RingHom (rawQuotToIntegralQuot I i)
    (Ideal.Quotient.mk (integralIdeal I i) (MvPolynomial.C (MvPolynomial.X (0 : Fin 2))))
private theorem integral_relation_eq {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    Ideal.Quotient.mk (integralIdeal I i) (MvPolynomial.X i) =
      Ideal.Quotient.mk (integralIdeal I i) (MvPolynomial.C (MvPolynomial.X (1 : Fin 2))) := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact (show Ideal.span {relation i} ≤ integralIdeal I i from le_sup_right)
    (Ideal.mem_span_singleton_self _)
private theorem restore_eliminate {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    (restore I i).comp (eliminate I i) = Ideal.Quotient.mk (integralIdeal I i) := by
  apply MvPolynomial.ringHom_ext
  · intro s
    have h : (restore I i).comp (parameter I i) =
        (Ideal.Quotient.mk (integralIdeal I i)).comp MvPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [parameter, restore, rawQuotToIntegralQuot, MvPolynomial.algebraMap_eq]
      · intro k
        fin_cases k
        · simp [parameter, restore]
        · simpa [parameter, restore, rawQuotToIntegralQuot] using integral_relation_eq I i
    simpa [eliminate] using RingHom.congr_fun h s
  · intro k
    simp [eliminate, restore, rawQuotToIntegralQuot]
theorem mem_integralIdeal_iff {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) (f : Integral n) :
    f ∈ integralIdeal I i ↔ eliminate I i f = 0 := by
  constructor
  · change f ∈ integralIdeal I i → f ∈ RingHom.ker (eliminate I i)
    apply (show integralIdeal I i ≤ RingHom.ker (eliminate I i) from ?_)
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro p hp
      change ((eliminate I i).comp (rawToIntegral n)) p = 0
      rw [eliminate_raw]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    · rintro p (rfl : p = relation i)
      simp [eliminate, parameter, RingHom.mem_ker]
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← restore_eliminate I i]
    simp [h]
end
end K1_14_2_3_2_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1000000
namespace K1_14_2_3_2_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_3
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
local instance (n : ℕ) (I : Ideal (Raw n)) : CommRing (Polynomial (CoordinateRing I)) :=
  @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private abbrev keep : Fin 3 → Fin 4 := Fin.castLE (by decide : 3 ≤ 4)
private abbrev incl (R : Type) [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.rename keep
private abbrev extendCoeffs (n : ℕ) : Raw n →+* Over n :=
  MvPolynomial.map (algebraMap FX SeedField)
private abbrev localize (n : ℕ) : Integral n →+* Over n :=
  algebraMap (Integral n) (Over n)
private abbrev denominators (n : ℕ) : Submonoid (Integral n) :=
  (nonZeroDivisors Seeds).map MvPolynomial.C
private abbrev sectionIdeal {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) : Ideal (Over n) :=
  I.map (extendCoeffs n) ⊔ Ideal.span {ySection i}
private theorem map_integralIdeal {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    (integralIdeal I i).map (localize n) = sectionIdeal I i := by
  rw [integralIdeal, Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  have h : (localize n).comp (rawToIntegral n) = extendCoeffs n := by
    have hbase : (algebraMap Seeds SeedField).comp (MvPolynomial.C : FX →+* Seeds) =
        algebraMap FX SeedField :=
      (IsScalarTower.algebraMap_eq FX Seeds SeedField).symm
    apply RingHom.ext
    intro f
    change MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.map MvPolynomial.C f) =
      MvPolynomial.map (algebraMap FX SeedField) f
    rw [MvPolynomial.map_map, hbase]
  rw [h]
  have hr : localize n (relation i) = ySection i := by
    change MvPolynomial.map (algebraMap Seeds SeedField) (relation i) = ySection i
    simp only [relation, ySection, map_sub, MvPolynomial.map_X, MvPolynomial.map_C, generic]
  rw [hr]
private def rawToJet (I : Ideal Ambient) : CoordinateRing (rootImage I) →+* CoordinateRing I :=
  Ideal.quotientMap I rootIncl le_rfl
private theorem rawToJet_injective (I : Ideal Ambient) : Function.Injective (rawToJet I) :=
  Ideal.quotientMap_injective
private theorem rawToJet_coord (I : Ideal Ambient) (k : Fin 3) :
    rawToJet I (coord (rootImage I) k) = coord I (keep k) := by
  simp [rawToJet, rootIncl]
private theorem eliminate_incl (I : Ideal Ambient) :
    (eliminate I 2).comp (incl Seeds).toRingHom =
      (Polynomial.mapRingHom (rawToJet I)).comp (eliminate (rootImage I) 2) := by
  have hp : (Polynomial.mapRingHom (rawToJet I)).comp (parameter (rootImage I) 2) =
      parameter I 2 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [parameter, rawToJet, rootIncl, MvPolynomial.algebraMap_eq]
      rfl
    · intro k
      fin_cases k
      · simp [parameter]
      · simpa [parameter, show keep (2 : Fin 3) = (2 : Fin 4) from rfl] using
          congrArg Polynomial.C (rawToJet_coord I 2)
  apply MvPolynomial.ringHom_ext
  · intro s
    simpa [eliminate] using (RingHom.congr_fun hp s).symm
  · intro k
    simpa [eliminate] using (congrArg Polynomial.C (rawToJet_coord I k)).symm
private theorem integral_mem_of_incl (I : Ideal Ambient) (f : Integral 3)
    (hf : incl Seeds f ∈ integralIdeal I 2) : f ∈ integralIdeal (rootImage I) 2 := by
  rw [mem_integralIdeal_iff] at hf ⊢
  have h := RingHom.congr_fun (eliminate_incl I) f
  exact (Polynomial.map_eq_zero_iff (rawToJet_injective I)).mp (h.symm.trans hf)
private theorem localize_incl (f : Integral 3) :
    incl SeedField (localize 3 f) = localize 4 (incl Seeds f) :=
  (MvPolynomial.map_rename (algebraMap Seeds SeedField) keep f).symm
private theorem section_le (I : Ideal Ambient) :
    sectionIdeal (rootImage I) 2 ≤ (sectionIdeal I 2).comap (incl SeedField).toRingHom := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    change incl SeedField (extendCoeffs 3 p) ∈ sectionIdeal I 2
    rw [← MvPolynomial.map_rename]
    exact (show I.map (extendCoeffs 4) ≤ sectionIdeal I 2 from le_sup_left)
      (Ideal.mem_map_of_mem (extendCoeffs 4) hp)
  · rintro q (rfl : q = ySection (2 : Fin 3))
    change incl SeedField (ySection (2 : Fin 3)) ∈ sectionIdeal I 2
    have hy : incl SeedField (ySection (2 : Fin 3)) = ySection (2 : Fin 4) := by
      simp [ySection, show keep (2 : Fin 3) = (2 : Fin 4) from rfl]
    rw [hy]
    exact (show Ideal.span {ySection (2 : Fin 4)} ≤ sectionIdeal I 2 from le_sup_right)
      (Ideal.mem_span_singleton_self _)
private theorem localized_mem_of_incl (I : Ideal Ambient) (f : Integral 3)
    (hf : localize 4 (incl Seeds f) ∈ sectionIdeal I 2) :
    localize 3 f ∈ sectionIdeal (rootImage I) 2 := by
  rw [← map_integralIdeal] at hf ⊢
  obtain ⟨_, ⟨d, hd, rfl⟩, hmem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (denominators 4)
      (Over 4) (integralIdeal I 2) (incl Seeds f)).mp hf
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (denominators 3)]
  refine ⟨MvPolynomial.C d, Submonoid.mem_map_of_mem _ hd, ?_⟩
  apply integral_mem_of_incl I
  simpa only [map_mul, MvPolynomial.rename_C] using hmem
private theorem section_mem_of_incl (I : Ideal Ambient) (f : Over 3)
    (hf : incl SeedField f ∈ sectionIdeal I 2) :
    f ∈ sectionIdeal (rootImage I) 2 := by
  obtain ⟨⟨g, m⟩, hm⟩ := IsLocalization.surj
    (M := denominators 3) f
  obtain ⟨d, hd, hdm⟩ := m.property
  have heq : f * MvPolynomial.C (algebraMap Seeds SeedField d) = localize 3 g := by
    simpa only [← hdm, MvPolynomial.algebraMap_def, MvPolynomial.map_C] using hm
  have hg : localize 4 (incl Seeds g) ∈ sectionIdeal I 2 := by
    rw [← localize_incl, ← heq, map_mul]
    exact Ideal.mul_mem_right _ _ hf
  have hu : IsUnit (MvPolynomial.C (σ := Fin 3) (algebraMap Seeds SeedField d)) :=
    (IsLocalization.map_units SeedField (⟨d, hd⟩ : nonZeroDivisors Seeds)).map MvPolynomial.C
  apply (Ideal.mul_unit_mem_iff_mem _ hu).mp
  rw [heq]
  exact localized_mem_of_incl I g hg
private def toJet (I : Ideal Ambient) : RootYSection (rootImage I) →ₐ[SeedField] JetYSection I :=
  Ideal.quotientMapₐ (sectionIdeal I 2) (incl SeedField) (section_le I)
theorem proof : K1_14_2_3_2.c2 := by
  intro I
  refine ⟨toJet I, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply section_mem_of_incl I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [toJet, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk] using hx
end
end K1_14_2_3_2_2
end
section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
namespace K1_14_2_1_1
noncomputable section
open K1_14 K1_14_2 Polynomial
abbrev OtherSeed := MvPolynomial (Fin 1) FX
abbrev Fixed := Polynomial (Polynomial OtherSeed)
private def seedPerm (i : Fin 2) : Fin 2 ≃ Fin 2 := Equiv.swap i 0
private theorem seedPerm_active (i : Fin 2) : seedPerm i i = 0 :=
  Equiv.swap_apply_left i 0
private def seedView (i : Fin 2) : Seeds ≃ₐ[FX] Polynomial OtherSeed :=
  (MvPolynomial.renameEquiv FX (seedPerm i)).trans (MvPolynomial.finSuccEquiv FX 1)
private theorem seedView_degree (i : Fin 2) (f : Seeds) :
    (seedView i f).natDegree = f.degreeOf i := by
  change (MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.rename (seedPerm i) f)).natDegree = _
  rw [MvPolynomial.natDegree_finSuccEquiv, ← seedPerm_active i]
  exact MvPolynomial.degreeOf_rename_of_injective (seedPerm i).injective i
private theorem seedView_C (i : Fin 2) (a : FX) :
    seedView i (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  change MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.rename (seedPerm i) (MvPolynomial.C a)) = _
  rw [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
  rfl
private theorem seedView_X (i j : Fin 2) :
    seedView i (MvPolynomial.X j) =
      if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X 0) := by
  change MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.rename (seedPerm i) (MvPolynomial.X j)) = _
  rw [MvPolynomial.rename_X]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, seedPerm_active, MvPolynomial.finSuccEquiv_X_zero]
  · have hj : seedPerm i j ≠ 0 := by
      intro hz
      exact h ((seedPerm i).injective (hz.trans (seedPerm_active i).symm))
    have h1 : seedPerm i j = (0 : Fin 1).succ := by
      apply Fin.ext
      have hjv : (seedPerm i j).val ≠ 0 := fun hz => hj (Fin.ext hz)
      have hb := (seedPerm i j).isLt
      change (seedPerm i j).val = 1
      omega
    rw [ite_eq_right h, h1, MvPolynomial.finSuccEquiv_X_succ]
private theorem seedView_translate (i : Fin 2) (f : Seeds) :
    (translateSeed i f).map (seedView i).toRingHom =
      taylor (Polynomial.X : Polynomial OtherSeed) ((seedView i f).map Polynomial.C) := by
  let lhs := (mapRingHom (seedView i).toRingHom).comp (translateSeed i)
  let rhs := (taylorAlgHom (Polynomial.X : Polynomial OtherSeed)).toRingHom.comp
    ((mapRingHom (Polynomial.C : OtherSeed →+* Polynomial OtherSeed)).comp
      (seedView i).toRingHom)
  suffices h : lhs = rhs from RingHom.congr_fun h f
  apply MvPolynomial.ringHom_ext
  · intro a
    change (translateSeed i (MvPolynomial.C a)).map (seedView i).toRingHom =
      taylor _ ((seedView i (MvPolynomial.C a)).map Polynomial.C)
    simp [translateSeed, seedView_C]
  · intro j
    change (translateSeed i (MvPolynomial.X j)).map (seedView i).toRingHom =
      taylor _ ((seedView i (MvPolynomial.X j)).map Polynomial.C)
    by_cases h : j = i
    · simp [translateSeed, seedView_X, h]
      try ring
    · simp [translateSeed, seedView_X, h]
private theorem seedView_coeff_translate (i : Fin 2) (r : ℕ) (f : Seeds) :
    seedView i ((translateSeed i f).coeff r) = hasseDeriv r (seedView i f) := by
  calc
    _ = ((translateSeed i f).map (seedView i).toRingHom).coeff r := (coeff_map _ _).symm
    _ = _ := by rw [seedView_translate, taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X]
private theorem swapped_coeff {A : Type*} [CommSemiring A]
    (F : Polynomial (Polynomial A)) (i j : ℕ) :
    ((Bivariate.swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add P Q hp hq => simp [hp, hq]
  | monomial n P =>
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;> simp [Polynomial.coeff_monomial, hi, hj]
def view (i : Fin 2) : Jet ≃+* Polynomial Fixed :=
  let inner := ((Polynomial.mapEquiv (seedView i).toRingEquiv).trans
    (Bivariate.swap (R := OtherSeed)).toRingEquiv)
  (Polynomial.mapEquiv inner).trans (Bivariate.swap (R := Polynomial OtherSeed)).toRingEquiv
private theorem view_coeff (i : Fin 2) (F : Jet) (n j k : ℕ) :
    (((view i F).coeff n).coeff j).coeff k = (seedView i ((F.coeff j).coeff k)).coeff n := by
  let inner := ((Polynomial.mapEquiv (seedView i).toRingEquiv).trans
    (Bivariate.swap (R := OtherSeed)).toRingEquiv)
  change (((Bivariate.swap (F.map inner.toRingHom)).coeff n).coeff j).coeff k = _
  rw [swapped_coeff, coeff_map]
  change ((Bivariate.swap ((F.coeff j).map (seedView i).toRingHom)).coeff n).coeff k = _
  rw [swapped_coeff, coeff_map]
  rfl
private theorem coeff_sum_monomial_map {A B : Type*} [Semiring A] [Semiring B]
    (F : Polynomial A) (f : A → B) (h0 : f 0 = 0) (n : ℕ) :
    (F.sum fun k c => monomial k (f c)).coeff n = f (F.coeff n) := by
  classical
  rw [coeff_sum, Polynomial.sum, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    simp [coeff_monomial, Finsupp.single_apply, hkn]
  · intro hn
    rw [notMem_support_iff.mp hn, h0, monomial_zero_right, coeff_zero]
private theorem seedHasse_coeff (i : Fin 2) (r : ℕ) (F : Jet) (j k : ℕ) :
    ((seedHasse i r F).coeff j).coeff k = (translateSeed i ((F.coeff j).coeff k)).coeff r := by
  unfold seedHasse
  rw [coeff_sum_monomial_map, coeff_sum_monomial_map]
  · simp
  · simp
theorem view_seedHasse (i : Fin 2) (r : ℕ) (F : Jet) :
    view i (seedHasse i r F) = hasseDeriv r (view i F) := by
  refine Polynomial.ext fun n => Polynomial.ext fun j => Polynomial.ext fun k => ?_
  rw [view_coeff, seedHasse_coeff, seedView_coeff_translate, hasseDeriv_coeff]
  simp only [hasseDeriv_coeff, coeff_natCast_mul, view_coeff]
theorem view_degree_le (i : Fin 2) (F : Jet) (U : ℕ)
    (hbound : ∀ j k, ((F.coeff j).coeff k).totalDegree ≤ U) :
    (view i F).natDegree ≤ U := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  refine Polynomial.ext fun j => Polynomial.ext fun k => ?_
  rw [view_coeff]
  simp only [Polynomial.coeff_zero]
  apply coeff_eq_zero_of_natDegree_lt
  rw [seedView_degree]
  exact ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (hbound j k)).trans_lt hn
theorem exists_view_degree_pos (F : Jet) (hf : UsesSeed F) :
    ∃ i : Fin 2, 0 < (view i F).natDegree := by
  obtain ⟨j, k, h⟩ := hf
  obtain ⟨d, hd, hp⟩ := Finset.lt_sup_iff.mp h
  obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
    by_contra! hzero
    have hz : d = 0 := Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hzero i)
    simp [hz] at hp
  have hseed : 0 < (seedView i ((F.coeff j).coeff k)).natDegree := by
    rw [seedView_degree]
    exact hi.trans_le (MvPolynomial.monomial_le_degreeOf i hd)
  refine ⟨i, hseed.trans_le (le_natDegree_of_ne_zero ?_)⟩
  intro hz
  have hc := view_coeff i F (seedView i ((F.coeff j).coeff k)).natDegree j k
  rw [hz, Polynomial.coeff_zero, Polynomial.coeff_zero] at hc
  have hn : seedView i ((F.coeff j).coeff k) ≠ 0 := by
    intro hn
    simp [hn] at hseed
  exact (leadingCoeff_ne_zero.mpr hn) hc.symm
end
end K1_14_2_1_1
end
section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
namespace K1_14_2_1_1
noncomputable section
open K1 K1_14 Polynomial
theorem dvd_pow_of_dvd_hasse {A : Type*} [CommRing A] {g f : Polynomial A}
    (hg : Prime g) (hd : ¬ g ∣ g.derivative) (e : ℕ)
    (hall : ∀ r < e, g ∣ hasseDeriv r f) : g ^ e ∣ f := by
  let I : Ideal (Polynomial A) := Ideal.span ({g} : Set (Polynomial A))
  let : I.IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  let q := Ideal.Quotient.mk I
  have hq (s : Polynomial A) : q s = 0 ↔ g ∣ s :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let shift : Polynomial A →+* Polynomial (Polynomial A ⧸ I) :=
    (taylorAlgHom (q Polynomial.X)).toRingHom.comp (mapRingHom (q.comp Polynomial.C))
  have hcoeff (s : Polynomial A) (r : ℕ) :
      (shift s).coeff r = q (hasseDeriv r s) := by
    change (taylor (q Polynomial.X) (s.map (q.comp Polynomial.C))).coeff r = _
    rw [taylor_coeff, hasseDeriv_map, eval_map, ← Polynomial.hom_eval₂, eval₂_C_X]
  have hzero (s : Polynomial A) : (shift s).coeff 0 = q s := by
    rw [hcoeff, hasseDeriv_zero']
  have hone : (shift g).coeff 1 ≠ 0 := by
    rw [hcoeff, hasseDeriv_one']
    exact mt (hq _).mp hd
  obtain ⟨T, hT⟩ : (Polynomial.X : Polynomial (Polynomial A ⧸ I)) ∣ shift g := by
    rw [Polynomial.X_dvd_iff, hzero]
    exact (hq g).mpr (dvd_refl g)
  have hT0 : T.coeff 0 ≠ 0 := by
    rw [hT, Polynomial.coeff_X_mul T 0] at hone
    exact hone
  have horder (a : ℕ) (s : Polynomial A) :
      (shift (g ^ a * s)).coeff a = T.coeff 0 ^ a * (shift s).coeff 0 := by
    rw [map_mul, map_pow, hT, mul_pow]
    have hprod : (Polynomial.X ^ a * T ^ a) * shift s =
        (T ^ a * shift s) * Polynomial.X ^ a := by ac_rfl
    rw [hprod]
    calc
      _ = (T ^ a * shift s).coeff 0 := by
        simpa only [Nat.zero_add] using Polynomial.coeff_mul_X_pow (T ^ a * shift s) a 0
      _ = _ := by
        change constantCoeff (T ^ a * shift s) = constantCoeff T ^ a * constantCoeff (shift s)
        rw [map_mul, map_pow]
  induction e with
  | zero => simp
  | succ a ih =>
    obtain ⟨s, hs⟩ := ih (fun r hr => hall r (Nat.lt_succ_of_lt hr))
    have hz := (hq _).mpr (hall a (Nat.lt_succ_self a))
    rw [hs, ← hcoeff, horder, hzero] at hz
    have hdiv := (hq s).mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hT0))
    obtain ⟨t, ht⟩ := hdiv
    exact ⟨t, by rw [hs, ht, pow_succ, mul_assoc]⟩
theorem derivative_not_dvd {A : Type*} [CommRing A] [IsDomain A] {q : ℕ} [CharP A q]
    (g : Polynomial A) (hpos : 0 < g.natDegree) (hsmall : g.natDegree < q) :
    ¬ g ∣ g.derivative := by
  have hc : (g.natDegree : A) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff A q _).mp hz))
  have hlead : g.leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro hz
    simp [hz] at hpos
  have hcoeff : g.derivative.coeff (g.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]
    exact mul_ne_zero hlead hc
  have hn : g.derivative ≠ 0 := by
    intro hz
    exact hcoeff (by simp [hz])
  intro hdiv
  exact (not_le_of_gt (natDegree_derivative_lt hpos.ne')) (natDegree_le_of_dvd hdiv hn)
theorem proof : K1_14_2_1.c1 := by
  intro G P R U e hG _ hmove hP hGP hsmall hcaps hhasse
  obtain ⟨i, hpos⟩ := exists_view_degree_pos G hmove
  have hbound : (view i G).natDegree < p :=
    ((natDegree_le_of_dvd ((map_dvd_iff (view i)).mpr hGP)
      ((view i).map_ne_zero_iff.mpr hP)).trans (view_degree_le i P U hcaps)).trans_lt hsmall
  let : CharP FX p := charP_of_injective_ringHom seedEmbedding.injective p
  let : CharP OtherSeed p := charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 1) FX) p
  have hirr : Irreducible (view i G) := (MulEquiv.irreducible_iff (view i)).mpr hG
  have hprime : Prime (view i G) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  apply (map_dvd_iff (view i)).mp
  rw [map_pow]
  apply dvd_pow_of_dvd_hasse hprime (derivative_not_dvd _ hpos hbound)
  intro r hr
  rw [← view_seedHasse]
  exact (map_dvd_iff (view i)).mpr (hhasse i r hr)
end
end K1_14_2_1_1
end
section
namespace K1_14_3R_1
open K1_14_3 Polynomial
theorem fibre_pow_of_hasse (F : FibreJet) (y v : SeedClosure) (k : ℕ)
    (h : ∀ a b : ℕ, a + b < k →
      (hasseDeriv a ((hasseDeriv b F).eval (C v))).eval y = 0) :
    F ∈ fibrePoint y v ^ k := by
  let I := fibrePoint y v
  let yDiff := Polynomial.X (R := SeedClosure) - C y
  let vDiff := Polynomial.X (R := Polynomial SeedClosure) - C (C v)
  have hY : C yDiff ∈ I := Ideal.subset_span (by simp [yDiff])
  have hV : vDiff ∈ I := Ideal.subset_span (by simp [vDiff])
  suffices hsum : (taylor (C v) F).sum (fun b B => C B * vDiff ^ b) ∈ I ^ k by
    simpa only [vDiff, sum_taylor_eq] using hsum
  unfold Polynomial.sum
  apply Ideal.sum_mem
  intro b _
  let B := (taylor (C v) F).coeff b
  change C B * vDiff ^ b ∈ I ^ k
  have hB : (taylor y B).sum (fun a c => C c * yDiff ^ a) = B :=
    sum_taylor_eq B y
  rw [← hB]
  unfold Polynomial.sum
  rw [map_sum, Finset.sum_mul]
  apply Ideal.sum_mem
  intro a _
  rw [map_mul, map_pow, mul_assoc]
  by_cases hab : a + b < k
  · have hc : (taylor y B).coeff a = 0 := by
      simpa only [B, taylor_coeff] using h a b hab
    simp [hc]
  · apply Ideal.mul_mem_left
    apply Ideal.pow_le_pow_right (le_of_not_gt hab)
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hY a) (Ideal.pow_mem_pow hV b)
end K1_14_3R_1
end
end
