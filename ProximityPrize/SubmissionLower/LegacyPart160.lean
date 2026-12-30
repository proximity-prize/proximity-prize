import ProximityPrize.SubmissionLower.LegacyPart149
import ProximityPrize.SubmissionLower.LegacyPart154
import ProximityPrize.SubmissionLower.SliceEmbeddings
import ProximityPrize.SubmissionLower.LegacyPart156
import ProximityPrize.SubmissionLower.LegacyPart157

section PackLegacyPart158
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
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
end PackLegacyPart158

section PackLegacyPart160
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
-- Source module LegacyPart159
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_3R_1
noncomputable section
open K1 K1_14 K1_14_3 K1_14_2_6_2
private theorem partial_commute (i j : Fin 4) :
    Function.Commute (coordDeriv i) (coordDeriv j) := by
  intro Q
  by_cases hij : i = j
  · subst j
    rfl
  apply MvPolynomial.ext
  intro d
  simp only [coordDeriv, MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply,
    ite_eq_right hij, ite_eq_right (Ne.symm hij), add_zero]
  rw [add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1)]
  ring
private theorem reverse_seed_contact {q : Surface} {P : Jet} {k : ℕ}
    {y v : SeedClosure} (hyv : OnSeedFibre q y v) (hk : k < p)
    (h : ∀ a b : ℕ, a + b < k → seedHasse 1 b (seedHasse 0 a P) ∈ q.asIdeal) :
    K1_14_2_6.HasSeedContact (RingHom.ker (K1_14_2_6.genericSeedPoint y v)) P k := by
  let T := K1_14_2.toJet
  let g := K1_14_2_6.genericSeedPoint y v
  have iter0 (r : ℕ) (Q : Jet) : (coordDeriv 0)^[r] (T Q) =
      r.factorial • T (seedHasse 0 r Q) := seed_iter 0 r Q
  have iter1 (r : ℕ) (Q : Jet) : (coordDeriv 1)^[r] (T Q) =
      r.factorial • T (seedHasse 1 r Q) := seed_iter 1 r Q
  have scale (i : Fin 4) (n r : ℕ) (Q : K1_14_2.Ambient) :
      (coordDeriv i)^[r] (n • Q) = n • (coordDeriv i)^[r] Q := by
    have hcomm : Function.Commute (coordDeriv i) (fun A : K1_14_2.Ambient => n • A) :=
      fun A => map_nsmul (MvPolynomial.pderiv (R := FX) i) n A
    exact (hcomm.iterate_left r) Q
  intro a b hab
  have hforward : T (seedHasse 1 b (seedHasse 0 a P)) ∈ RingHom.ker g := by
    change seedHasse 1 b (seedHasse 0 a P) ∈ (RingHom.ker g).comap T
    rw [seed_chart_ker hyv]
    exact h a b hab
  have hcomm := ((partial_commute 0 1).iterate_iterate a b) (T P)
  change (coordDeriv 0)^[a] ((coordDeriv 1)^[b] (T P)) =
    (coordDeriv 1)^[b] ((coordDeriv 0)^[a] (T P)) at hcomm
  have hleft : (coordDeriv 0)^[a] ((coordDeriv 1)^[b] (T P)) =
      b.factorial • a.factorial • T (seedHasse 0 a (seedHasse 1 b P)) := by
    rw [iter1, scale, iter0]
  have hright : (coordDeriv 1)^[b] ((coordDeriv 0)^[a] (T P)) =
      a.factorial • b.factorial • T (seedHasse 1 b (seedHasse 0 a P)) := by
    rw [iter0, scale, iter1]
  have he := congrArg g (hleft.symm.trans (hcomm.trans hright))
  simp only [map_nsmul, RingHom.mem_ker.mp hforward, nsmul_zero] at he
  let : CharP SeedClosure p :=
    charP_of_injective_ringHom (algebraMap K SeedClosure).injective p
  have hp := CharP.char_is_prime_of_two_le K p (by decide)
  have hfac (n : ℕ) (hn : n < p) : (n.factorial : SeedClosure) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hn)
      (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff SeedClosure p _).mp hz))
  simp only [nsmul_eq_mul] at he
  exact RingHom.mem_ker.mpr
    ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hfac b (by omega)))).resolve_left
      (hfac a (by omega)))
theorem proof : K1_14_3R.c1 := by
  intro q P k hq hk hP y v hyv
  let I := RingHom.ker (K1_14_2_6.genericSeedPoint y v)
  have hjet : K1_14_2_6.HasJetContact P y v k :=
    K1_14_2_6_2.proof I (jet_chart hq hyv) P k hk (reverse_seed_contact hyv hk hP) y v rfl
  exact fibre_pow_of_hasse (fibreRow P) y v k hjet
end
end K1_14_3R_1
end
end

section
section Merged_PortHighFinish
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 900000
namespace P0_10R.Bridge
noncomputable section
open Polynomial
open P0 (p)
open K1_14 (Banks Shape Jet Equation Seeds FX seedHasse)
open K1_14_2 (Ambient toJet FibreRing mapGenericSeed mapGenericJets eval_toJet generic)
open K1_14_2_2 (Active dual)
open K1_14_3 (Surface Parent SeedClosure SeedField JetField JetClosure JetPlane seedFibreEval seedGeneric jetGeneric fixedEmbedding OrderAt ProjectedProduct)
open K1_14_2_6 (genericSeedPoint genericJetPoint)
open K1_14_2_2_4_1 (ambientToJet toJet_equiv)
open K1_14_2_6_1 (fibreHom seedMap jetMap seedPoint jetPoint)
open K1_14_3R_1 (seed_chart toJet_C toJet_y toJet_v toJet_seed jetCoordinates fractionCoordinates generic_C generic_Y generic_V seedGeneric_C)
def surfaceOf (I : Ideal Ambient) (hI : I.IsPrime) : Surface :=
  ⟨I.comap toJet, hI.comap _⟩
private theorem fixed_chart (a b : SeedClosure) :
    (genericJetPoint a b).comp (toJet.comp fixedEmbedding) =
      seedGeneric.comp jetCoordinates.symm.toRingHom := by
  have hV : ((genericJetPoint a b).comp (toJet.comp fixedEmbedding)) (Polynomial.X (R := (Polynomial FX))) =
      (seedGeneric.comp jetCoordinates.symm.toRingHom) Polynomial.X := by
    simp [fixedEmbedding, generic_V, toJet_v, genericJetPoint, seedGeneric, generic]
  apply Polynomial.ringHom_ext' _ hV
  have hY : (((genericJetPoint a b).comp (toJet.comp fixedEmbedding)).comp C)
      (Polynomial.X (R := FX)) =
      ((seedGeneric.comp jetCoordinates.symm.toRingHom).comp C) Polynomial.X := by
    simp [fixedEmbedding, generic_Y, toJet_y, genericJetPoint, seedGeneric, generic]
  apply Polynomial.ringHom_ext' _ hY
  ext x
  simp [fixedEmbedding, generic_C, toJet_C, genericJetPoint, seedGeneric_C]
private theorem surface_height {I : Ideal Ambient} (hI : I.IsPrime) (hh : I.height = 2) :
    (surfaceOf I hI).asIdeal.height = 2 := by
  change (I.comap toJet).height = 2
  rw [toJet_equiv]
  exact (ambientToJet.symm.height_comap I).trans hh
private theorem seed_side_of_active {I : Ideal Ambient} (hI : Active I) :
    ∃ y v, K1_14_3.OnSeedFibre (surfaceOf I hI.prime) y v ∧
      IsSeparable SeedField y ∧ IsSeparable SeedField v := by
  obtain ⟨f, hf, hsep⟩ := @fibreHom mapGenericSeed _ seedMap I hI.prime
    hI.seed_finite hI.seed_size.1 hI.seed_size.2
  refine ⟨f (MvPolynomial.X 0), f (MvPolynomial.X 1), ?_, hsep _, hsep _⟩
  unfold K1_14_3.OnSeedFibre
  rw [← seed_chart, ← RingHom.comap_ker, seedPoint, hf]
  rfl
private theorem jet_side_transport {I : Ideal Ambient} (hI : I.IsPrime)
    (a b : SeedClosure) (hjker : RingHom.ker (genericJetPoint a b) = I)
    (ha : IsSeparable SeedField a) (hb : IsSeparable SeedField b) :
    ∃ g : Jet →+* JetClosure,
      g.comp fixedEmbedding = jetGeneric ∧ RingHom.ker g = (surfaceOf I hI).asIdeal ∧
      ∀ i : Fin 2, IsSeparable JetField (g (C (C (MvPolynomial.X i)))) := by
  let e := fractionCoordinates.symm
  let top : JetField →+* JetClosure := algebraMap JetField JetClosure
  let : Algebra SeedField JetClosure := (top.comp e.toRingHom).toAlgebra
  let l : SeedClosure →ₐ[SeedField] JetClosure :=
    IsAlgClosed.lift (R := SeedField) (S := SeedClosure) (M := JetClosure)
  let F := l.toRingHom.comp ((genericJetPoint a b).comp toJet)
  have hscalar (x : SeedField) :
      l (algebraMap SeedField SeedClosure x) = algebraMap JetField JetClosure (e x) := by
    exact l.commutes x
  refine ⟨F, ?_, ?_, ?_⟩
  · apply RingHom.ext
    intro x
    change l ((genericJetPoint a b).comp (toJet.comp fixedEmbedding) x) = _
    rw [fixed_chart, RingHom.comp_apply]
    change l (algebraMap SeedField SeedClosure (algebraMap Seeds SeedField
      (jetCoordinates.symm x))) = _
    rw [hscalar]
    change top (e (algebraMap Seeds SeedField (jetCoordinates.symm x))) =
      top (algebraMap JetPlane JetField x)
    apply congrArg top
    apply fractionCoordinates.injective
    rw [RingEquiv.apply_symm_apply]
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := JetPlane)
      (K := JetField) (B := Seeds) (L := SeedField) jetCoordinates.symm x).symm
  · change RingHom.ker (l.toRingHom.comp ((genericJetPoint a b).comp toJet)) = _
    rw [RingHom.ker_comp_of_injective _ l.injective, ← RingHom.comap_ker, hjker]
    rfl
  · have hs (x : SeedClosure) (hx : IsSeparable SeedField x) : IsSeparable JetField (l x) := by
      have hx' : (minpoly SeedField x).Separable := hx
      apply (hx'.map (f := e.toRingHom)).of_dvd
      apply minpoly.dvd
      rw [aeval_def, Polynomial.eval₂_map]
      change (minpoly SeedField x).eval₂ (algebraMap SeedField JetClosure) (l x) = 0
      rw [← aeval_def, aeval_algHom_apply l, minpoly.aeval, map_zero]
    intro i
    fin_cases i
    · change IsSeparable JetField (l ((genericJetPoint a b) (toJet (C (C (MvPolynomial.X 0))))))
      rw [toJet_seed]
      simpa [genericJetPoint] using hs a ha
    · change IsSeparable JetField (l ((genericJetPoint a b) (toJet (C (C (MvPolynomial.X 1))))))
      rw [toJet_seed]
      simpa [genericJetPoint] using hs b hb
theorem parent_of_dual {I : Ideal Ambient} (hI : Active I) (hh : I.height = 2) (hj : dual I) :
    Parent (surfaceOf I hI.prime) := by
  obtain ⟨g, hg, hsep⟩ := @fibreHom mapGenericJets _ jetMap I hI.prime hI.jet_finite hj hI.jet_lt
  have hker : RingHom.ker (genericJetPoint (g (MvPolynomial.X 0)) (g (MvPolynomial.X 1))) = I := by
    rw [jetPoint, hg]
  exact ⟨surface_height hI.prime hh, seed_side_of_active hI,
    jet_side_transport hI.prime _ _ hker (hsep _) (hsep _)⟩
end
end P0_10R.Bridge
end
section
namespace P0_10R.Bridge
private theorem donor_2_1 : K1_14_2_2_7_2.c1 :=
  K1_14_2_2_7_2_1.proof
private theorem donor_2_2_1 : K1_14_2_2_7_2_2.c1 :=
  K1_14_2_2_7_2_2_1.proof
private theorem donor_2_2_2 : K1_14_2_2_7_2_2.c2 :=
  K1_14_2_2_7_2_2_2.proof
private theorem donor_2_2_3 : K1_14_2_2_7_2_2.c3 :=
  K1_14_2_2_7_2_2_3.proof
private theorem donor_2_2 : K1_14_2_2_7_2.c2 :=
  K1_14_2_2_7_2_2.of_children donor_2_2_1 donor_2_2_2 donor_2_2_3
private theorem donor_2_3 : K1_14_2_2_7_2.c3 :=
  K1_14_2_2_7_2_3.proof
private theorem donor_2_4 : K1_14_2_2_7_2.c4 :=
  K1_14_2_2_7_2_4.proof
private theorem donor_2_5 : K1_14_2_2_7_2.c5 :=
  K1_14_2_2_7_2_5.proof
theorem cut_seed_mass : K1_14_2_2_7.c2 :=
  K1_14_2_2_7_2.of_children donor_2_1 donor_2_2 donor_2_3 donor_2_4 donor_2_5
private theorem donor_3_1 : K1_14_2_2_7_3.c1 :=
  K1_14_2_2_7_3_1.proof
private theorem donor_3_2 : K1_14_2_2_7_3.c2 :=
  K1_14_2_2_7_3_2.proof
private theorem donor_3_3_1_1 : K1_14_2_2_7_3_3_1.c1 :=
  K1_14_2_2_7_3_3_1_1.proof
private theorem donor_3_3_1_2 : K1_14_2_2_7_3_3_1.c2 :=
  K1_14_2_2_7_3_3_1_2.proof
private theorem donor_3_3_1_3 : K1_14_2_2_7_3_3_1.c3 :=
  K1_14_2_2_7_3_3_1_3.proof
private theorem donor_3_3_1_4 : K1_14_2_2_7_3_3_1.c4 :=
  K1_14_2_2_7_3_3_1_4.proof
private theorem donor_3_3_1 : K1_14_2_2_7_3_3.c1 :=
  K1_14_2_2_7_3_3_1.of_children donor_3_3_1_1 donor_3_3_1_2 donor_3_3_1_3 donor_3_3_1_4
private theorem donor_3_3_2 : K1_14_2_2_7_3_3.c2 :=
  K1_14_2_2_7_3_3_2.proof
private theorem donor_3_3 : K1_14_2_2_7_3.c3 :=
  K1_14_2_2_7_3_3.of_children donor_3_3_1 donor_3_3_2
theorem cut_ordinate_mass : K1_14_2_2_7.c3 :=
  K1_14_2_2_7_3.of_children donor_3_1 donor_3_2 donor_3_3
private theorem donor_4_1 : K1_14_2_2_7_4.c1 :=
  K1_14_2_2_7_4_1.proof
private theorem donor_4_2 : K1_14_2_2_7_4.c2 :=
  K1_14_2_2_7_4_2.proof
private theorem donor_4_3 : K1_14_2_2_7_4.c3 :=
  K1_14_2_2_7_4_3.proof
private theorem donor_4_4_1 : K1_14_2_2_7_4_4.c1 :=
  K1_14_2_2_7_4_4_1.proof
private theorem donor_4_4_2 : K1_14_2_2_7_4_4.c2 :=
  K1_14_2_2_7_4_4_2.proof
private theorem donor_4_4_3 : K1_14_2_2_7_4_4.c3 :=
  K1_14_2_2_7_4_4_3.proof
private theorem donor_4_4_4 : K1_14_2_2_7_4_4.c4 :=
  K1_14_2_2_7_4_4_4.proof
private theorem donor_4_4_5 : K1_14_2_2_7_4_4.c5 :=
  K1_14_2_2_7_4_4_5.proof
private theorem donor_4_4_6 : K1_14_2_2_7_4_4.c6 :=
  K1_14_2_2_7_4_4_6.proof
private theorem donor_4_4_7_1 : K1_14_2_2_7_4_4_7.c1 :=
  K1_14_2_2_7_4_4_7_1.proof
private theorem donor_4_4_7_2 : K1_14_2_2_7_4_4_7.c2 :=
  K1_14_2_2_7_4_4_7_2.proof
private theorem donor_4_4_7 : K1_14_2_2_7_4_4.c7 :=
  K1_14_2_2_7_4_4_7.of_children donor_4_4_7_1 donor_4_4_7_2
private theorem donor_4_4_8 : K1_14_2_2_7_4_4.c8 :=
  K1_14_2_2_7_4_4_8.proof
private theorem donor_4_4 : K1_14_2_2_7_4.c4 :=
  K1_14_2_2_7_4_4.of_children
    donor_4_4_1 donor_4_4_2 donor_4_4_3 donor_4_4_4 donor_4_4_5 donor_4_4_6 donor_4_4_7 donor_4_4_8
theorem cut_constant_count : K1_14_2_2_7.c4 :=
  K1_14_2_2_7_4.of_children donor_4_1 donor_4_2 donor_4_3 donor_4_4
end P0_10R.Bridge
end
section
namespace P0_10R.Bridge
private theorem donor_1_1_1 : K1_14_2_4_1_1.c1 :=
  K1_14_2_4_1_1_1.proof
private theorem donor_1_1_2 : K1_14_2_4_1_1.c2 :=
  K1_14_2_4_1_1_2.proof
theorem donor_1_1 : K1_14_2_4_1.c1 :=
  K1_14_2_4_1_1.of_children donor_1_1_1 donor_1_1_2
private theorem donor_1_2_1 : K1_14_2_4_1_2.c1 :=
  K1_14_2_4_1_2_1.proof
private theorem donor_1_2_2 : K1_14_2_4_1_2.c2 :=
  K1_14_2_4_1_2_2.proof
theorem donor_1_2 : K1_14_2_4_1.c2 :=
  K1_14_2_4_1_2.of_children donor_1_2_1 donor_1_2_2
private theorem donor_1_3_1 : K1_14_2_4_1_3.c1 :=
  K1_14_2_4_1_3_1.proof
private theorem donor_1_3_2_1 : K1_14_2_4_1_3_2.c1 :=
  K1_14_2_4_1_3_2_1.proof
private theorem donor_1_3_2_2 : K1_14_2_4_1_3_2.c2 :=
  K1_14_2_4_1_3_2_2.proof
private theorem donor_1_3_2 : K1_14_2_4_1_3.c2 :=
  K1_14_2_4_1_3_2.of_children donor_1_3_2_1 donor_1_3_2_2
private theorem donor_1_3_3_1 : K1_14_2_4_1_3_3.c1 :=
  K1_14_2_4_1_3_3_1.proof
private theorem donor_1_3_3_2 : K1_14_2_4_1_3_3.c2 :=
  K1_14_2_4_1_3_3_2.proof
private theorem donor_1_3_3_3 : K1_14_2_4_1_3_3.c3 :=
  K1_14_2_4_1_3_3_3.proof
private theorem donor_1_3_3 : K1_14_2_4_1_3.c3 :=
  K1_14_2_4_1_3_3.of_children donor_1_3_3_1 donor_1_3_3_2 donor_1_3_3_3
theorem donor_1_3 : K1_14_2_4_1.c3 :=
  K1_14_2_4_1_3.of_children donor_1_3_1 donor_1_3_2 donor_1_3_3
private theorem donor_1_4_1 : K1_14_2_4_1_4.c1 :=
  K1_14_2_4_1_4_1.proof
private theorem donor_1_4_2 : K1_14_2_4_1_4.c2 :=
  K1_14_2_4_1_4_2.proof
private theorem donor_1_4_3 : K1_14_2_4_1_4.c3 :=
  K1_14_2_4_1_4_3.proof
theorem donor_1_4 : K1_14_2_4_1.c4 :=
  K1_14_2_4_1_4.of_children donor_1_4_1 donor_1_4_2 donor_1_4_3
private theorem donor_1_5_1 : K1_14_2_4_1_5.c1 :=
  K1_14_2_4_1_5_1.proof
private theorem donor_1_5_2 : K1_14_2_4_1_5.c2 :=
  K1_14_2_4_1_5_2.proof
theorem donor_1_5 : K1_14_2_4_1.c5 :=
  K1_14_2_4_1_5.of_children donor_1_5_1 donor_1_5_2
private theorem donor_3_1_1 : K1_14_2_4_3_1.c1 :=
  K1_14_2_4_3_1_1.proof
private theorem donor_3_1_2 : K1_14_2_4_3_1.c2 :=
  K1_14_2_4_3_1_2.proof
private theorem donor_3_1_P0_10RBridgeRootDonors : K1_14_2_4_3.c1 :=
  K1_14_2_4_3_1.of_children donor_3_1_1 donor_3_1_2
private theorem donor_3_2_1 : K1_14_2_4_3_2.c1 :=
  K1_14_2_4_3_2_1.proof
private theorem donor_3_2_2 : K1_14_2_4_3_2.c2 :=
  K1_14_2_4_3_2_2.proof
private theorem donor_3_2_P0_10RBridgeRootDonors : K1_14_2_4_3.c2 :=
  K1_14_2_4_3_2.of_children donor_3_2_1 donor_3_2_2
theorem root_embedding : K1_14_2_4.c3 :=
  K1_14_2_4_3.of_children donor_3_1_P0_10RBridgeRootDonors donor_3_2_P0_10RBridgeRootDonors
end P0_10R.Bridge
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
namespace P0_10R_1
noncomputable section
open P0 (K p)
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2 K1_14_3_2 Polynomial
open K1_14_3 (SeedCover seed_count joinCovers joinCovers_degree joinCovers_points joinCovers_covers scalar_atX_injective)
open scoped BigOperators Classical
open K1_14_2_2_2_3 (jetEquiv jetEquiv_apply)
open K1_14_2_2_2_5_1 (properPair_height)
theorem section_bound : K1_14_2_2_2.c4 :=
  K1_14_2_2_2_4.of_children K1_14_2_2_2_4_1.proof K1_14_2_2_2_4_2.proof K1_14_2_2_2_4_3.proof
theorem seed_projection : K1_14_2_2_2.c6 :=
  K1_14_2_2_2_6.of_children K1_14_2_2_2_6_1.proof K1_14_2_2_2_6_2.proof
private theorem height_le {I : Ideal Ambient} (hI : I.IsPrime)
    (hdim : ringKrullDim (CoordinateRing I) = 2) : I.height ≤ 2 := by
  let x : PrimeSpectrum Ambient := ⟨I, hI⟩
  have hc : Order.coheight x = 2 := by
    rw [ringKrullDim_quotient] at hdim
    change Order.krullDim (Set.Ici x) = 2 at hdim
    rw [← Order.coheight_eq_krullDim_Ici] at hdim
    exact WithBot.coe_injective hdim
  have hd : ringKrullDim Ambient = 4 := by simp [ringKrullDim_eq_zero_of_field]
  have hh : (↑(Order.height x + Order.coheight x) : WithBot ℕ∞) ≤ ringKrullDim Ambient := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun y : PrimeSpectrum Ambient =>
      Order.height y + Order.coheight y) x)
  rw [hc, ← x.height_eq_orderHeight, hd] at hh
  have hh' : I.height + 2 ≤ (2 : ℕ∞) + 2 := WithBot.coe_le_coe.mp hh
  exact (ENat.add_le_add_iff_right (by simp : (2 : ℕ∞) ≠ ⊤)).mp hh'
theorem component_height {P Q : Jet} {I : Ideal Ambient} (hp : ProperPair P Q)
    (hI : I.IsPrime) (hdim : ringKrullDim (CoordinateRing I) = 2)
    (hP : toJet P ∈ I) (hQ : toJet Q ∈ I) : I.height = 2 := by
  let J := I.comap K1_14_2_2_2_3.jetEquiv.toRingHom
  let : J.IsPrime := hI.comap _
  have hP' : P ∈ J := by change K1_14_2_2_2_3.jetEquiv P ∈ I; rwa [jetEquiv_apply]
  have hQ' : Q ∈ J := by change K1_14_2_2_2_3.jetEquiv Q ∈ I; rwa [jetEquiv_apply]
  exact le_antisymm (height_le hI hdim)
    ((K1_14_2_2_2_3.jetEquiv.height_comap I) ▸ properPair_height hp J hP' hQ')
theorem ordinary_cover (f : Equation) (hi : Irreducible f) (hd : 0 < f.natDegree)
    (hp : f.natDegree < p) :
    ∃ S : Finset (Ideal Ambient),
      (∀ I ∈ S, I.IsPrime ∧ ringKrullDim (CoordinateRing I) = 2 ∧ I.height = 2 ∧
        FiniteSections I ∧ toJet (C f) ∈ I) ∧
      Fits S (ordinaryBudget (ordinarySeedDegree f) f.natDegree) ∧
      ∀ z R, atMark f z R = 0 → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨g, a, hclear, hproper, hfCaps, hgCaps⟩ := K1_14_3_4_2.proof f hi hd hp
  obtain ⟨S, hS, hcover⟩ := K1_14_2_2_2_3.proof _ _ hproper
  obtain ⟨hfinite, hfits⟩ := section_bound _ _ hproper
    ⟨0, f.natDegree, 0, ordinarySeedDegree f⟩ ⟨0, f.natDegree, 1, ordinarySeedDegree f⟩
    (Nat.zero_le _) hd hfCaps hgCaps S hS
  refine ⟨S, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨hprime, hdim, hrow, hcut⟩ := hS I hI
    exact ⟨hprime, hdim, component_height hproper hprime hdim hrow hcut, hfinite I hI, hrow⟩
  · intro k
    have h := hfits k
    fin_cases k <;> simpa [residualBudget, ordinaryBudget, two_mul, Nat.add_mul] using h
  · intro z R hz
    exact hcover z R (by simpa [jetAt, atMark] using hz) (K1_14_3R.chainCutter_zero hclear hz)
end
end P0_10R_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace P0_10R_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
open K1_14_2_2_4_1 (factor_caps natDegree_zero_of_factors dvd_of_dvd_residual toJet_equiv ambientToJet)
structure SharedGcd {P Q : Jet} {s t : Shape} (A : FixedPart P s) (B : FixedPart Q t) where
  ordinary : Equation
  left : Jet
  right : Jet
  ordinary_ne : ordinary ≠ 0
  left_ne : left ≠ 0
  right_ne : right ≠ 0
  left_factor : P = fixedIncl A.equation * (C ordinary * left)
  right_factor : Q = fixedIncl B.equation * (C ordinary * right)
  relativelyPrime : IsRelPrime (toJet left) (toJet right)
  seed_le : seedDegree ordinary ≤ s.U
  ordinate_le : ordinary.natDegree ≤ s.B
  left_caps : RowCaps left (residualShape s (seedDegree ordinary) ordinary.natDegree)
  right_caps : RowCaps right (residualShape t (seedDegree ordinary) ordinary.natDegree)
theorem sharedGcd {P Q : Jet} {s t : Shape} (A : FixedPart P s) (B : FixedPart Q t)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPs : RowCaps P s) (hQs : RowCaps Q t)
    (hno : K1_14_3.NoMovingCommon P Q) : Nonempty (SharedGcd A B) := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  let gcdJet : GCDMonoid Jet := UniqueFactorizationMonoid.toGCDMonoid Jet
  let D : Jet := gcdJet.gcd A.residual B.residual
  obtain ⟨L, R, hL, hR, hrel⟩ := @extract_gcd Jet _ gcdJet A.residual B.residual
  change A.residual = D * L at hL
  change B.residual = D * R at hR
  have hF : P = fixedIncl A.equation * (D * L) :=
    A.factorization.trans (congrArg (fixedIncl A.equation * ·) hL)
  have hG : Q = fixedIncl B.equation * (D * R) :=
    B.factorization.trans (congrArg (fixedIncl B.equation * ·) hR)
  have hFL := right_ne_zero_of_mul (hF ▸ hP)
  have hGR := right_ne_zero_of_mul (hG ▸ hQ)
  have hDne := left_ne_zero_of_mul hFL
  have hDdeg : D.natDegree = 0 := by
    apply natDegree_zero_of_factors
    intro F hIrr hfd
    by_contra hpos
    have hleft := hfd.trans (gcdJet.gcd_dvd_left A.residual B.residual)
    have hright := hfd.trans (gcdJet.gcd_dvd_right A.residual B.residual)
    obtain ⟨G, hG⟩ := hno F hIrr (dvd_of_dvd_residual A hleft)
      (dvd_of_dvd_residual B hright) (Nat.pos_of_ne_zero hpos)
    exact A.stripped G (hG ▸ hIrr) (hG ▸ hleft)
  let H := D.coeff 0
  have hD : D = C H := eq_C_of_natDegree_eq_zero hDdeg
  have hH : H ≠ 0 := fun hz => hDne (by rw [hD, hz, map_zero])
  rw [hD] at hF hG
  obtain ⟨hFu, hFb, hLc⟩ := factor_caps hP hH hPs hF
  obtain ⟨_, _, hRc⟩ := factor_caps hQ hH hQs hG
  have hprime : IsRelPrime (toJet L) (toJet R) := by
    have hr := (@gcd_isUnit_iff_isRelPrime Jet _ gcdJet L R).mp hrel
    rw [toJet_equiv]
    intro E hEL hER
    have h1 : ambientToJet E ∣ L := by
      simpa using map_dvd ambientToJet.toRingHom hEL
    have h2 : ambientToJet E ∣ R := by
      simpa using map_dvd ambientToJet.toRingHom hER
    simpa using (hr h1 h2).map ambientToJet.symm.toRingHom
  exact ⟨⟨H, L, R, hH, right_ne_zero_of_mul hFL, right_ne_zero_of_mul hGR,
    hF, hG, hprime, hFu, hFb, hLc, hRc⟩⟩
end
end P0_10R_2
end
end Merged_PortHighFinish
end
end

-- Source module LegacyPart160
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_UpperBranch3
section Merged_UpperBranch3
section Merged_UpperBase
set_option autoImplicit true
section
namespace P1_7
open K1_14 (Shape)
structure Bank where
  shape : Shape
  nodeRows : ℕ
  poleMoment : ℕ
structure Stage where
  reserve : ℕ
  free : Bank
  moving : Bank
end P1_7
end
section
namespace P1_7
noncomputable section
open Polynomial
open P1 (K p node twist)
open K1_14 (L FX Seeds Equation Shape Jet Banks SeedBound liftPoly graphEval atX atMark jetAt triangle slots shapeSum)
open K1_14_3 (Surface Parent)
open scoped BigOperators
def debit (h : ℕ) (t : Bank) :=
  triangle t.shape.U * t.nodeRows + 2*h*(t.shape.U+1)*t.poleMoment
end
end P1_7
end
end Merged_UpperBase
section Merged_UpperBranch3
set_option autoImplicit true
section
namespace P1_7_3
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4
open K1_14_2_4_1
open scoped Polynomial
open K1_14_2_4_1 (chartEvaluation)
open P0_10R.Bridge (donor_1_1 donor_1_2 donor_1_3 donor_1_4 donor_1_5)
private theorem generic_separability {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g}
    (R : PrimitiveRoot C₀ J g) (hg : 0 < g) (hgp : g < p) :
    (R.equation.map (insertX C₀)).Separable := by
  let F := R.equation.map (insertX C₀)
  let : CharP (ConstantSeedX C₀) p :=
    charP_of_injective_ringHom ((extendX C₀).comp seedEmbedding).injective p
  have hdeg : F.natDegree = g :=
    (Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)) _).trans R.degree
  have hgc : (g : ConstantSeedX C₀) ≠ 0 := by
    intro hz
    have hp := (CharP.cast_eq_zero_iff (ConstantSeedX C₀) p g).mp hz
    exact (not_le_of_gt hgp) (Nat.le_of_dvd hg hp)
  refine (Polynomial.separable_iff_derivative_ne_zero R.irreducible).mpr ?_
  intro hd
  have hz := congrArg (fun Q : (Polynomial (ConstantSeedX C₀)) => Q.coeff (g - 1)) hd
  have hsucc : g - 1 + 1 = g := Nat.sub_add_cancel hg
  have hcast : (↑(g - 1) + 1 : ConstantSeedX C₀) = (g : ConstantSeedX C₀) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ConstantSeedX C₀)) hsucc
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, hcast, hsucc] at hz
  change F.coeff g * (g : ConstantSeedX C₀) = 0 at hz
  rw [show F.coeff g = F.leadingCoeff by rw [← hdeg, Polynomial.coeff_natDegree]] at hz
  exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr R.irreducible.ne_zero) hgc) hz
theorem chartResultant_proper {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) (hg : 0 < g) (hgp : g < p) :
    parameterInclusion n (chartResultant A.equation g) ∉ chartBase A := by
  let ev := (chartBaseMap A).comp (parameterInclusion n)
  let F := R.equation.map (insertX C₀)
  let a := insertConstant C₀ (A.scale : ConstantSeedField C₀)
  have ha : IsUnit (Polynomial.C a) :=
    (show IsUnit (A.scale : ConstantSeedField C₀) from A.scale.isUnit).map
      (Polynomial.C.comp (insertConstant C₀))
  have hFdeg : F.natDegree = g :=
    (Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)) _).trans R.degree
  have hG : (equationAtX A.equation).map ev = Polynomial.C a * F := by
    rw [equationAtX, Polynomial.map_map, chartEvaluation A, ← Polynomial.map_map,
      A.generic_eq, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hGdeg : (Polynomial.C a * F).natDegree = g :=
    (Polynomial.natDegree_C_mul (isUnit_iff_ne_zero.mp (Polynomial.isUnit_C.mp ha))).trans hFdeg
  have hsep := (generic_separability R hg hgp).unit_mul ha
  have hres := Polynomial.resultant_derivative_ne_zero_of_separable _ hsep
  rw [hGdeg, ← hG, Polynomial.derivative_map, Polynomial.resultant_map_map] at hres
  exact fun h => hres (RingHom.mem_ker.mp h)
theorem regular_chart (T : Finset K) (z : K → K) (s : K → (Polynomial K))
    (J : Ideal RootAmbient) (g H : ℕ) (hg : 0 < g) (hgp : g < p)
    (hcurve : SmallRootCurve J g H) (hinj : Set.InjOn z (T : Set K))
    (hmark : ∀ γ ∈ T, OnRoot J (z γ) (s γ)) :
    ∃ U ⊆ T, (T \ U).card ≤ taylorPower g * H ∧
      ∃ n : ℕ, Nonempty (RegularChart U s g H n) := by
  classical
  obtain ⟨hJ, C₀, hC₀, hseed, hsf, hs, hyf, hy⟩ := hcurve
  let : Fact (Irreducible C₀) := ⟨hC₀⟩
  obtain ⟨R⟩ := donor_1_1 C₀ J g hJ hseed hsf hs hg
  obtain ⟨n, A, t, hbase, hpoints, hroots⟩ := donor_1_2 C₀ J g R T z s hmark
  have hheight := donor_1_3 C₀ J g H n R A hg hyf hy
  obtain ⟨hdim, hslices⟩ := donor_1_4 C₀ J g H n R A hheight hyf hy
  let q := chartResultant A.equation g
  let point (γ : K) := baseMark (z γ) (t γ)
  let U := T.filter fun γ => MvPolynomial.aeval (point γ) (parameterInclusion n q) ≠ 0
  have hU : U ⊆ T := Finset.filter_subset _ _
  have hpt : Set.InjOn point (T : Set K) := by
    intro γ hγ η hη heq
    apply hinj hγ hη
    apply seedEmbedding.injective
    exact congrFun heq (Sum.inl 0)
  have hbad_inj : Set.InjOn point ((T \ U : Finset K) : Set K) :=
    hpt.mono (by
      intro γ hγ
      exact (Finset.mem_sdiff.mp hγ).1)
  have hbudget := donor_1_5 n H (chartBase A) (RingHom.ker_isPrime (chartBaseMap A)) hheight q
    (chartResultant_proper A hg hgp) (T \ U) point hbad_inj (by
      intro γ hγ
      obtain ⟨hγT, hγU⟩ := Finset.mem_sdiff.mp hγ
      refine ⟨hbase γ hγT, ?_⟩
      by_contra hn
      exact hγU (Finset.mem_filter.mpr ⟨hγT, hn⟩))
  have hsrc : (chartSource A).IsPrime :=
    ((Ideal.span_singleton_prime R.irreducible.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp R.irreducible)).comap (chartRootMap A)
  refine ⟨U, hU, hbudget.trans (Nat.mul_le_mul_right H (chartResultant_degree A.degree hg)),
    n, ⟨{
      equation := A.equation
      equation_degree := A.degree
      parameter := t
      source := chartSource A
      source_prime := hsrc
      source_dim := hdim
      slices := hslices
      lies_on := fun γ hγ => hpoints γ (hU hγ)
      root := fun γ hγ => hroots γ (hU hγ)
      simple := ?_ }⟩⟩
  intro γ hγ
  exact simple_of_resultant A.degree hg (hroots γ (hU hγ)) (Finset.mem_filter.mp hγ).2
end
end P1_7_3
end
section
namespace P1_7_3
noncomputable section
open P1 (K I node)
open K1_14 (FX L seedEmbedding)
open K1_14_2_4 hiding specialize
open Polynomial MvPolynomial Finset ProximityPrize.Benchmark
open scoped BigOperators
open K1_14_2_4 (proper_section_card)
def persistentNodes (w : I → K) (U : Finset K) (s : K → (Polynomial K)) : Finset I := by
  classical
  exact univ.filter fun i => ∀ γ ∈ U, (s γ).eval (node i) = w i
theorem hits_persistent {w U s} {γ : K} (hγ : γ ∈ U) {i : I}
    (hi : i ∈ persistentNodes w U s) : (s γ).eval (node i) = w i := by
  classical
  exact (mem_filter.mp hi).2 γ hγ
theorem section_bounds {n g H t : ℕ} {U : Finset K} {s : K → (Polynomial K)} {w : I → K}
    (A : RegularChart U s g H n) (ht : 0 < t) (hdistinct : Set.InjOn s (U : Set K))
    (C : TaylorForms n (ordinateBound t g) (taylorPower t))
    (hrec : ∀ γ ∈ U, C.Recovers (A.parameter γ) (s γ)) :
    ∀ i : I, (∃ γ ∈ U, (s γ).eval (node i) ≠ w i) →
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤
        taylorPower t * (g * H) + ordinateBound t g * H := by
  classical
  let a := ordinateBound t g
  let b := taylorPower t
  let D := b * (g * H) + a * H
  have ha : 0 < a := by simp [a, ordinateBound]
  have hb : 0 < b := by dsimp [b, taylorPower]; omega
  let P := linearIdeal a b A.source
  let M := bidegreeMap (Fin n) FX a b
  let v (γ : K) := markedPoint (A.parameter γ) (s γ)
  let point (γ : K) := monomialPoint (bidegreeExponents (Fin n) a b) (v γ)
  have hP : P.IsPrime := A.source_prime.comap M
  let _ : P.IsPrime := hP
  have hdim_eq : (affineHilbertPolynomial P).natDegree =
      (affineHilbertPolynomial A.source).natDegree :=
    natDegree_affineHilbertPolynomial_comap_bidegreeMap ha hb _
  have hdim := hdim_eq.trans_le A.source_dim
  have hdeg (h : (affineHilbertPolynomial P).natDegree = 1) : affineDegree P ≤ (D : ℚ) :=
    P0_10R.Bridge.root_embedding n a b (g * H) H ha hb A.source A.source_prime (hdim_eq.symm.trans h) A.slices
  have eval_linear (γ : K) (F : LinearRing n a b) :
      MvPolynomial.aeval (point γ) F = MvPolynomial.aeval (v γ) (M F) := by
    rw [show M = monomialMap FX (bidegreeExponents (Fin n) a b) from
      bidegreeMap_eq_monomialMap a b]
    exact aeval_monomialPoint _ _
  have hpoints (γ : K) (hγ : γ ∈ U) : point γ ∈ zeroLocus FX P := by
    intro F hF
    rw [eval_linear]
    exact A.lies_on γ hγ _ hF
  have hinj : Set.InjOn point (U : Set K) := by
    intro γ hγ η hη heq
    have hv := (monomialPoint_injective (fun i =>
      single_mem_bidegreeExponents ha hb i) : Function.Injective
      (monomialPoint (E := FX) (bidegreeExponents (Fin n) a b))) heq
    exact hdistinct hγ hη (Polynomial.map_injective _ (algebraMap K L).injective
      (IsFractionRing.injective (Polynomial L) FX (congrFun hv none)))
  have hsection (i : I) (hmiss : ∃ γ ∈ U, (s γ).eval (node i) ≠ w i) :
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤ D := by
    let x := node i
    let y := w i
    let q := C.numerator x - MvPolynomial.C (seedEmbedding y) * C.denominator
    have hq : q ∈ restrictBidegree (Fin n) FX a b := by
      refine Submodule.sub_mem _ (C.numerator_bound x) ?_
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ C.denominator_bound
    let Q := bidegreeLift q hq
    have hcut (γ : K) (hγ : γ ∈ U) :
        MvPolynomial.aeval (point γ) Q = 0 ↔ (s γ).eval x = y := by
      have hr := hrec γ hγ
      change MvPolynomial.aeval (v γ) C.denominator ≠ 0 ∧
        (∀ x, MvPolynomial.aeval (v γ) (C.numerator x) =
          MvPolynomial.aeval (v γ) C.denominator * seedEmbedding ((s γ).eval x)) at hr
      rw [eval_linear, show M Q = q from bidegreeMap_bidegreeLift q hq]
      dsimp only [q]
      rw [map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, hr.2 x,
        sub_eq_zero, mul_comm (seedEmbedding y), mul_right_inj' hr.1]
      exact seedEmbedding.injective.eq_iff
    have hproper : Q ∉ P := by
      obtain ⟨γ, hγ, hγmiss⟩ := hmiss
      exact fun hQ => hγmiss ((hcut γ hγ).mp (hpoints γ hγ Q hQ))
    refine proper_section_card _ point (hinj.mono (filter_subset _ _)) hproper
      (totalDegree_bidegreeLift_le_one q hq) (fun γ hγ => ?_) hdim hdeg
    obtain ⟨hγU, hγhit⟩ := mem_filter.mp hγ
    exact mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hpoints γ hγU, (hcut γ hγU).mpr hγhit⟩
  exact hsection
end
end P1_7_3
end
section
namespace P1_7_3
noncomputable section
open K1 (K I node)
open K1_14 (FX L seedEmbedding)
open K1_14_2_4_2 (center)
open Polynomial Finset ProximityPrize.Benchmark
open scoped BigOperators
private theorem mapped_node_ne_center (x : K) : seedEmbedding x ≠ center := by
  intro h
  exact (Polynomial.X_ne_C (algebraMap K L x))
    ((IsFractionRing.injective (Polynomial L) FX) h.symm)
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem linear_interpolation_weights {E : Type} [Field E]
    (nodes : I → E) (hnodesInj : Function.Injective nodes)
    (ξ : E) (hne : ∀ i, nodes i ≠ ξ)
    (sites : Finset I) (d t : ℕ) (hdt : d ≤ sites.card + t)
    (w : I → E) (x : E) :
    ∃ c : E, ∃ a : Fin (t+1) → E, ∀ P : (Polynomial E), P.natDegree ≤ d →
      (∀ i ∈ sites, P.eval (nodes i) = w i) →
      P.eval (x) = c + ∑ j, a j * (taylor ξ P).coeff j := by
  classical
  let V := degreeLE E (d : WithBot ℕ)
  let evalAtNodes : V →ₗ[E] (sites → E) := LinearMap.pi fun i =>
    (leval (nodes i)).comp V.subtype
  let jets : V →ₗ[E] (Fin (t+1) → E) := LinearMap.pi fun j =>
    ((lcoeff E (j : ℕ)).comp (taylor ξ)).comp V.subtype
  let data : V →ₗ[E] (sites → E) × (Fin (t+1) → E) := evalAtNodes.prod jets
  have hker : LinearMap.ker data = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro P hP
    have hn (i : sites) : P.1.eval (nodes i) = 0 := by
      exact congrFun (congrArg Prod.fst hP) i
    have hj (j : Fin (t+1)) : (taylor ξ P.1).coeff j = 0 := by
      exact congrFun (congrArg Prod.snd hP) j
    have hdvd : Polynomial.X^(t+1) ∣ taylor ξ P.1 :=
      X_pow_dvd_iff.mpr fun j hj' => hj ⟨j,hj'⟩
    obtain ⟨Q, hQ⟩ := hdvd
    by_cases hQ0 : Q = 0
    · apply Subtype.ext
      have hz : taylor ξ P.1 = 0 := by rw [hQ, hQ0, mul_zero]
      rw [← taylor_zero P.1, ← neg_add_cancel ξ, ← taylor_taylor, hz, map_zero]
      rfl
    · have hdeg : t+1 + Q.natDegree ≤ d := by
        have hd := natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp P.2)
        rwa [← natDegree_taylor P.1 ξ, hQ, natDegree_mul (pow_ne_zero _ X_ne_zero) hQ0,
          natDegree_X_pow] at hd
      let site (i : I) := nodes i - ξ
      have hinj : Function.Injective site := fun i j h =>
        hnodesInj (sub_left_inj.mp h)
      have hroots (i : I) (hi : i ∈ sites) : Q.eval (site i) = 0 := by
        have h := hn ⟨i, hi⟩
        rw [← sub_add_cancel (nodes i) ξ, ← taylor_eval, hQ,
          eval_mul, eval_pow, eval_X] at h
        exact (mul_eq_zero.mp h).resolve_left
          (pow_ne_zero _ (sub_ne_zero.mpr (hne i)))
      have hc := FrobeniusLocator.Strata.root_nodes_card_le site hinj Q hQ0 sites hroots
      omega
  have hleft : ∃ lift : ((sites → E) × (Fin (t+1) → E)) →ₗ[E] V,
      lift.comp data = LinearMap.id := by
    apply LinearMap.exists_leftInverse_of_injective
    exact hker
  obtain ⟨lift, hlift⟩ := hleft
  let value := ((leval (x)).comp V.subtype).comp lift
  let fixed : sites → E := fun i => w i
  let unit (j : Fin (t+1)) : Fin (t+1) → E := Pi.single j 1
  refine ⟨value (fixed, 0), (fun j => value (0, unit j)), ?_⟩
  intro P hP hnodes
  let P' : V := ⟨P, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hP)⟩
  let v := jets P'
  have hdata : data P' = (fixed, 0) + ∑ j, v j • ((0 : sites → E), unit j) := by
    have hsum : (∑ j, v j • unit j) = v := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [unit]
      · intro j _ hji
        simp [unit, Pi.single_eq_of_ne hji.symm]
      · simp
    have hpairs : (∑ j, v j • ((0 : sites → E), unit j)) = ((0 : sites → E), v) := by
      apply Prod.ext
      · change (LinearMap.fst E (sites → E) (Fin (t+1) → E))
            (∑ j, v j • ((0 : sites → E), unit j)) = 0
        rw [map_sum]
        simp
      · change (LinearMap.snd E (sites → E) (Fin (t+1) → E))
            (∑ j, v j • ((0 : sites → E), unit j)) = v
        rw [map_sum]
        exact hsum
    rw [hpairs]
    change (evalAtNodes P', v) = _
    rw [show evalAtNodes P' = fixed from funext fun i => hnodes i i.property]
    simp
  have hval : value (data P') = P.eval (x) := by
    change (lift (data P')).1.eval (x) = _
    rw [show lift (data P') = P' from DFunLike.congr_fun hlift P']
  rw [hdata, map_add, map_sum] at hval
  rw [← hval]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl
theorem interpolation_weights (sites : Finset I) (d t : ℕ) (hdt : d ≤ sites.card + t)
    (w : I → K) (x : K) :
    ∃ c : FX, ∃ a : Fin (t+1) → FX, ∀ P : (Polynomial FX), P.natDegree ≤ d →
      (∀ i ∈ sites, P.eval (seedEmbedding (node i)) = seedEmbedding (w i)) →
      P.eval (seedEmbedding x) = c + ∑ j, a j * (taylor center P).coeff j :=
  linear_interpolation_weights (seedEmbedding ∘ node)
    (seedEmbedding.injective.comp IRSProfile.domain.injective) center
    (fun i => mapped_node_ne_center (node i)) sites d t hdt (seedEmbedding ∘ w) (seedEmbedding x)
end
end P1_7_3
end
section
namespace P1_7_3
noncomputable section
open K1 (K I node p)
open K1_14 (L FX seedEmbedding liftPoly atX)
open K1_14_2_4 K1_14_2_4_2 MvPolynomial
open K1_14_6_1 (derivativeAt)
open scoped Polynomial BigOperators
open K1_14_2_4_2 (eval_center factorial_ne_zero)
private def jetNumerator {n : ℕ} (f : SourceRing n) (t : ℕ) :
    Fin (t+1) → SourceRing n :=
  Fin.cases (separant f ^ taylorPower t * ordinate) fun i =>
    (((i.val+1).factorial : FX)⁻¹) •
      (separant f ^ (taylorPower t - (2*i.val+1)) * cleared f i.val)
private theorem jet_pad {t : ℕ} (i : Fin t) :
    taylorPower t - (2*i.val+1) + (2*i.val+1) = taylorPower t := by
  have hi := i.isLt
  unfold taylorPower
  omega
private theorem jet_bound {n g t : ℕ} {f : SourceRing n} (hg : 0 < g)
    (hf : f ∈ box n g 1) (j : Fin (t+1)) :
    jetNumerator f t j ∈ box n (ordinateBound t g) (taylorPower t) := by
  have hsep := separant_bound hf
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [jetNumerator, Fin.cases_zero, ordinateBound, Nat.add_comm, Nat.add_zero,
      Nat.mul_one] using
      mul_mem_restrictBidegree (box_pow hsep (taylorPower t)) (ordinate_mem (n := n))
  · simp only [jetNumerator, Fin.cases_succ]
    apply (box _ _ _).smul_mem
    have hpad := jet_pad i
    have h := mul_mem_restrictBidegree (box_pow hsep (taylorPower t - (2*i.val+1)))
      (cleared_bound hg hf i.val)
    have hy : (taylorPower t - (2*i.val+1))*(g-1) + (1+(2*i.val+1)*(g-1)) =
        ordinateBound t g := by
      calc
        _ = 1+(taylorPower t - (2*i.val+1)+(2*i.val+1))*(g-1) := by ring
        _ = _ := by rw [hpad, ordinateBound]
    rwa [hy, ← Nat.add_mul, hpad, Nat.mul_one] at h
private theorem jet_eval {n t : ℕ} (htp : t < p) (f : SourceRing n)
    (v : Fin n → L) (S : (Polynomial K)) (hroot : markEval v S f = 0) (j : Fin (t+1)) :
    markEval v S (jetNumerator f t j) =
      markEval v S (separant f ^ taylorPower t) *
        (Polynomial.taylor center (S.map seedEmbedding)).coeff j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [jetNumerator, Fin.cases_zero, map_mul, Fin.val_zero,
      Polynomial.taylor_coeff_zero, eval_center]
    rw [show markEval v S ordinate = atX S from eval_X _]
  · let a := markEval v S (separant f)
    let j' := i.val+1
    have hjp : j' < p := (Nat.succ_le_of_lt i.isLt).trans_lt htp
    have hfactor : derivativeAt S j' =
        (j'.factorial : FX) * (Polynomial.taylor center (S.map seedEmbedding)).coeff j' := by
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, eval_center]
      have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) j') S
      dsimp only [derivativeAt]
      rw [← h, LinearMap.smul_apply]
      simp only [nsmul_eq_mul, atX, liftPoly, Polynomial.map_mul,
        Polynomial.map_natCast, map_mul, map_natCast]
    simp only [jetNumerator, Fin.cases_succ, MvPolynomial.smul_eq_C_mul, map_mul, map_pow,
      MvPolynomial.eval_C, eval_cleared _ _ _ hroot, Fin.val_succ]
    change (j'.factorial : FX)⁻¹ *
      (a ^ (taylorPower t - (2*i.val+1)) * (a ^ (2*i.val+1) * derivativeAt S j')) =
        a ^ taylorPower t * _
    rw [hfactor]
    calc
      _ = ((j'.factorial : FX) * (j'.factorial : FX)⁻¹) *
          (a ^ (taylorPower t - (2*i.val+1)) * a ^ (2*i.val+1)) *
          (Polynomial.taylor center (S.map seedEmbedding)).coeff j' := by ring
      _ = _ := by rw [mul_inv_cancel₀ (factorial_ne_zero hjp), one_mul, ← pow_add, jet_pad i]
theorem persistent_taylor {n d t g : ℕ} (sites : Finset I) (w : I → K)
    (hdt : d ≤ sites.card + t) (htp : t < p) (hg : 0 < g)
    (f : FamilyEquation n) (hf : FamilyDegree f g) :
    ∃ C : TaylorForms n (ordinateBound t g) (taylorPower t),
      ∀ (v : Fin n → L) (S : (Polynomial K)), S.natDegree ≤ d →
        (∀ i ∈ sites, S.eval (node i) = w i) →
        (specialize f v).eval (liftPoly S) = 0 →
        (specialize f v).derivative.eval (liftPoly S) ≠ 0 → C.Recovers v S := by
  classical
  choose c a hweights using fun x => interpolation_weights sites d t hdt w x
  let F := flatten f
  let D := separant F ^ taylorPower t
  have hF := flatten_bound hf
  have hD : D ∈ box n (ordinateBound t g) (taylorPower t) := by
    have hb := box_pow (separant_bound hF) (taylorPower t)
    rw [Nat.mul_one] at hb
    exact mem_restrictBidegree_mono hb (Nat.le_add_left _ _) le_rfl
  let N (x : K) := c x • D + ∑ j, a x j • jetNumerator F t j
  have hN (x : K) : N x ∈ box n (ordinateBound t g) (taylorPower t) := by
    apply Submodule.add_mem _ (Submodule.smul_mem _ _ hD)
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (jet_bound hg hF j)
  refine ⟨⟨D, N, hD, hN⟩, ?_⟩
  intro v S hS hnodes hroot hsep
  have hroot' : markEval v S F = 0 := by rw [eval_flatten, hroot, map_zero]
  constructor
  · change markEval v S (separant F ^ taylorPower t) ≠ 0
    rw [map_pow, eval_separant]
    exact pow_ne_zero _ (by
      simpa only [map_zero] using (IsFractionRing.injective (Polynomial L) FX).ne hsep)
  · intro x
    change markEval v S (N x) = markEval v S D * seedEmbedding (S.eval x)
    have hv := hweights x (S.map seedEmbedding) (Polynomial.natDegree_map_le.trans hS)
      (fun i hi => by rw [Polynomial.eval_map_apply, hnodes i hi])
    rw [Polynomial.eval_map_apply] at hv
    rw [hv, mul_add, Finset.mul_sum]
    simp only [N, map_add, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval_C, jet_eval htp F v S hroot']
    rw [mul_comm (c x)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by dsimp only [D]; ring
end
end P1_7_3
end
end Merged_UpperBranch3
end Merged_UpperBranch3
end Merged_UpperBranch3
end
end
end PackLegacyPart160
