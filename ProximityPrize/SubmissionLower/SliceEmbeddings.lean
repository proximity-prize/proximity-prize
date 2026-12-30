import ProximityPrize.SubmissionLower.LegacyPart144
import ProximityPrize.SubmissionLower.LegacyPart030
import ProximityPrize.SubmissionLower.LegacyPart114
import Mathlib.RingTheory.Valuation.LocalSubring
import ArkLib.Data.Finset.PairwiseIntersection
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Sym.NatCard
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.KrullDimension.LocalRing
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Topology.Algebra.MvPolynomial
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional

section PackLegacyPart148
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
-- Source module LegacyPart147
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_Fast063
set_option autoImplicit true
section
namespace K1_14_5
open K1_14 Finset
open scoped BigOperators
theorem shape_sum_flip {M : Type} [AddCommMonoid M]
    (s : Shape) (f : ℕ → ℕ → M) :
    (∑ q ∈ range (s.B+1), ∑ j ∈ range (min q s.J+1), f q j) =
      ∑ j ∈ range (s.J+1), ∑ q ∈ Ico j (s.B+1), f q j := by
  calc
    _ = ∑ q ∈ range (s.B+1), ∑ j ∈ range (s.J+1),
        if j ≤ q then f q j else 0 := by
      apply sum_congr rfl
      intro q _
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_range, mem_filter, Nat.lt_succ_iff, le_min_iff]
      tauto
    _ = ∑ j ∈ range (s.J+1), ∑ q ∈ range (s.B+1),
        if j ≤ q then f q j else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      congr 1
      ext q
      simp only [mem_filter, mem_range, mem_Ico]
      tauto
end K1_14_5
end
section
namespace K1_14_4
open K1_14 Finset
def gradeWidth (k B W j : ℕ) : ℕ :=
  min (B + 1) ((W + j) / k + 1) - j
end K1_14_4
end
end ZMerged_Fast063
end
end

-- Source module LegacyPart148
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_5_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_5 Polynomial
open scoped nonZeroDivisors
local notation "PC" => Polynomial.C
local notation "PX" => Polynomial.X
local notation "MP" => MvPolynomial
local notation "MC" => MvPolynomial.C
local notation "MX" => MvPolynomial.X
local notation "qmk" => Ideal.Quotient.mk
private abbrev Param := MP (Fin 4) FX
private abbrev Den := nonZeroDivisors Param
private abbrev frac : Param →+* SectionField := algebraMap _ _
private abbrev Local {R : Type} [CommRing R] (p : Param →+* R) :=
  Localization (Den.map p)
private abbrev numer {R : Type} [CommRing R] (p : Param →+* R) : R →+* Local p :=
  algebraMap _ _
private def coeff {R : Type} [CommRing R] (p : Param →+* R) :
    SectionField →+* Local p :=
  IsLocalization.lift (M := Den) (g := (numer p).comp p)
    fun d => IsLocalization.map_units (Local p) (M := Den.map p) ⟨p d, ⟨d, d.prop, rfl⟩⟩
@[simp] private theorem coeff_frac {R : Type} [CommRing R] (p : Param →+* R) (x : Param) :
    coeff p (frac x) = numer p (p x) := IsLocalization.lift_eq _ x
private def descend {R T : Type} [CommRing R] [CommRing T]
    (p : Param →+* R) (r : R →+* T) (k : SectionField →+* T)
    (h : r.comp p = k.comp frac) : Local p →+* T :=
  IsLocalization.lift (M := Den.map p) (g := r) <| by
    rintro ⟨_, x, hx, rfl⟩
    change IsUnit (r (p x))
    rw [show r (p x) = k (frac x) from RingHom.congr_fun h x]
    exact (IsLocalization.map_units SectionField (M := Den) ⟨x, hx⟩).map k
@[simp] private theorem descend_numer {R T : Type} [CommRing R] [CommRing T]
    {p : Param →+* R} {r : R →+* T} {k : SectionField →+* T}
    (h : r.comp p = k.comp frac) (x : R) :
    descend p r k h (numer p x) = r x := IsLocalization.lift_eq _ x
private theorem descend_coeff {R T : Type} [CommRing R] [CommRing T]
    {p : Param →+* R} {r : R →+* T} {k : SectionField →+* T}
    (h : r.comp p = k.comp frac) :
    (descend p r k h).comp (coeff p) = k := by
  apply IsLocalization.ringHom_ext Den
  apply RingHom.ext
  intro x
  simpa only [RingHom.comp_apply, coeff_frac, descend_numer] using RingHom.congr_fun h x
private theorem localMap_isLocalization {R T : Type} [CommRing R] [CommRing T]
    (p : Param →+* R) (f : R →+* T) :
    IsLocalization ((Den.map p).map f) (Local (f.comp p)) := by
  change IsLocalization ((Den.map p.toMonoidHom).map f.toMonoidHom) _
  rw [Submonoid.map_map]
  exact inferInstanceAs (IsLocalization (Den.map (f.comp p)) (Local (f.comp p)))
private def localMap {R T : Type} [CommRing R] [CommRing T]
    (p : Param →+* R) (f : R →+* T) : Local p →+* Local (f.comp p) :=
  letI := localMap_isLocalization p f
  IsLocalization.map _ f (Den.map p).le_comap_map
@[simp] private theorem localMap_numer {R T : Type} [CommRing R] [CommRing T]
    (p : Param →+* R) (f : R →+* T) (x : R) :
    localMap p f (numer p x) = numer (f.comp p) (f x) := by
  let := localMap_isLocalization p f
  unfold localMap
  apply IsLocalization.map_eq
private theorem localMap_injective {R T : Type} [CommRing R] [CommRing T]
    (p : Param →+* R) (f : R →+* T) (hf : Function.Injective f) :
    Function.Injective (localMap p f) := by
  let := localMap_isLocalization p f
  unfold localMap
  apply IsLocalization.map_injective_of_injective
  exact hf
private theorem localMap_coeff {R T : Type} [CommRing R] [CommRing T]
    (p : Param →+* R) (f : R →+* T) :
    (localMap p f).comp (coeff p) = coeff (f.comp p) := by
  apply IsLocalization.ringHom_ext Den
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, coeff_frac, localMap_numer]
private def slope {R : Type} [Zero R] (b : Bool) (s : R) : R := if b then s else 0
@[simp] private theorem map_slope {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (b : Bool) (s : R) : f (slope b s) = slope b (f s) := by
  cases b <;> simp [slope]
private def parameters {R : Type} [CommRing R] (c : FX →+* R) (b : Bool)
    (a s u y v : R) : Param →+* R :=
  MvPolynomial.eval₂Hom c ![a, s, u, y + slope b s * v]
private theorem comp_parameters {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (c : FX →+* R) (b : Bool) (a s u y v : R) :
    f.comp (parameters c b a s u y v) =
      parameters (f.comp c) b (f a) (f s) (f u) (f y) (f v) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [parameters]
  · intro i
    fin_cases i <;> simp [parameters]
private theorem jetPlane_C (f : (Polynomial FX)) : jetPlaneIncl (PC f) = ordinateIncl f := by
  have h : (rootIncl.comp toRoot).comp (Polynomial.mapRingHom MC) = ordinateIncl := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ordinateIncl, rootIncl, toRoot, rootSeeds]
    · simp [ordinateIncl, rootIncl, toRoot]
  simpa [jetPlaneIncl, toJet, fixedIncl, K1_14_3.fixedEmbedding] using RingHom.congr_fun h f
@[simp] private theorem jetPlane_Y : jetPlaneIncl ((PC (PX : (Polynomial FX))) : ODE) = MX 2 := by
  simp [jetPlane_C, ordinateIncl]
@[simp] private theorem jetPlane_V : jetPlaneIncl (PX : ODE) = MX 3 := by
  change ((PX : ODE).map (Polynomial.mapRingHom MC)).eval₂
    (rootIncl.comp toRoot) (MX 3) = _
  rw [Polynomial.map_X, Polynomial.eval₂_X]
@[simp] private theorem jetPlane_const (c : FX) : jetPlaneIncl (PC (PC c) : ODE) = MC c := by
  simp [jetPlane_C, ordinateIncl]
private abbrev Source (I : Ideal Ambient) := MP (Fin 3) (JetImage I)
private abbrev Parent (I : Ideal Ambient) := MP (Fin 2) (CoordinateRing I)
private abbrev sourceC (I : Ideal Ambient) : ODE →+* Source I :=
  MvPolynomial.C.comp (qmk (I.comap jetPlaneIncl))
private abbrev parentC (I : Ideal Ambient) : Ambient →+* Parent I :=
  MvPolynomial.C.comp (qmk I)
@[simp] private theorem seedLineLift_sourceC (I : Ideal Ambient) (z : ODE) :
    seedLineLift I (sourceC I z) = parentC I (jetPlaneIncl z) := by
  change seedLineLift I (MC (qmk (I.comap jetPlaneIncl) z)) = _
  simp only [seedLineLift, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.quotientMap_mk]
private def sourceParam (I : Ideal Ambient) (b : Bool) : Param →+* Source I :=
  parameters ((sourceC I).comp (Polynomial.C.comp PC)) b (MX 0) (MX 1) (MX 2)
    (sourceC I (PC PX)) (sourceC I PX)
private abbrev parentParam (I : Ideal Ambient) (b : Bool) : Param →+* Parent I :=
  (seedLineLift I).comp (sourceParam I b)
private theorem parentParam_eq (I : Ideal Ambient) (b : Bool) :
    parentParam I b = parameters ((parentC I).comp MC) b (MX 0) (MX 1)
      (parentC I (MX 0) + MX 0 * parentC I (MX 1))
      (parentC I (MX 2)) (parentC I (MX 3)) := by
  unfold parentParam sourceParam
  rw [comp_parameters]
  have hc : (seedLineLift I).comp ((sourceC I).comp (Polynomial.C.comp PC)) =
      (parentC I).comp MC := by
    apply RingHom.ext
    intro x
    exact (seedLineLift_sourceC I (PC (PC x))).trans
      (congrArg (parentC I) (jetPlane_const x))
  rw [hc]
  simp [seedLineLift, parentC]
private theorem frac_C (x : FX) : frac (MC x) = algebraMap FX SectionField x :=
  (IsScalarTower.algebraMap_apply FX Param SectionField x).symm
private def jetEval (b : Bool) : ODE →+* (Polynomial SectionField) :=
  eval₂RingHom (eval₂RingHom (Polynomial.C.comp (algebraMap FX SectionField))
    (PC (sliceParameter 3) - PC (slope b (sliceParameter 1)) * PX)) PX
private theorem jetEval_ordinate (G : ODE) : jetEval false G = ordinatePolynomial G := by
  have h : jetEval false = Polynomial.mapRingHom
      (eval₂RingHom (algebraMap FX SectionField) (sliceParameter 3)) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro x
        simp [jetEval]
      · simp [jetEval, slope]
    · simp [jetEval]
  exact RingHom.congr_fun h G
private abbrev ImageIdeal (G : ODE) (b : Bool) : Ideal (Polynomial SectionField) :=
  Ideal.span {jetEval b G}
private def imageNumer (I : Ideal Ambient) (G : ODE) (b : Bool)
    (hi : I.comap jetPlaneIncl = Ideal.span {G}) :
    Source I →+* (Polynomial SectionField) ⧸ ImageIdeal G b :=
  MvPolynomial.eval₂Hom (Ideal.quotientMap (ImageIdeal G b) (jetEval b) (by
    rw [hi, Ideal.span_le]
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Ideal.subset_span rfl))
    ![algebraMap _ _ (sliceParameter 0), algebraMap _ _ (sliceParameter 1),
      algebraMap _ _ (sliceParameter 2)]
private theorem imageParam_compat (I : Ideal Ambient) (G : ODE) (b : Bool)
    (hi : I.comap jetPlaneIncl = Ideal.span {G}) :
    (imageNumer I G b hi).comp (sourceParam I b) =
      (algebraMap SectionField ((Polynomial SectionField) ⧸ ImageIdeal G b)).comp frac := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [sourceParam, parameters, imageNumer, sourceC, Ideal.quotientMap_mk, jetEval, frac_C]
    rfl
  · intro i
    fin_cases i
    · simp [sourceParam, parameters, imageNumer, sliceParameter]
    · simp [sourceParam, parameters, imageNumer, sliceParameter]
    · simp [sourceParam, parameters, imageNumer, sliceParameter]
    · cases b <;>
        simp [sourceParam, parameters, sourceC, imageNumer, Ideal.quotientMap_mk, jetEval,
          slope, sliceParameter] <;> first | rfl | exact sub_add_cancel _ _
private theorem image_to_local (I : Ideal Ambient) (G : ODE) (b : Bool)
    (hi : I.comap jetPlaneIncl = Ideal.span {G}) :
    ∃ f : ((Polynomial SectionField) ⧸ ImageIdeal G b) →+* Local (sourceParam I b),
      Function.Injective f ∧
      f.comp (algebraMap SectionField ((Polynomial SectionField) ⧸ ImageIdeal G b)) =
        coeff (sourceParam I b) := by
  let p := sourceParam I b
  let w : (Polynomial SectionField) →+* Local p :=
    eval₂RingHom (coeff p) (numer p (sourceC I PX))
  have hw : w.comp (jetEval b) = (numer p).comp (sourceC I) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro x
        simp [w, p, jetEval, ← frac_C, sourceParam, parameters]
      · cases b <;> simp [w, p, jetEval, sliceParameter, sourceParam, parameters, slope]
    · simp [w, jetEval]
  have hzero : w (jetEval b G) = 0 := by
    change (w.comp (jetEval b)) G = 0
    rw [hw]
    have hg : G ∈ I.comap jetPlaneIncl := by rw [hi]; exact Ideal.subset_span rfl
    change numer p (MC (qmk (I.comap jetPlaneIncl) G)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero, map_zero]
  have hker : ImageIdeal G b ≤ RingHom.ker w :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hzero))
  let f := Ideal.Quotient.lift (ImageIdeal G b) w (fun z hz => RingHom.mem_ker.mp (hker hz))
  have hf : f.comp (algebraMap SectionField ((Polynomial SectionField) ⧸ ImageIdeal G b)) =
      coeff p := by
    apply RingHom.ext
    intro x
    change f (qmk (ImageIdeal G b) (PC x)) = coeff p x
    simp [f, w]
  let r := descend p (imageNumer I G b hi) _ (imageParam_compat I G b hi)
  have hr := descend_coeff (imageParam_compat I G b hi)
  have hid : r.comp f = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro x
      change (r.comp (f.comp (algebraMap SectionField ((Polynomial SectionField) ⧸ ImageIdeal G b)))) x = _
      rw [hf]
      exact RingHom.congr_fun hr x
    · change r (f (qmk (ImageIdeal G b) PX)) = qmk (ImageIdeal G b) PX
      simp [f, w, r, imageNumer, sourceC, Ideal.quotientMap_mk, jetEval]
  have hinv : Function.LeftInverse r f := fun x => RingHom.congr_fun hid x
  exact ⟨f, hinv.injective, hf⟩
private def jetLine (b : Bool) : SectionAmbient :=
  MX 2 + MC (slope b (sliceParameter 1)) * MX 3 - MC (sliceParameter 3)
private abbrev TargetIdeal (I : Ideal Ambient) (b : Bool) : Ideal SectionAmbient :=
  I.map sectionBase ⊔ Ideal.span {sectionSeedLine, jetLine b}
private abbrev Target (I : Ideal Ambient) (b : Bool) := SectionAmbient ⧸ TargetIdeal I b
private abbrev targetScalar (I : Ideal Ambient) (b : Bool) : SectionField →+* Target I b :=
  algebraMap _ _
private def targetNumer (I : Ideal Ambient) (b : Bool) : Parent I →+* Target I b :=
  MvPolynomial.eval₂Hom
    (Ideal.quotientMap (TargetIdeal I b) sectionBase (Ideal.le_comap_map.trans
      (Ideal.comap_mono le_sup_left)))
    ![targetScalar I b (sliceParameter 0), targetScalar I b (sliceParameter 1)]
@[simp] private theorem targetNumer_parentC (I : Ideal Ambient) (b : Bool) (x : Ambient) :
    targetNumer I b (MC (qmk I x)) = qmk (TargetIdeal I b) (sectionBase x) := by
  simp [targetNumer, Ideal.quotientMap_mk]
@[simp] private theorem targetNumer_X (I : Ideal Ambient) (b : Bool) (i : Fin 2) :
    targetNumer I b (MX i) =
      ![targetScalar I b (sliceParameter 0), targetScalar I b (sliceParameter 1)] i :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem targetParam_compat (I : Ideal Ambient) (b : Bool) :
    (targetNumer I b).comp (parentParam I b) = (targetScalar I b).comp frac := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, parentParam_eq, parameters, MvPolynomial.eval₂Hom_C,
      targetNumer_parentC, sectionBase, MvPolynomial.map_C, frac_C]
    rfl
  · intro i
    fin_cases i
    · simp [parentParam_eq, parameters, sliceParameter]
    · simp [parentParam_eq, parameters, sliceParameter]
    · simp [parentParam_eq, parameters, sectionBase]
      apply sub_eq_zero.mp
      change (qmk (TargetIdeal I b) (MX 0) + qmk (TargetIdeal I b) (MC (sliceParameter 0)) *
        qmk (TargetIdeal I b) (MX 1)) - qmk (TargetIdeal I b) (MC (sliceParameter 2)) = 0
      rw [← map_mul, ← map_add, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span
        (show sectionSeedLine ∈ {sectionSeedLine, jetLine b} by simp)))
    · simp [parentParam_eq, parameters, sectionBase]
      rw [← map_slope (targetScalar I b)]
      apply sub_eq_zero.mp
      change (qmk (TargetIdeal I b) (MX 2) +
        qmk (TargetIdeal I b) (MC (slope b (sliceParameter 1))) *
        qmk (TargetIdeal I b) (MX 3)) - qmk (TargetIdeal I b) (MC (sliceParameter 3)) = 0
      rw [← map_mul, ← map_add, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span
        (show jetLine b ∈ {sectionSeedLine, jetLine b} by simp)))
private theorem map_graph {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (x a y : R) : f x + f a * f y - f (x + a * y) = 0 := by
  simp
private theorem parent_section_extension {T : Type} [CommRing T] (I : Ideal Ambient) (b : Bool)
    (n : Parent I →+* T) (k : SectionField →+* T) (hk : k.comp frac = n.comp (parentParam I b)) :
    ∃ r : Target I b →+* T, r.comp (targetNumer I b) = n := by
  let w : SectionAmbient →+* T := MvPolynomial.eval₂Hom k (fun i => n (parentC I (MX i)))
  have hw : w.comp sectionBase = n.comp (parentC I) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, sectionBase, MvPolynomial.map_C, w, MvPolynomial.eval₂Hom_C,
        ← frac_C]
      simpa only [RingHom.comp_apply, parentParam_eq, parameters, MvPolynomial.eval₂Hom_C]
        using RingHom.congr_fun hk (MC x)
    · intro i
      simp [w, sectionBase]
  have hcoeff (i : Fin 4) : k (sliceParameter i) = n
      (![MX 0, MX 1, parentC I (MX 0) + MX 0 * parentC I (MX 1),
        parentC I (MX 2) + slope b (MX 1) * parentC I (MX 3)] i) := by
    change k (frac (MX i)) = _
    simpa only [RingHom.comp_apply, parentParam_eq, parameters, MvPolynomial.eval₂Hom_X']
      using RingHom.congr_fun hk (MX i)
  have hwC (x : SectionField) : w (MC x) = k x := MvPolynomial.eval₂Hom_C _ _ _
  have hwX (i : Fin 4) : w (MX i) = n (parentC I (MX i)) := MvPolynomial.eval₂Hom_X' _ _ _
  have hw_seed : w sectionSeedLine = 0 := by
    simp only [sectionSeedLine, w.map_sub, w.map_add, w.map_mul, hwX, hwC]
    rw [hcoeff 0, hcoeff 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact map_graph n (parentC I (MX 0)) (MX 0) (parentC I (MX 1))
  have hw_jet : w (jetLine b) = 0 := by
    simp only [jetLine, w.map_sub, w.map_add, w.map_mul, hwX, hwC, map_slope k]
    rw [hcoeff 1, hcoeff 3]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, ← map_slope n]
    exact map_graph n (parentC I (MX 2)) (slope b (MX 1)) (parentC I (MX 3))
  have hker : TargetIdeal I b ≤ RingHom.ker w := by
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hw]
      intro x hx
      apply RingHom.mem_ker.mpr
      change n (MC (qmk I x)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero, map_zero]
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact RingHom.mem_ker.mpr hw_seed
      · exact RingHom.mem_ker.mpr hw_jet
  let r := Ideal.Quotient.lift (TargetIdeal I b) w (fun z hz => RingHom.mem_ker.mp (hker hz))
  have hrC (x : SectionField) : r (targetScalar I b x) = k x := by
    change r (qmk (TargetIdeal I b) (MC x)) = _
    rw [Ideal.Quotient.lift_mk, hwC]
  refine ⟨r, ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change r (targetNumer I b (MC (qmk I x))) = n (parentC I x)
    rw [targetNumer_parentC]
    exact RingHom.congr_fun hw x
  · intro i
    rw [RingHom.comp_apply, targetNumer_X]
    fin_cases i
    · exact (hrC (sliceParameter 0)).trans (hcoeff 0)
    · exact (hrC (sliceParameter 1)).trans (hcoeff 1)
private theorem local_to_target (I : Ideal Ambient) (b : Bool) :
    ∃ f : Local (parentParam I b) →+* Target I b,
      Function.Injective f ∧ f.comp (coeff (parentParam I b)) = targetScalar I b := by
  let p := parentParam I b
  let f := descend p (targetNumer I b) (targetScalar I b) (targetParam_compat I b)
  obtain ⟨r, hr⟩ := parent_section_extension I b (numer p) (coeff p)
    (RingHom.ext (coeff_frac p))
  have hid : r.comp f = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Den.map p)
    apply RingHom.ext
    intro x
    change r (f (numer p x)) = numer p x
    rw [show f (numer p x) = targetNumer I b x from descend_numer _ _]
    exact RingHom.congr_fun hr x
  have hinv : Function.LeftInverse r f := fun x => RingHom.congr_fun hid x
  exact ⟨f, hinv.injective, descend_coeff _⟩
private theorem section_injection (I : Ideal Ambient) (G : ODE) (b : Bool)
    (hi : I.comap jetPlaneIncl = Ideal.span {G}) (hinj : Function.Injective (seedLineLift I)) :
    ∃ f : ((Polynomial SectionField) ⧸ ImageIdeal G b) →ₗ[SectionField] Target I b,
      Function.Injective f := by
  obtain ⟨f, hf, hfC⟩ := image_to_local I G b hi
  obtain ⟨g, hg, hgC⟩ := local_to_target I b
  let m := localMap (sourceParam I b) (seedLineLift I)
  have hm := localMap_injective (sourceParam I b) (seedLineLift I) hinj
  let e : ((Polynomial SectionField) ⧸ ImageIdeal G b) →ₐ[SectionField] Target I b :=
    { g.comp (m.comp f) with
      commutes' := fun x => by
        change (g.comp (m.comp (f.comp (algebraMap SectionField _)))) x = _
        rw [hfC, localMap_coeff, hgC] }
  exact ⟨e.toLinearMap, hg.comp (hm.comp hf)⟩
theorem proof : K1_14_2_2_5.c2 := by
  intro I G hi hinj
  constructor
  · let injects (J : Ideal (Polynomial SectionField)) (L : Ideal SectionAmbient) : Prop :=
      ∃ f : ((Polynomial SectionField) ⧸ J) →ₗ[SectionField] (SectionAmbient ⧸ L), Function.Injective f
    have h : injects (ImageIdeal G false) (TargetIdeal I false) :=
      section_injection I G false hi hinj
    have hsource : ImageIdeal G false = Ideal.span {ordinatePolynomial G} :=
      congrArg (fun z : (Polynomial SectionField) => Ideal.span {z}) (jetEval_ordinate G)
    have hline : jetLine false = MX 2 - MC (sliceParameter 3) := by simp [jetLine, slope]
    have htarget : TargetIdeal I false =
        I.map sectionBase ⊔ Ideal.span {sectionSeedLine, MX 2 - MC (sliceParameter 3)} :=
      congrArg (fun z => I.map sectionBase ⊔ Ideal.span {sectionSeedLine, z}) hline
    rw [hsource, htarget] at h
    exact h
  · exact section_injection I G true hi hinj
end
end K1_14_2_2_5_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_3_2_1
noncomputable section
open K1 K1_14 K1_14_3 K1_14_3_2 Polynomial UniqueFactorizationMonoid
open scoped BigOperators
abbrev seedToJet : Seeds →+* Jet := C.comp C
theorem ordinary_factor {D : Jet} (hi : Irreducible D) (hv : D.natDegree = 0)
    (hs : D ∉ Set.range seedToJet) :
    C (D.coeff 0) = D ∧ Irreducible (D.coeff 0) ∧ 0 < (D.coeff 0).natDegree := by
  have hC := (eq_C_of_natDegree_eq_zero hv).symm
  have hiC : Irreducible (C (D.coeff 0) : Jet) := by rwa [hC]
  refine ⟨hC, ⟨fun h => hiC.not_isUnit (h.map C), ?_⟩, ?_⟩
  · intro a b hab
    have he : (C (D.coeff 0) : Jet) = C a * C b := by rw [← C_mul, hab]
    exact (hiC.isUnit_or_isUnit he).imp isUnit_C.mp isUnit_C.mp
  · by_contra! h
    exact hs ⟨(D.coeff 0).coeff 0, by
      change C (C ((D.coeff 0).coeff 0)) = D
      rw [← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), hC]⟩
theorem markEval_C (z : K) (S : (Polynomial K)) (f : Equation) :
    markEval z S (C f) = atMark f z S := by
  change (C f : Jet).eval₂ _ _ = _
  rw [eval₂_C]
  rfl
theorem markEval_seed (z : K) (S : (Polynomial K)) (a : Seeds) :
    markEval z S (seedToJet a) = graphEval z a := by
  change markEval z S (C (C a)) = _
  rw [markEval_C, atMark, eval₂_C]
theorem markEval_fixed (z : K) (S : (Polynomial K)) (g : JetPlane) :
    markEval z S (fixedEmbedding g) = fixedAt g S := by
  have hgraph : (graphEval z).comp MvPolynomial.C = RingHom.id FX := by
    ext1 a
    exact MvPolynomial.eval_C _
  have hcoeff : (eval₂RingHom (graphEval z) (atX S)).comp
      (Polynomial.mapRingHom MvPolynomial.C) = evalRingHom (atX S) := by
    apply RingHom.ext
    intro f
    change (f.map MvPolynomial.C).eval₂ (graphEval z) (atX S) = f.eval (atX S)
    rw [eval₂_map, hgraph, eval₂_id]
  change (g.map (Polynomial.mapRingHom MvPolynomial.C)).eval₂
    (eval₂RingHom (graphEval z) (atX S)) (atX S.derivative) = g.eval₂ _ _
  rw [eval₂_map, hcoeff]
end
end K1_14_3_2_1
end
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace K1_14_2_2_7_4_4_8
noncomputable section
open K1_14_2_2_7_4_4 K1_13_6_3_5_3_2 IsDedekindDomain
open scoped WithZero IntermediateField.algebraAdjoinAdjoin
variable {F K : Type} [Field F] [Field K] [Algebra F K]
private theorem adjoin_inv (x : K) :
    IntermediateField.adjoin F ({x⁻¹} : Set K) = IntermediateField.adjoin F {x} := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · exact Set.singleton_subset_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self F x))
  · apply Set.singleton_subset_iff.mpr
    change x ∈ IntermediateField.adjoin F ({x⁻¹} : Set K)
    simpa only [inv_inv] using
      (IntermediateField.adjoin F ({x⁻¹} : Set K)).inv_mem
        (IntermediateField.mem_adjoin_simple_self F x⁻¹)
private theorem poleOrder_eq_zero {x : K} (w : Place F K) (h : w.val x ≤ 1) :
    poleOrder w x = 0 := by
  by_cases hx : w.val x = 0
  · simp [poleOrder, hx]
  have hlog := (WithZero.log_le_log hx one_ne_zero).mpr h
  rw [WithZero.log_one] at hlog
  unfold poleOrder
  omega
private theorem valuation_eq_of_equiv {v w : Valuation K ℤᵐ⁰}
    (hv : Function.Surjective v) (hw : Function.Surjective w) (h : v.IsEquiv w) :
    v = w := by
  open WithZero in
  have hsmall {z : ℤᵐ⁰} (hz : z < 1) : z ≤ exp (-1 : ℤ) := by
    apply (lt_mul_exp_iff_le (y := exp (-1 : ℤ)) exp_ne_zero).mp
    simpa only [← exp_add, neg_add_cancel, exp_zero] using hz
  obtain ⟨π, hπ⟩ := hv (WithZero.exp (-1 : ℤ))
  obtain ⟨τ, hτ⟩ := hw (WithZero.exp (-1 : ℤ))
  have hπw : w π = WithZero.exp (-1 : ℤ) := by
    apply le_antisymm
    · apply hsmall
      apply h.lt_one_iff_lt_one.mp
      simp [hπ]
    · rw [← hτ, ← h.le_iff_le, hπ]
      apply hsmall
      apply h.lt_one_iff_lt_one.mpr
      simp [hτ]
  ext a
  by_cases ha : a = 0
  · simp [ha]
  · have hpow (u : Valuation K ℤᵐ⁰) (hu : u π = WithZero.exp (-1 : ℤ)) :
        u (π ^ (-WithZero.log (v a))) = v a := by
      rw [map_zpow₀, hu, ← WithZero.exp_zsmul]
      have hs : (-WithZero.log (v a)) • (-1 : ℤ) = WithZero.log (v a) := by simp
      rw [hs, WithZero.exp_log (v.ne_zero_iff.mpr ha)]
    exact (hpow w hπw).symm.trans (h.eq_iff.mp (hpow v hπ))
section Chart
variable {t : K}
local notation "A" => ParameterRing F K t
local notation "B" => Normalization F K t
local notation "p" => origin F K t
private abbrev parameter : A := ⟨t, Algebra.self_mem_adjoin_singleton F t⟩
private def originEquiv (ht : Transcendental F t) : (A ⧸ p) ≃ₐ[F] F := by
  let e := Polynomial.algEquivOfTranscendental F t ht
  refine (Ideal.quotientEquivAlg (Ideal.span {Polynomial.X}) p e ?_).symm.trans ?_
  · rw [Ideal.map_span, Set.image_singleton]
    unfold origin
    change Ideal.span {parameter} = Ideal.span {e Polynomial.X}
    simp only [e, parameter, Polynomial.algEquivOfTranscendental_apply_X]
  · rw [show (Ideal.span {Polynomial.X} : Ideal (Polynomial F)) =
        Ideal.span {Polynomial.X - Polynomial.C (0 : F)} by rw [map_zero, sub_zero]]
    exact Polynomial.quotientSpanXSubCAlgEquiv (0 : F)
private theorem chart_le_one (w : Place F K) (hw : w.val t < 1) (a : A) :
    w.val (algebraMap A K a) ≤ 1 := by
  obtain ⟨a, ha⟩ := a
  change w.val a ≤ 1
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact hw.le
  | algebraMap c =>
    by_cases hc : c = 0
    · simp [hc]
    · exact (w.trivial c hc).le
  | add a b ha hb hwa hwb =>
    exact (w.val.map_add _ _).trans (max_le hwa hwb)
  | mul a b ha hb hwa hwb =>
    rw [map_mul]
    exact mul_le_one' hwa hwb
private theorem normalization_le_one (w : Place F K) (hw : w.val t < 1) (b : B) :
    w.val (algebraMap B K b) ≤ 1 := by
  let O := w.val.valuationSubring
  let f : A →+* O := (algebraMap A K).codRestrict O.toSubring (chart_le_one w hw)
  let : Algebra A O := f.toAlgebra
  let : IsScalarTower A O K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hb : IsIntegral O (b.val : K) := IsIntegral.tower_top b.property
  exact (Valuation.valuationSubring.integers w.val).isIntegral_iff_v_le_one.mp hb
private def centerMap (w : Place F K) (hw : w.val t < 1) : B →ₐ[F] w.val.valuationSubring :=
  { (algebraMap B K).codRestrict w.val.valuationSubring.toSubring
      (normalization_le_one w hw) with
    commutes' := fun c => Subtype.ext ((IsScalarTower.algebraMap_apply F B K c).symm) }
private def residueMap (w : Place F K) (hw : w.val t < 1) :
    B →ₐ[F] IsLocalRing.ResidueField w.val.valuationSubring :=
  (IsScalarTower.toAlgHom F w.val.valuationSubring _).comp (centerMap w hw)
private def centerIdeal (w : Place F K) (hw : w.val t < 1) : Ideal B :=
  RingHom.ker (residueMap w hw)
private theorem mem_centerIdeal (w : Place F K) (hw : w.val t < 1) (b : B) :
    b ∈ centerIdeal w hw ↔ w.val (algebraMap B K b) < 1 := by
  change IsLocalRing.residue _ (centerMap w hw b) = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff]
  exact w.val.mem_maximalIdeal_iff
private def center (ht : Transcendental F t) (w : Place F K) (hw : w.val t < 1) :
    Ideal.primesOver p B := by
  let P := centerIdeal w hw
  have : P.IsPrime := RingHom.ker_isPrime (residueMap w hw).toRingHom
  refine ⟨P, inferInstance, ⟨(origin_isMaximal ht).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance) ?_⟩⟩
  change Ideal.span {parameter} ≤ P.under A
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change algebraMap A B parameter ∈ centerIdeal w hw
  exact (mem_centerIdeal w hw _).mpr hw
private theorem image_parameter_ne_zero (ht : Transcendental F t) :
    algebraMap A B parameter ≠ 0 := by
  intro h
  exact ht.ne_zero (congrArg Subtype.val h)
private def heightOne (ht : Transcendental F t) (P : Ideal.primesOver p B) :
    HeightOneSpectrum B := by
  have : P.val.LiesOver p := P.property.2
  refine ⟨P.val, P.property.1, ?_⟩
  intro h
  have hmem : algebraMap A B parameter ∈ P.val :=
    (P.val.mem_of_liesOver p _).mp (Ideal.mem_span_singleton_self _)
  rw [h, Ideal.mem_bot] at hmem
  exact image_parameter_ne_zero ht hmem
variable [IsDedekindDomain (Normalization F K t)] [IsFractionRing (Normalization F K t) K]
private theorem center_valuation (ht : Transcendental F t) (w : Place F K) (hw : w.val t < 1) :
    (heightOne ht (center ht w hw)).valuation K = w.val := by
  let v := heightOne ht (center ht w hw)
  have hbelow : v.valuationSubringAtPrime K ≤ w.val.valuationSubring := by
    intro y hy
    rw [v.valuationSubringAtPrime_eq_valuationSubring] at hy
    obtain ⟨a, s, hs⟩ := v.exists_primeCompl_mul_eq_of_integer y hy
    have hsV : w.val (algebraMap B K s) = 1 :=
      le_antisymm (normalization_le_one w hw s)
        (le_of_not_gt fun h => s.property ((mem_centerIdeal w hw s).mpr h))
    change w.val y ≤ 1
    have hval := congrArg (fun b : K => w.val b) hs
    rw [map_mul, hsV, mul_one] at hval
    exact hval.trans_le (normalization_le_one w hw a)
  have hproper : w.val.valuationSubring ≠ ⊤ := by
    rw [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    exact (Valuation.isNontrivial_iff_exists_lt_one w.val).mpr ⟨t, ht.ne_zero, hw⟩
  have hring := (v.valuationSubringAtPrime_eq_valuationSubring (K := K)).symm.trans
    (ValuationSubring.eq_of_le_of_ne_top _ hbelow hproper)
  exact valuation_eq_of_equiv (v.valuation_surjective K) w.surj
    ((Valuation.isEquiv_iff_valuationSubring (v.valuation K) w.val).mpr hring)
private theorem center_injective (ht : Transcendental F t) :
    Function.Injective (fun w : {w : Place F K // w.val t < 1} => center ht w.1 w.2) := by
  rintro ⟨w, hw⟩ ⟨v, hv⟩ h
  apply Subtype.ext
  have he := congrArg (fun P : Ideal.primesOver p B => (heightOne ht P).valuation K) h
  rw [center_valuation ht w hw, center_valuation ht v hv] at he
  cases w
  cases v
  cases he
  rfl
private theorem center_order (ht : Transcendental F t) (w : Place F K) (hw : w.val t < 1) :
    (-WithZero.log (w.val t)).toNat = (center ht w hw).val.ramificationIdx A := by
  let P := center ht w hw
  have : P.val.IsPrime := P.property.1
  have : P.val.LiesOver p := P.property.2
  let v := heightOne ht P
  let b : B := algebraMap A B parameter
  have hb : b ≠ 0 := image_parameter_ne_zero ht
  have hspan : Ideal.map (algebraMap A B) p = Ideal.span {b} := by
    simp only [origin, Ideal.map_span, Set.image_singleton, b, parameter]
  have hmap : Ideal.map (algebraMap A B) p ≠ ⊥ := by
    rw [hspan, ne_eq, Ideal.span_singleton_eq_bot]
    exact hb
  change (-WithZero.log (w.val t)).toNat = P.val.ramificationIdx A
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P.val hmap, hspan]
  rw [← center_valuation ht w hw]
  change (-WithZero.log (v.valuation K (algebraMap B K b))).toNat =
    multiplicity v.asIdeal (Ideal.span {b})
  simp only [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hb,
    WithZero.log_exp, neg_neg, Int.toNat_natCast]
private theorem residueMap_surjective (ht : Transcendental F t)
    (w : Place F K) (hw : w.val t < 1) : Function.Surjective (residueMap w hw) := by
  let P := center ht w hw
  have : P.val.LiesOver p := P.property.2
  have : Ideal.IsMaximal p := origin_isMaximal ht
  have : P.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.val p
  let v := heightOne ht P
  let f := residueMap w hw
  let e : (B ⧸ P.val) →ₐ[F] IsLocalRing.ResidueField w.val.valuationSubring :=
    Ideal.kerLiftAlg f
  let : Field (B ⧸ P.val) := Ideal.Quotient.field P.val
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := w.val.valuationSubring) y
  have ha : v.valuation K (a : K) ≤ 1 := by
    rw [center_valuation ht w hw]
    exact a.property
  obtain ⟨b, d, hbd⟩ := v.exists_primeCompl_mul_eq_of_integer (a : K) ha
  have hd : Ideal.Quotient.mk P.val (d : B) ≠ 0 :=
    fun h => d.property (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk P.val (d : B))⁻¹)
  have hdz : f (d : B) * f z = 1 := by
    change e (Ideal.Quotient.mk P.val (d : B)) * e (Ideal.Quotient.mk P.val z) = 1
    rw [← map_mul, hz, mul_inv_cancel₀ hd, map_one]
  have hmul : a * centerMap w hw d = centerMap w hw b := Subtype.ext hbd
  have hres := congrArg (IsLocalRing.residue w.val.valuationSubring) hmul
  rw [map_mul] at hres
  change IsLocalRing.residue _ a * f d = f b at hres
  refine ⟨b * z, ?_⟩
  change f (b * z) = _
  rw [map_mul, ← hres, mul_assoc, hdz, mul_one]
private theorem center_residue_degree (ht : Transcendental F t)
    (w : Place F K) (hw : w.val t < 1) :
    residueDegree w = (center ht w hw).val.inertiaDeg A := by
  let P := center ht w hw
  have : P.val.LiesOver p := P.property.2
  have : Ideal.IsMaximal p := origin_isMaximal ht
  have : P.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.val p
  let e : (B ⧸ P.val) ≃ₐ[F] IsLocalRing.ResidueField w.val.valuationSubring :=
    Ideal.quotientKerAlgEquivOfSurjective (residueMap_surjective ht w hw)
  change Module.finrank F (IsLocalRing.ResidueField w.val.valuationSubring) = P.val.inertiaDeg A
  rw [← e.toLinearEquiv.finrank_eq, Ideal.inertiaDeg_eq_of_isMaximal p P.val]
  let e₀ := (originEquiv ht).symm
  apply Algebra.finrank_eq_of_equiv_equiv e₀.toRingEquiv (RingEquiv.refl (B ⧸ P.val))
  apply RingHom.ext
  intro c
  change algebraMap (A ⧸ p) (B ⧸ P.val) (e₀ c) = algebraMap F (B ⧸ P.val) c
  have he₀ : e₀ c = algebraMap F (A ⧸ p) c := by
    simpa only [Algebra.algebraMap_self_apply] using e₀.commutes c
  rw [he₀, ← IsScalarTower.algebraMap_apply F (A ⧸ p) (B ⧸ P.val)]
end Chart
theorem proof : K1_14_2_2_7_4_4.c8 := by
  classical
  intro F K _ _ _ x S hx
  let t := x⁻¹
  have ht : Transcendental F t := fun hi => hx.1 (IsAlgebraic.inv_iff.mp hi)
  let A := ParameterRing F K t
  let B := Normalization F K t
  let L := IntermediateField.adjoin F ({t} : Set K)
  let p := origin F K t
  have hL : L = IntermediateField.adjoin F ({x} : Set K) := adjoin_inv x
  have : Module.Finite L K := hL.symm ▸ hx.2.1
  have : Algebra.IsSeparable L K := hL.symm ▸ hx.2.2
  have : IsPrincipalIdealRing A := parameterRing_pid ht
  have : Module.IsTorsionFree A K := .trans_faithfulSMul A L K
  have : Module.Free A B := IsIntegralClosure.module_free A L K B
  have : Module.Finite A B := IsIntegralClosure.finite A L K B
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A L K B
  have : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension L K
  have : Ideal.IsMaximal p := origin_isMaximal ht
  have : p.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  let T := S.subtype (fun w : Place F K => w.val t < 1)
  let centerOf : {w : Place F K // w.val t < 1} ↪ (Ideal.primesOver p B) :=
    ⟨fun w => center ht w.val w.property, center_injective ht⟩
  let weight (P : Ideal.primesOver p B) := P.val.ramificationIdx A * P.val.inertiaDeg A
  calc
    poleDegree S x = ∑ w ∈ T, residueDegree w.val * poleOrder w.val x := by
      dsimp only [T]
      rw [Finset.sum_subtype_eq_sum_filter (fun w : Place F K => residueDegree w * poleOrder w x)]
      unfold poleDegree
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro w hwS hw
      have h : w.val x ≤ 1 := by
        by_contra! h
        exact hw (Finset.mem_filter.mpr ⟨hwS, by
          change w.val x⁻¹ < 1
          rw [map_inv₀]
          exact inv_lt_one_of_one_lt₀ h⟩)
      simp [poleOrder_eq_zero w h]
    _ = ∑ P ∈ T.map centerOf, weight P := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro w _
      have ho := center_order ht w.val w.property
      have hlog : (-WithZero.log (w.val.val t)).toNat = poleOrder w.val x := by
        simp [t, poleOrder, map_inv₀, WithZero.log_inv]
      rw [hlog] at ho
      change _ = weight (center ht w.val w.property)
      rw [center_residue_degree ht w.val w.property, ho]
      exact Nat.mul_comm _ _
    _ ≤ ∑ P : Ideal.primesOver p B, weight P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = Module.finrank A B := Ideal.sum_ramification_inertia_eq_finrank p B
    _ = Module.finrank L K := IsIntegralClosure.rank A L K B
    _ = _ := congrArg (fun M : IntermediateField F K => Module.finrank M K) hL
end
end K1_14_2_2_7_4_4_8
end
end
end
end PackLegacyPart148

section PackSliceParameterRing
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_2_4
noncomputable section
open K1 K1_14 Polynomial
open scoped BigOperators
abbrev ParameterRing (n : ℕ) := MvPolynomial (Fin n) L
abbrev FamilyEquation (n : ℕ) := Polynomial (Polynomial (ParameterRing n))
abbrev SourceRing (n : ℕ) := MvPolynomial (Option (Fin n)) FX
def specialize {n : ℕ} (f : FamilyEquation n) (t : Fin n → L) :
    Polynomial (Polynomial L) :=
  f.map (Polynomial.mapRingHom (MvPolynomial.eval t))
def FamilyDegree {n : ℕ} (f : FamilyEquation n) (g : ℕ) : Prop :=
  f.natDegree ≤ g ∧ ∀ i j, ((f.coeff i).coeff j).totalDegree ≤ 1
def markedPoint {n : ℕ} (t : Fin n → L) (S : (Polynomial K)) : Option (Fin n) → FX
  | none => atX S
  | some j => algebraMap L FX (t j)
def taylorPower (d : ℕ) : ℕ := 2 * d - 1
def ordinateBound (d g : ℕ) : ℕ := 1 + taylorPower d * (g - 1)
abbrev SliceField (n : ℕ) := FractionRing (SourceRing n)
abbrev SliceAmbient (n : ℕ) := MvPolynomial (Option (Fin n)) (SliceField n)
def sliceVariable {n : ℕ} (i : Option (Fin n)) : SliceField n :=
  algebraMap (SourceRing n) (SliceField n) (MvPolynomial.X i)
def parameterCut (n : ℕ) : SliceAmbient n :=
  (∑ j : Fin n, MvPolynomial.C (sliceVariable (some j)) * MvPolynomial.X (some j)) -
    MvPolynomial.C (sliceVariable (n := n) none)
def ordinateCut (n : ℕ) : SliceAmbient n :=
  MvPolynomial.X none - MvPolynomial.C (sliceVariable (n := n) none)
abbrev SectionRing {n : ℕ} (J : Ideal (SourceRing n)) (q : SliceAmbient n) :=
  SliceAmbient n ⧸
    (J.map (MvPolynomial.map (algebraMap FX (SliceField n))) ⊔ Ideal.span {q})
structure SliceBounds {n : ℕ} (J : Ideal (SourceRing n)) (Dparam Dy : ℕ) : Prop where
  parameter_finite : Module.Finite (SliceField n) (SectionRing J (parameterCut n))
  parameter_length : Module.finrank (SliceField n) (SectionRing J (parameterCut n)) ≤ Dparam
  ordinate_finite : Module.Finite (SliceField n) (SectionRing J (ordinateCut n))
  ordinate_length : Module.finrank (SliceField n) (SectionRing J (ordinateCut n)) ≤ Dy
structure RegularChart (U : Finset K) (s : K → (Polynomial K)) (g H n : ℕ) where
  equation : FamilyEquation n
  equation_degree : FamilyDegree equation g
  parameter : K → Fin n → L
  source : Ideal (SourceRing n)
  source_prime : source.IsPrime
  source_dim : (MvPolynomial.affineHilbertPolynomial source).natDegree ≤ 1
  slices : SliceBounds source (g * H) H
  lies_on : ∀ γ ∈ U, markedPoint (parameter γ) (s γ) ∈ MvPolynomial.zeroLocus FX source
  root : ∀ γ ∈ U, (specialize equation (parameter γ)).eval (liftPoly (s γ)) = 0
  simple : ∀ γ ∈ U, (specialize equation (parameter γ)).derivative.eval (liftPoly (s γ)) ≠ 0
structure TaylorForms (n a b : ℕ) where
  denominator : SourceRing n
  numerator : K → SourceRing n
  denominator_bound : denominator ∈ MvPolynomial.restrictBidegree (Fin n) FX a b
  numerator_bound : ∀ x, numerator x ∈ MvPolynomial.restrictBidegree (Fin n) FX a b
def TaylorForms.Recovers {n a b : ℕ} (C : TaylorForms n a b)
    (t : Fin n → L) (S : (Polynomial K)) : Prop :=
  let ev := MvPolynomial.aeval (markedPoint t S)
  ev C.denominator ≠ 0 ∧
    ∀ x, ev (C.numerator x) = ev C.denominator * seedEmbedding (S.eval x)
abbrev LinearRing (n a b : ℕ) :=
  MvPolynomial (MvPolynomial.bidegreeExponents (Fin n) a b) FX
def linearIdeal {n : ℕ} (a b : ℕ) (J : Ideal (SourceRing n)) :
    Ideal (LinearRing n a b) :=
  J.comap (MvPolynomial.bidegreeMap (Fin n) FX a b)
end
end K1_14_2_4
end
section
namespace K1_14_2_4_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4
open scoped Polynomial BigOperators
abbrev ConstantSeeds := MvPolynomial (Fin 2) L
abbrev constantIdeal (C₀ : ConstantSeeds) : Ideal ConstantSeeds := Ideal.span {C₀}
instance (C₀ : ConstantSeeds) [h : Fact (Irreducible C₀)] : (constantIdeal C₀).IsPrime :=
  (Ideal.span_singleton_prime h.out.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp h.out)
abbrev ConstantSeedRing (C₀ : ConstantSeeds) := ConstantSeeds ⧸ constantIdeal C₀
abbrev ConstantSeedField (C₀ : ConstantSeeds) := FractionRing (ConstantSeedRing C₀)
abbrev ConstantSeedX (C₀ : ConstantSeeds) := FractionRing (Polynomial (ConstantSeedField C₀))
def constToSeed (C₀ : ConstantSeeds) : L →+* ConstantSeedField C₀ :=
  (algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)).comp
    ((Ideal.Quotient.mk (constantIdeal C₀)).comp MvPolynomial.C)
def seedCoordinate (C₀ : ConstantSeeds) (i : Fin 2) : ConstantSeedField C₀ :=
  algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)
    (Ideal.Quotient.mk (constantIdeal C₀) (MvPolynomial.X i))
def insertX (C₀ : ConstantSeeds) : (Polynomial (ConstantSeedField C₀)) →+* ConstantSeedX C₀ :=
  algebraMap _ _
def insertConstant (C₀ : ConstantSeeds) : ConstantSeedField C₀ →+* ConstantSeedX C₀ :=
  (insertX C₀).comp Polynomial.C
def extendX (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] : FX →+* ConstantSeedX C₀ :=
  IsFractionRing.map (j := Polynomial.mapRingHom (constToSeed C₀))
    (Polynomial.map_injective (constToSeed C₀) (constToSeed C₀).injective)
def seedEquation (C₀ : ConstantSeeds) : Ideal Seeds :=
  Ideal.span {MvPolynomial.map ((algebraMap (Polynomial L) FX).comp (Polynomial.C : L →+* (Polynomial L))) C₀}
def genericRootMap (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    RootAmbient →+* (Polynomial (ConstantSeedX C₀)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (extendX C₀))
    ![Polynomial.C (insertConstant C₀ (seedCoordinate C₀ 0)),
      Polynomial.C (insertConstant C₀ (seedCoordinate C₀ 1)), Polynomial.X]
structure PrimitiveRoot (C₀ : ConstantSeeds) [Fact (Irreducible C₀)]
    (J : Ideal RootAmbient) (g : ℕ) where
  equation : (Polynomial ((Polynomial (ConstantSeedField C₀))))
  primitive : equation.IsPrimitive
  degree : equation.natDegree = g
  irreducible : Irreducible (equation.map (insertX C₀))
  contraction : J = (Ideal.span {equation.map (insertX C₀)}).comap (genericRootMap C₀)
structure CoefficientChart {C₀ : ConstantSeeds} [Fact (Irreducible C₀)]
    {J : Ideal RootAmbient} {g : ℕ} (R : PrimitiveRoot C₀ J g) (n : ℕ) where
  coordinate : Fin n → ConstantSeedField C₀
  scale : (ConstantSeedField C₀)ˣ
  equation : FamilyEquation n
  degree : FamilyDegree equation g
  generic_eq : equation.map
      (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (constToSeed C₀) coordinate)) =
    Polynomial.C (Polynomial.C (scale : ConstantSeedField C₀)) * R.equation
  coordinates_are_coefficients : ∀ i, ∃ j k,
    coordinate i = ((Polynomial.C (Polynomial.C (scale : ConstantSeedField C₀)) *
      R.equation).coeff j).coeff k
  normalized : ∃ ℓ : Fin n → L, (∑ i, constToSeed C₀ (ℓ i) * coordinate i) = 1
abbrev ChartBaseRing (n : ℕ) := MvPolynomial (Fin 2 ⊕ Fin n) FX
abbrev ParameterGeometry (n : ℕ) := MvPolynomial (Fin n) FX
def parameterInclusion (n : ℕ) : ParameterGeometry n →+* ChartBaseRing n :=
  (MvPolynomial.rename Sum.inr).toRingHom
def chartBaseMap {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    ChartBaseRing n →+* ConstantSeedX C₀ :=
  MvPolynomial.eval₂Hom (extendX C₀)
    (Sum.elim (insertConstant C₀ ∘ seedCoordinate C₀) (insertConstant C₀ ∘ A.coordinate))
def chartBase {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) : Ideal (ChartBaseRing n) :=
  RingHom.ker (chartBaseMap A)
def chartRootMap {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    SourceRing n →+* (Polynomial (ConstantSeedX C₀)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (extendX C₀))
    (fun i => i.elim Polynomial.X (Polynomial.C ∘ insertConstant C₀ ∘ A.coordinate))
def chartSource {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) : Ideal (SourceRing n) :=
  (Ideal.span {R.equation.map (insertX C₀)}).comap (chartRootMap A)
def baseMark {n : ℕ} (z : K) (t : Fin n → L) : Fin 2 ⊕ Fin n → FX :=
  Sum.elim ![seedEmbedding z, (seedEmbedding z) ^ p] (fun i => algebraMap L FX (t i))
def baseCut (n : ℕ) : MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n) :=
  (∑ i : Fin n, MvPolynomial.C (sliceVariable (some i)) * MvPolynomial.X (Sum.inr i)) -
    MvPolynomial.C (sliceVariable (n := n) none)
abbrev BaseSection {n : ℕ} (B : Ideal (ChartBaseRing n)) :=
  MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n) ⧸
    (B.map (MvPolynomial.map (algebraMap FX (SliceField n))) ⊔ Ideal.span {baseCut n})
structure BaseHeight {n : ℕ} (B : Ideal (ChartBaseRing n)) (H : ℕ) : Prop where
  dimension : (MvPolynomial.affineHilbertPolynomial B).natDegree ≤ 1
  finite : Module.Finite (SliceField n) (BaseSection B)
  length : Module.finrank (SliceField n) (BaseSection B) ≤ H
end
end K1_14_2_4_1
end
end
end PackSliceParameterRing

section PackSliceRegularity
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
namespace K1_14_2_4_3
noncomputable section
open K1_14 K1_14_2_4 MvPolynomial
abbrev extendedIdeal {n : ℕ} (J : Ideal (SourceRing n)) : Ideal (SliceAmbient n) :=
  J.map (MvPolynomial.map (algebraMap FX (SliceField n)))
abbrev ExtendedRing {n : ℕ} (J : Ideal (SourceRing n)) :=
  SliceAmbient n ⧸ extendedIdeal J
abbrev box {n : ℕ} (J : Ideal (SourceRing n)) (u v : ℕ) :
    Submodule (SliceField n) (ExtendedRing J) :=
  quotientBidegreeLE (extendedIdeal J) u v
abbrev cutClass {n : ℕ} (J : Ideal (SourceRing n)) (q : SliceAmbient n) :
    ExtendedRing J :=
  Ideal.Quotient.mk (extendedIdeal J) q
def BoundaryRegular {n : ℕ} (J : Ideal (SourceRing n)) (q : SliceAmbient n)
    (du dv : ℕ) : Prop :=
  ∃ N : ℕ, ∀ u v : ℕ, N ≤ u → N ≤ v →
    (∀ x ∈ box J (u + 1) v, cutClass J q * x ∈ box J (u + du) (v + dv) → x ∈ box J u v) ∧
    (∀ x ∈ box J u (v + 1), cutClass J q * x ∈ box J (u + du) (v + dv) → x ∈ box J u v)
end
end K1_14_2_4_3
end
section
namespace K1_14_2_4
noncomputable section
open K1 K1_14 K1_14_2 Polynomial MvPolynomial Finset
open scoped BigOperators
def c3 : Prop :=
  ∀ (n a b Dparam Dy : ℕ), 0 < a → 0 < b →
    ∀ J : Ideal (SourceRing n), J.IsPrime →
      (affineHilbertPolynomial J).natDegree = 1 → SliceBounds J Dparam Dy →
      affineDegree (linearIdeal a b J) ≤ ((b * Dparam + a * Dy : ℕ) : ℚ)
theorem proper_section_card {σ : Type} [Finite σ]
    {P : Ideal (MvPolynomial σ FX)} [P.IsPrime]
    (B : Finset K) (point : K → σ → FX) (hinj : Set.InjOn point (B : Set K))
    {q : MvPolynomial σ FX} (hq : q ∉ P) (hlinear : q.totalDegree ≤ 1)
    (hpoints : ∀ γ ∈ B, point γ ∈ zeroLocus FX (P ⊔ Ideal.span {q}))
    {D : ℕ} (hdim : (affineHilbertPolynomial P).natDegree ≤ 1)
    (hdeg : (affineHilbertPolynomial P).natDegree = 1 → affineDegree P ≤ (D : ℚ)) :
    B.card ≤ D := by
  classical
  let comps := (P ⊔ Ideal.span {q}).minimalPrimesFinset
  let slice (Q : Ideal (MvPolynomial σ FX)) := B.filter fun γ => point γ ∈ zeroLocus FX Q
  have cover (γ : K) (hγ : γ ∈ B) : ∃ Q ∈ comps, γ ∈ slice Q := by
    obtain ⟨Q, hQ, hγQ⟩ :=
      exists_retainedMinimalPrime_of_mem_zeroLocus _ 1 _ (hpoints γ hγ) (by simp)
    exact ⟨Q, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,
      mem_filter.mpr ⟨hγ, hγQ⟩⟩
  have dim (Q : Ideal (MvPolynomial σ FX)) (hQ : Q ∈ comps) :
      (affineHilbertPolynomial Q).natDegree + 1 = (affineHilbertPolynomial P).natDegree :=
    principalCut_natDegree_affineHilbertPolynomial_add_one hq (Ideal.mem_minimalPrimesFinset.mp hQ)
  by_cases hcurve : (affineHilbertPolynomial P).natDegree = 1
  · have local_count (Q : Ideal (MvPolynomial σ FX)) (hQ : Q ∈ comps) :
        ((slice Q).card : ℚ) ≤ affineDegree Q := by
      obtain ⟨hfinite, hn⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := FX) Q
        (by have := dim Q hQ; omega)
      let im := (slice Q).image point
      have hsub : (im : Set _) ⊆ zeroLocus FX Q := by
        intro x hx
        obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hγ).2
      have h := Set.ncard_le_ncard hsub hfinite
      rw [Set.ncard_coe_finset, card_image_of_injOn (hinj.mono (filter_subset _ _))] at h
      exact (Nat.cast_le.mpr h).trans hn
    have hsum : B.card ≤ ∑ Q ∈ comps, (slice Q).card :=
      (card_le_card fun γ hγ => mem_biUnion.mpr (cover γ hγ)).trans card_biUnion_le
    have hsumQ : (B.card : ℚ) ≤ ∑ Q ∈ comps, ((slice Q).card : ℚ) := by exact_mod_cast hsum
    have hbudget : (∑ Q ∈ comps, affineDegree Q) ≤ affineDegree P := by
      simpa only [comps, Nat.cast_one, one_mul] using
        principalCut_sum_affineDegree_minimalPrimes_le hq hlinear
    exact_mod_cast hsumQ.trans ((sum_le_sum local_count).trans (hbudget.trans (hdeg hcurve)))
  · have hB : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      obtain ⟨Q, hQ, _⟩ := cover γ hγ
      have := dim Q hQ
      omega
    simp [hB]
end
end K1_14_2_4
end
end
end PackSliceRegularity

section PackSliceEmbeddings
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_2_4_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4
open scoped Polynomial
def c1 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g : ℕ),
    J.IsPrime → J.comap rootSeeds = seedEquation C₀ →
    Module.Finite SeedField (RootSeedSection J) →
    Module.finrank SeedField (RootSeedSection J) = C₀.totalDegree * g → 0 < g →
    Nonempty (PrimitiveRoot C₀ J g)
def c2 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g : ℕ)
    (R : PrimitiveRoot C₀ J g) (T : Finset K) (z : K → K) (s : K → (Polynomial K)),
    (∀ γ ∈ T, OnRoot J (z γ) (s γ)) →
    ∃ (n : ℕ) (A : CoefficientChart R n) (t : K → Fin n → L),
      (∀ γ ∈ T, baseMark (z γ) (t γ) ∈ MvPolynomial.zeroLocus FX (chartBase (C₀ := C₀) A)) ∧
      (∀ γ ∈ T, markedPoint (t γ) (s γ) ∈ MvPolynomial.zeroLocus FX (chartSource (C₀ := C₀) A)) ∧
      (∀ γ ∈ T, (specialize A.equation (t γ)).eval (liftPoly (s γ)) = 0)
def c3 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g H n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n),
    0 < g → Module.Finite SeedField (RootYSection J) →
    Module.finrank SeedField (RootYSection J) ≤ H → BaseHeight (chartBase (C₀ := C₀) A) H
def c4 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g H n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n),
    BaseHeight (chartBase (C₀ := C₀) A) H → Module.Finite SeedField (RootYSection J) →
    Module.finrank SeedField (RootYSection J) ≤ H →
    (MvPolynomial.affineHilbertPolynomial (chartSource (C₀ := C₀) A)).natDegree ≤ 1 ∧
    SliceBounds (chartSource (C₀ := C₀) A) (g * H) H
def c5 : Prop :=
  ∀ (n H : ℕ) (B : Ideal (ChartBaseRing n)), B.IsPrime → BaseHeight B H →
    ∀ (q : ParameterGeometry n), parameterInclusion n q ∉ B →
    ∀ (V : Finset K) (pt : K → Fin 2 ⊕ Fin n → FX), Set.InjOn pt (V : Set K) →
      (∀ γ ∈ V, pt γ ∈ MvPolynomial.zeroLocus FX B ∧
        MvPolynomial.aeval (pt γ) (parameterInclusion n q) = 0) →
      V.card ≤ q.totalDegree * H
end
end K1_14_2_4_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace K1_14_2_4_1_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g n : ℕ}
abbrev rootPolynomial (R : PrimitiveRoot C₀ J g) := R.equation.map (insertX C₀)
abbrev RootField (R : PrimitiveRoot C₀ J g) := AdjoinRoot (rootPolynomial (C₀ := C₀) R)
instance (R : PrimitiveRoot C₀ J g) : Fact (Irreducible (rootPolynomial (C₀ := C₀) R)) :=
  ⟨R.irreducible⟩
scoped instance seedXAlgebra (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    Algebra FX (ConstantSeedX C₀) := (extendX C₀).toAlgebra
abbrev BaseRing {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :=
  ChartBaseRing n ⧸ chartBase (C₀ := C₀) A
def baseEmbedding {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    BaseRing (C₀ := C₀) A →ₐ[FX] ConstantSeedX C₀ :=
  Ideal.kerLiftAlg {
    toRingHom := chartBaseMap (C₀ := C₀) A
    commutes' a := MvPolynomial.eval₂Hom_C _ _ a }
def originalEmbedding (R : PrimitiveRoot C₀ J g) :
    (RootAmbient ⧸ J) →ₐ[FX] RootField (C₀ := C₀) R :=
  Ideal.Quotient.liftₐ J
    { toRingHom := (AdjoinRoot.mk (rootPolynomial (C₀ := C₀) R)).comp (genericRootMap C₀)
      commutes' a := by
        change ((AdjoinRoot.mk (rootPolynomial (C₀ := C₀) R)).comp (genericRootMap C₀)) (MvPolynomial.C a) =
          algebraMap FX (RootField (C₀ := C₀) R) a
        rw [RingHom.comp_apply, genericRootMap, MvPolynomial.eval₂Hom_C,
          RingHom.comp_apply, AdjoinRoot.mk_C]
        exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f := rootPolynomial (C₀ := C₀) R)).symm a }
    (fun f hf => by
      rw [R.contraction] at hf
      exact (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {rootPolynomial (C₀ := C₀) R})).mpr hf)
def imageEmbedding {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    (SourceRing n ⧸ chartSource (C₀ := C₀) A) →ₐ[FX] RootField (C₀ := C₀) R :=
  Ideal.Quotient.liftₐ (chartSource (C₀ := C₀) A)
    { toRingHom := (AdjoinRoot.mk (rootPolynomial (C₀ := C₀) R)).comp (chartRootMap (C₀ := C₀) A)
      commutes' a := by
        change ((AdjoinRoot.mk (rootPolynomial (C₀ := C₀) R)).comp (chartRootMap (C₀ := C₀) A)) (MvPolynomial.C a) =
          algebraMap FX (RootField (C₀ := C₀) R) a
        rw [RingHom.comp_apply, chartRootMap, MvPolynomial.eval₂Hom_C,
          RingHom.comp_apply, AdjoinRoot.mk_C]
        exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f := rootPolynomial (C₀ := C₀) R)).symm a }
    (fun _ hf => (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {rootPolynomial (C₀ := C₀) R})).mpr hf)
open scoped TensorProduct
abbrev Other {ι : Type} (offset : ι) := {i : ι // i ≠ offset}
abbrev CutField (k ι : Type) [Field k] := FractionRing (MvPolynomial ι k)
def genericVariable {k ι : Type} [Field k] (i : ι) : CutField k ι :=
  algebraMap (MvPolynomial ι k) (CutField k ι) (MvPolynomial.X i)
def offsetMap {k ι A : Type} [Field k] [CommRing A] [Algebra k A]
    (offset : ι) (u : MvPolynomial (Other offset) A) :
    MvPolynomial ι k →+* MvPolynomial (Other offset) A := by
  classical
  exact MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k A))
    (fun i => if hi : i = offset then u else MvPolynomial.X ⟨i, hi⟩)
abbrev offsetAlgebra {k ι A : Type} [Field k] [CommRing A] [Algebra k A]
    (offset : ι) (u : MvPolynomial (Other offset) A) :
    Algebra (MvPolynomial ι k) (MvPolynomial (Other offset) A) :=
  (offsetMap (k := k) offset u).toAlgebra
abbrev GenericFibre (k : Type) [Field k] {ι A : Type} [CommRing A] [Algebra k A]
    (offset : ι) (u : MvPolynomial (Other offset) A) :=
  letI := offsetAlgebra (k := k) offset u
  CutField k ι ⊗[MvPolynomial ι k] MvPolynomial (Other offset) A
def cutAtOffset {k ι σ : Type} [Field k] (offset : ι)
    (u : MvPolynomial (Other offset) (MvPolynomial σ k)) :
    MvPolynomial σ (CutField k ι) :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap k (CutField k ι)))
      (fun i => MvPolynomial.C (genericVariable i.val)) u -
    MvPolynomial.C (genericVariable offset)
abbrev PresentedSection {k ι σ : Type} [Field k] (offset : ι)
    (I : Ideal (MvPolynomial σ k)) (u : MvPolynomial (Other offset) (MvPolynomial σ k)) :=
  MvPolynomial σ (CutField k ι) ⧸
    (I.map (MvPolynomial.map (algebraMap k (CutField k ι))) ⊔ Ideal.span {cutAtOffset offset u})
def parameterForm {n : ℕ} {A : Type} [CommRing A] (x : Fin n → A) :
    MvPolynomial (Other (none : Option (Fin n))) A :=
  ∑ i, MvPolynomial.X ⟨some i, Option.some_ne_none i⟩ * MvPolynomial.C (x i)
def LengthBound (F M : Type) [Field F] [AddCommGroup M] [Module F M] (d : ℕ) : Prop :=
  Module.Finite F M ∧ Module.finrank F M ≤ d
end
end K1_14_2_4_1_4
end
end
end PackSliceEmbeddings
