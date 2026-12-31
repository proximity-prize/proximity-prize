import ProximityPrize.SubmissionLower.LegacyPart163
import ArkLib.Data.MvPolynomial.WeightAtMost
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
import ArkLib.ToMathlib.RingTheory.MvPolynomial.CoefficientEvaluation
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.Tactic.ClearExcept
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import ArkLib.Data.Finset.WeightedSimplex
import Mathlib.RingTheory.Nilpotent.Basic
import ArkLib.ToMathlib.MvPolynomial.SupportWeight

section PackLegacyPart216
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
-- Source module LegacyPart215
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_KoalaRectPoleLocal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace KoalaRectPole
noncomputable section
open Polynomial
open K1_14 (Shape)
open K1_14_1 (jetConstant otherBlock)
open K1_14_1_7 K1_14_1_7_2
open P1_7_1 (columnCount groupedPoleMoment poleRows)
open P1_7_1_1 (Column Offset Pivot bounded_pole_minors firstJet input outputLength pascal_spans poleMatrix polynomialTest polynomialTests_to_poleMatrix rowIndex rowIndex_sum)
open scoped BigOperators Matrix Polynomial
open P1_7_1_1 (polynomialTest_apply side_degrees)
def RectSupport {F : Type} [CommSemiring F] (U : Fin 2 → ℕ) (P : TrueSource F) : Prop :=
  ∀ j i a e, sourceCoeff P j i a e ≠ 0 → ∀ z, e z ≤ U z
def rectWindow {F : Type} [Field F] (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) (g : Seed F) : Prop :=
  ∀ z, g.degreeOf z ≤ U z + if z = side then d else 0
theorem rect_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {U : Fin 2 → ℕ} {P : TrueSource R} (hP : RectSupport U P) :
    RectSupport U (mapSource f P) := by
  intro j i a e hne
  apply hP j i a e
  intro hz
  apply hne
  simpa [sourceCoeff, mapSource, Polynomial.coeff_map, MvPolynomial.coeff_map] using
    (congrArg f hz).trans (map_zero f)
theorem rect_combination {F ι : Type} [Field F] [Fintype ι]
    {U : Fin 2 → ℕ} {P : ι → TrueSource F} (hP : ∀ k, RectSupport U (P k)) (v : ι → F) :
    RectSupport U (Fintype.linearCombination F P v) := by
  intro j i a e hne z
  by_contra hbad
  apply hne
  change readCoeff j i a e (Fintype.linearCombination F P v) = 0
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have he : sourceCoeff (P k) j i a e = 0 := by
    by_contra hz
    exact hbad (hP k j i a e hz z)
  rw [map_smul]
  change v k • sourceCoeff (P k) j i a e = 0
  rw [he, smul_zero]
private theorem taylor_coordinate {F : Type} [Field F] (α : F) (P : TrueSource F)
    {U : Fin 2 → ℕ} (hP : RectSupport U P) (j i t : ℕ) (z : Fin 2) :
    (inputTaylorCoeff α j i t P).degreeOf z ≤ U z := by
  have hc (a : ℕ) : (((P.coeff j).coeff i).coeff a).degreeOf z ≤ U z := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro e he
    exact hP j i a e (MvPolynomial.mem_support_iff.mp he) z
  rw [inputTaylorCoeff_apply, inputTaylor, taylor_coeff, eval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
  rw [hasseDeriv_coeff]
  have he :
      ((k + t).choose t : Seed F) * ((P.coeff j).coeff i).coeff (k + t) *
          (algebraMap F (Seed F) α) ^ k =
        MvPolynomial.C (((k + t).choose t : F) * α ^ k) *
          ((P.coeff j).coeff i).coeff (k + t) := by
    simp only [MvPolynomial.algebraMap_eq, map_mul, map_pow, map_natCast]
    ring
  rw [he]
  exact (MvPolynomial.degreeOf_mul_le _ _ _).trans
    (by simpa only [MvPolynomial.degreeOf_C, zero_add] using hc (k + t))
theorem polynomialTest_rect {F : Type} [Field F] {s : Shape} {t : Offset s}
    (α : F) (side : Fin 2) (v : Column s t → (Polynomial F)) {U : Fin 2 → ℕ} {d : ℕ}
    (hd : ∀ u, (v u).natDegree ≤ d) {P : TrueSource F} (hP : RectSupport U P) :
    rectWindow U d side (polynomialTest α side v P) := by
  intro z
  rw [polynomialTest_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun u _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hg : (input α u P).degreeOf z ≤ U z := taylor_coordinate α P hP _ _ _ _
  have hf := side_degrees side (v u)
  by_cases hz : z = side
  · rw [ite_eq_left hz]
    have hv := (MvPolynomial.degreeOf_le_totalDegree ((v u).toMvPolynomial side) z).trans
      (hf.2.trans (hd u))
    exact (Nat.add_le_add hv hg).trans_eq (Nat.add_comm _ _)
  · have ho : z = otherBlock side := by fin_cases z <;> fin_cases side <;> simp_all [otherBlock]
    have hv : ((v u).toMvPolynomial side).degreeOf z ≤ 0 := ho.symm ▸ hf.1
    simpa only [ite_eq_right hz, zero_add, add_zero] using Nat.add_le_add hv hg
def LocalTests : Prop :=
  ∀ (F : Type) [Field F] [CharP F K1.p] (s : Shape),
    s.B < K1.p → ∀ (U : Fin 2 → ℕ) (H : (Polynomial F)) (lift : (Polynomial (SeedFrac F)))
      (α : F) (side : Fin 2) (a b c : F),
      H.eval α = 0 → H.derivative.eval α ≠ 0 → b ≠ 0 →
      lift.eval (algebraMap F (SeedFrac F) α) = residue side a b c →
      ∃ d : Fin (poleRows s) → ℕ,
        (∑ r, d r) ≤ groupedPoleMoment s.B s.J ∧
        ∃ tests : Fin (poleRows s) → TrueSource F →ₗ[F] Seed F,
          (∀ r P, RectSupport U P → rectWindow U (d r) side (tests r P)) ∧
          ∀ P, Shaped s P → (∀ r, tests r P = 0) →
            (jetConstant ((Polynomial.X (R := SeedFrac F) -
                Polynomial.C (algebraMap F (SeedFrac F) α)) ^ (s.B+s.J)) :
              JetPolys (SeedFrac F)) ∣ forward H lift P
theorem local_of_children (hLocal : P1_7_1_1.c1) (hBasis : P1_7_1_1.c2) : LocalTests := by
  classical
  intro F _ _ s _ U H lift α side a b c hH _ hb hz
  have hRows (t : Offset s) :=
    hBasis F (Pivot s t) (Column s t) _ _ (bounded_pole_minors F s t a b c hb)
  choose Q L d hL hdeg hsum using hRows
  let tests (t : Offset s) (r : Pivot s t) := polynomialTest α side (Q t r)
  let e := rowIndex s
  refine ⟨fun k => d (e k).1 (e k).2, rowIndex_sum s d hsum,
    fun k => tests (e k).1 (e k).2, ?_, ?_⟩
  · intro k P hP
    exact polynomialTest_rect α side _ (hdeg _ _) hP
  · intro P hP hzero
    have ht (t : Offset s) (r : Pivot s t) : tests t r P = 0 := by
      let testAt (k : Σ t : Offset s, Pivot s t) := tests k.1 k.2 P
      have hk : testAt (e (e.symm ⟨t, r⟩)) = 0 := hzero (e.symm ⟨t, r⟩)
      rw [e.apply_symm_apply] at hk
      exact hk
    let z := residue side a b c
    have hslots := hLocal F s α z
      (fun t q => pascal_spans (SeedFrac F) (firstJet s t) (columnCount s.B s.J t.val q.val)
        (outputLength s t q)) P hP
      (fun t => polynomialTests_to_poleMatrix t α side a b c P (Q t) (L t) (hL t) (ht t))
    have hd := K1_14_1_7_2_2.proof F s (localSlots s α z P) hslots
    rw [← K1_14_1_7_2_1.proof F s α z P hP] at hd
    exact transfer_dvd H lift α z (s.B+s.J) P hH hz
      (linear_pole_dvd α z (s.B+s.J) P hd)
theorem local_tests : LocalTests :=
  local_of_children P1_7_1_1_1.proof P1_7_1_1_2.proof
end
end KoalaRectPole
end Merged_KoalaRectPoleLocal
section Merged_KoalaRectPole
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace KoalaRectPole
noncomputable section
open Polynomial
open K1_14 (L Shape)
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open P1 (K I)
open P1_7_1 (groupedPoleMoment poleRows)
open scoped BigOperators Polynomial
open K1_14_1_7 (poleTest_of_local)
def poleDebit (h : ℕ) (s : Shape) (U : Fin 2 → ℕ) : ℕ :=
  2*h * poleRows s * ((U 0 + 1) * (U 1 + 1)) +
    h * (U 0 + U 1 + 2) * groupedPoleMoment s.B s.J
private abbrev Slots (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :=
  ∀ z : Fin 2, Fin (U z + (if z = side then d else 0) + 1)
private def slotExponent {U : Fin 2 → ℕ} {d : ℕ} {side : Fin 2} (k : Slots U d side) : Exponent :=
  Finsupp.equivFunOnFinite.symm (fun z => (k z).val)
private theorem read_rect_window (F : Type) [Field F] (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :
    ∃ read : Seed F →ₗ[F] (Slots U d side → F),
      ∀ g, rectWindow U d side g → read g = 0 → g = 0 := by
  let read : Seed F →ₗ[F] (Slots U d side → F) :=
    LinearMap.pi fun k => MvPolynomial.lcoeff F (slotExponent k)
  refine ⟨read, ?_⟩
  intro g hg hzero
  apply MvPolynomial.ext
  intro e
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hn
  have he (z : Fin 2) : e z ≤ U z + if z = side then d else 0 :=
    (MvPolynomial.le_degreeOf_of_mem_support z (MvPolynomial.mem_support_iff.mpr hn)).trans (hg z)
  let k : Slots U d side := fun z => ⟨e z, Nat.lt_succ_of_le (he z)⟩
  have hz := congrFun hzero k
  change g.coeff (Finsupp.equivFunOnFinite.symm (fun z => e z)) = 0 at hz
  exact hn ((Finsupp.equivFunOnFinite.symm_apply_apply e) ▸ hz)
private theorem slots_card (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :
    Fintype.card (Slots U d side) =
      (U 0 + 1) * (U 1 + 1) + (U (otherBlock side) + 1) * d := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Fin.prod_univ_two]
  fin_cases side <;> simp [otherBlock] <;> ring
private abbrev ScalarRows {h : ℕ} (s : Shape) (U : Fin 2 → ℕ)
    (side : Fin (2*h) → Fin 2) (d : Fin (2*h) → Fin (poleRows s) → ℕ) :=
  Σ t : Fin (2*h), Σ r : Fin (poleRows s), Slots U (d t r) (side t)
private theorem scalar_rows_card_le {h : ℕ} {F : Type} [Field F] {H : (Polynomial F)}
    {lift : (Polynomial (SeedFrac F))} (G : SimplePoles h H lift) (hG : Balanced G) (s : Shape)
    (U : Fin 2 → ℕ) (d : Fin (2*h) → Fin (poleRows s) → ℕ)
    (hd : ∀ t, (∑ r, d t r) ≤ groupedPoleMoment s.B s.J) :
    Fintype.card (ScalarRows s U G.side d) ≤ poleDebit h s U := by
  classical
  simp only [ScalarRows, Fintype.card_sigma, slots_card]
  let base := (U 0 + 1) * (U 1 + 1)
  let moment := groupedPoleMoment s.B s.J
  calc
    (∑ t : Fin (2*h), ∑ r : Fin (poleRows s), (base + (U (otherBlock (G.side t)) + 1) * d t r)) ≤
        ∑ t : Fin (2*h), (poleRows s * base + (U (otherBlock (G.side t)) + 1) * moment) := by
      apply Finset.sum_le_sum
      intro t _
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd t)) _
    _ = poleDebit h s U := by
      obtain ⟨e, he⟩ := hG
      simp_rw [he]
      rw [e.sum_comp (fun p => poleRows s * base + (U (otherBlock p.1) + 1) * moment),
        Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [show otherBlock (0 : Fin 2) = 1 by decide,
        show otherBlock (1 : Fin 2) = 0 by decide]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change h * (poleRows s * base + (U 1 + 1) * moment) +
        h * (poleRows s * base + (U 0 + 1) * moment) = poleDebit h s U
      dsimp [base, moment, poleDebit]
      ring
private theorem simple_rank_le {F ι : Type} [Field F] [CharP F K1.p] [Fintype ι] {h : ℕ}
    {H : (Polynomial F)} {lift : (Polynomial (SeedFrac F))} (G : SimplePoles h H lift) (hG : Balanced G)
    (s : Shape) (hs : s.B < K1.p) (U : Fin 2 → ℕ) (P : ι → TrueSource F)
    (hP : ∀ k, Shaped s (P k)) (hrect : ∀ k, RectSupport U (P k))
    {n : ℕ} (M : Matrix (Fin n) ι F)
    (hM : ∀ v, M.mulVec v = 0 ↔ PoleTest s H lift (Fintype.linearCombination F P v)) :
    M.rank ≤ poleDebit h s U := by
  classical
  have ht (t : Fin (2*h)) := local_tests F s hs U H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
    (G.vanishes t) (G.simple t) (G.b_ne t) (G.centre t)
  choose d hd tests hwindow htest using ht
  have hread (t : Fin (2*h)) (r : Fin (poleRows s)) := read_rect_window F U (d t r) (G.side t)
  choose read hread using hread
  let f : (ι → F) →ₗ[F] (ScalarRows s U G.side d → F) :=
    LinearMap.pi fun r =>
      ((LinearMap.proj r.2.2).comp (read r.1 r.2.1)).comp
        ((tests r.1 r.2.1).comp (Fintype.linearCombination F P))
  have hker : LinearMap.ker f ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply (hM v).mpr
    apply poleTest_of_local s G
    intro t
    apply htest t _ (shaped_combination hP v)
    intro r
    apply hread t r _ (hwindow t r _ (rect_combination hrect v))
    funext k
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨t, r, k⟩
  have hn := Submodule.finrank_mono hker
  have hr : Module.finrank F (LinearMap.range f) ≤ poleDebit h s U := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [Module.finrank_pi]
    exact scalar_rows_card_le G hG s U d hd
  have hf := f.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega
theorem pole_bound {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (hs : s.B < K1.p) (W : ℕ)
    (U : Fin 2 → ℕ) (R : Submodule L Source) (hR : ∀ P ∈ R, RectSupport U P) :
    Module.finrank L (contacted h word s W ⊓ R : Submodule L Source) ≤ poleDebit h s U +
      Module.finrank L (complete Crt word s W ⊓ R : Submodule L Source) := by
  classical
  obtain ⟨E, hE⟩ := balanced_deformation hpos hchar D Crt
  let A : Submodule L Source := contacted h word s W ⊓ R
  let B : Submodule L Source := complete Crt word s W ⊓ R
  let _ : Module.Finite L (contacted h word s W) := contacted_finite h word s W
  let hA : A ≤ contacted h word s W := inf_le_left
  let _ : Module.Finite L A := Module.Finite.of_injective
    (Submodule.inclusion hA) (Submodule.inclusion_injective hA)
  let hBA : B ≤ A := inf_le_inf inf_le_left le_rfl
  let _ : Module.Finite L B := Module.Finite.of_injective
    (Submodule.inclusion hBA) (Submodule.inclusion_injective hBA)
  let d := Module.finrank L A
  let basis := Module.finBasis L A
  let P : Fin d → Source := fun k => basis k
  have hP (k : Fin d) : Shaped s (P k) := contacted_shaped (basis k).property.1
  have hrect (k : Fin d) : RectSupport U (P k) := hR _ (basis k).property.2
  obtain ⟨n, M, hspecial, hg⟩ := K1_14_1_7_4.proof E s (Fin d) P hP
  let embed := genericPoint.comp (Polynomial.C (R := L))
  let _ : CharP L K1.p := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  let _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (f := embed) (generic_injective.comp Polynomial.C_injective) K1.p
  have hgen := simple_rank_le E.genericPoles hE s hs U _
    (fun k => shaped_map embed (hP k)) (fun k => rect_map embed (hrect k)) _ hg
  have hrank := (specialization_rank_le M).trans hgen
  let f := (M.map specialPoint).mulVecLin
  have hf : ∀ v : Fin d → L,
      Fintype.linearCombination L P v = ((basis.equivFun.symm v : A) : Source) := by
    intro v
    rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
    symm
    simpa only [map_smul, Submodule.subtype_apply, P] using
      map_sum A.subtype (fun k => v k • basis k) Finset.univ
  have hk (v : LinearMap.ker f) :
      ((basis.equivFun.symm (v : Fin d → L) : A) : Source) ∈ B := by
    have hv := (hspecial v.val).mp (LinearMap.mem_ker.mp v.property)
    rw [hf] at hv
    exact ⟨⟨(basis.equivFun.symm v.val).property.1, hv⟩, (basis.equivFun.symm v.val).property.2⟩
  let g : LinearMap.ker f →ₗ[L] B :=
    LinearMap.codRestrict _ ((A.subtype.comp basis.equivFun.symm.toLinearMap).comp
      (LinearMap.ker f).subtype) hk
  have hginj : Function.Injective g := by
    intro v w hvw
    apply Subtype.ext
    apply basis.equivFun.symm.injective
    apply Subtype.ext
    exact congrArg (fun x : B => (x : Source)) hvw
  have hkd := LinearMap.finrank_le_finrank_of_injective hginj
  have hdf := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdf
  change Module.finrank L (LinearMap.range f) ≤ _ at hrank
  change d ≤ poleDebit h s U + Module.finrank L B
  omega
end
end KoalaRectPole
end Merged_KoalaRectPole
section Merged_KoalaRectPoleBridge
set_option autoImplicit false
namespace KoalaRect
open K1 (I)
open K1_14 (L Shape)
open K1_14_1 (CRTLift PoleData)
open P1_7_1 (groupedPoleMoment poleRows)
theorem rectPole_bound {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (hs : s.B < K1.p) (W : ℕ)
    (U : Fin 2 → ℕ) :
    Module.finrank L (rectContacted h word s W U) ≤
      2*h * poleRows s * area U + h * (U 0 + U 1 + 2) * groupedPoleMoment s.B s.J +
        Module.finrank L (rectComplete Crt word s W U) :=
  KoalaRectPole.pole_bound hpos hchar Crt word s hs W U (seedSupport U) (fun _ hp => hp)
end KoalaRect
end Merged_KoalaRectPoleBridge
section Merged_KoalaRectBridgeCore
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KoalaRect
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Equation Shape shapeSum seedHasse)
open K1_14_1
open K1_14_3 (Surface Parent ProjectedProduct OrderAt)
open P1_7_1 (poleRows nodeRows groupedPoleMoment)
open scoped BigOperators
theorem rectRankFloor {h : ℕ} (hpos : 0 < h) (hraw : h ≤ 131070) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ)
    (U : Fin 2 → ℕ) (hbox : U 0 + U 1 ≤ s.U) (hs : s.B < K1.p) (hw : rawWidthCond h s W)
    {nodes moment : ℕ} (hnodes : nodeRows s ≤ nodes) (hmoment : groupedPoleMoment s.B s.J ≤ moment) :
    area U * shapeSum s (fun q j => W+1+j-q*(131071-h)) ≤
      rectDebit h nodes moment U + ∑ t ∈ range (W+1), Module.finrank FX (rectEvaluated Crt word s t U) := by
  have hvol := rectAmbient_volume h s W U (hraw.trans (by decide)) hbox hw
  have hphys := rectPhysical_bound h word s W U
  have hpole := rectPole_bound hpos hchar Crt word s hs W U
  have hsum := rectTelescope hraw Crt word s W U
  have hm := Nat.mul_le_mul_left (h*(U 0+U 1+2)) hmoment
  have hn := Nat.mul_le_mul_left (area U) hnodes
  rw [show 2*h*poleRows s*area U = 2*h*area U*poleRows s by ring] at hpole
  unfold rectDebit
  omega
theorem rectDivides {h : ℕ} (hpos : 0 < h) {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (A : ℕ) (s : Shape) (U : Fin 2 → ℕ) (hsmall : s.m*A < K1.p)
    {qs : Finset Surface} (hgeo : ∀ q ∈ qs, Parent q)
    (hpass : ∀ q ∈ qs, ∀ P ∈ evaluated Crt word s (s.m*A-1), P ∈ q.asIdeal)
    {f : Equation} (hprod : ProjectedProduct qs f) {W : ℕ} (hW : W < s.m*A)
    {P : Jet} (hP : P ∈ rectEvaluated Crt word s W U) (hn : P ≠ 0) :
    f ^ (rectPower A h s W-P.natDegree) ∣ P.leadingCoeff := by
  have htri := rectEvaluated_le Crt word s W U hP
  apply hprod.divides_leading P _ hn
  intro q hq
  apply K1_14_3R_1.proof _ _ _ (hgeo q hq)
  · have hd := Nat.div_le_self (s.m*A-1-W) (2*h)
    unfold rectPower
    omega
  intro a c hac
  change a+c < 1+(s.m*A-1-W)/(2*h) at hac
  have hc := (Nat.le_div_iff_mul_le (by omega : 0 < 2*h)).mp
    (show a+c ≤ (s.m*A-1-W)/(2*h) by omega)
  rw [Nat.mul_comm (a+c), Nat.mul_add] at hc
  have hX : W+2*h*a+2*h*c ≤ s.m*A-1 := by omega
  have ha := P0_10_1.evaluated_shift Crt word htri 0 a
  have hb := P0_10_1.evaluated_shift Crt word ha 1 c
  exact hpass q hq _ (evaluated_mono Crt word rfl rfl rfl le_rfl hX hb)
theorem rectLoss {h : ℕ} (hpos : 0 < h) (hraw : h ≤ 131070) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (A : ℕ) (s : Shape)
    (U d : Fin 2 → ℕ) (hA : 0 < s.m*A) (hsmall : s.m*A < K1.p) (hbox : U 0 + U 1 ≤ s.U)
    (hs : s.B < K1.p) (hwidth : s.B*(131071-h) ≤ s.m*A)
    {nodes moment E : ℕ} (hnodes : nodeRows s ≤ nodes) (hmoment : groupedPoleMoment s.B s.J ≤ moment)
    (he : 0 < E) {qs : Finset Surface} (hgeo : ∀ q ∈ qs, Parent q)
    (hpass : ∀ q ∈ qs, ∀ P ∈ evaluated Crt word s (s.m*A-1), P ∈ q.asIdeal)
    {f : Equation} (hf : f ≠ 0) (hE : E ≤ f.natDegree) (hprod : ProjectedProduct qs f)
    (hslots : ∀ r, rectSlots U (axisDegree f) r ≤ rectSlots U d r) :
    rectGain A h s E U d ≤ rectDebit h nodes moment U := by
  let top := s.m*A
  have htop : top-1+1 = top := by dsimp [top]; omega
  have hrawWidth : rawWidthCond h s (top-1) := by
    intro q hq j _
    rw [htop]
    exact (Nat.mul_le_mul_right _ hq).trans (hwidth.trans (by omega : top ≤ top+j))
  have hfloor := rectRankFloor hpos hraw hchar Crt word s (top-1) U hbox hs hrawWidth hnodes hmoment
  rw [htop] at hfloor
  have hcap (W : ℕ) (hW : W ∈ range top) :
      Module.finrank FX (rectEvaluated Crt word s W U) ≤ rectCapacity A h s E U d W := by
    apply rectCutoff_finrank_le _ _ _ _ _ _ _ _ hf hE (by omega) he
    · intro P hP j i hn
      exact evaluated_shape Crt word (rectEvaluated_le Crt word s W U hP) j i hn
    · intro P hP
      exact rectEvaluated_axis Crt word hP
    · intro P hP hn
      exact P0_10_1.leading_bound hpos hraw Crt word s W P (rectEvaluated_le Crt word s W U hP) hn
    · intro P hP hn
      exact rectDivides hpos Crt word A s U hsmall hgeo hpass hprod (mem_range.mp hW) hP hn
    · exact hslots
  have hsum := sum_le_sum (s := range top) hcap
  have htotal := rectCapacity_total A h s E U d (by omega) (by omega)
  change (∑ W ∈ range top, rectCapacity A h s E U d W) + rectGain A h s E U d =
    area U * shapeSum s (fun q j => top+j-q*(131071-h)) at htotal
  omega
end
end KoalaRect
end Merged_KoalaRectBridgeCore
section Merged_R6960HelperPrefix
noncomputable section
set_option maxHeartbeats 1500000
namespace Lower6960.HelperPrefix
open Polynomial Finset
open K1_14 (Jet Shape Banks FX Seeds Equation)
open K1_14_2 (toJet Ambient)
open K1_14_2_2 (Active dual orderOn mass sectionDegree)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (Surface Parent ProjectedProduct)
open scoped Classical
open P1_7_4_2 (sections)
theorem product_power {R G H : Jet} {k : ℕ} (cop : IsRelPrime G H)
    (left : G^k∣R) (right : H^k∣R) : (G*H)^k∣R := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
  rw [mul_pow]
  exact (cop.pow_left.pow_right).mul_dvd left right
theorem proper_power_mass (G Q : Jet) (s t : Shape) (S : Finset (Ideal Ambient))
    (k : ℕ) (pos : 0<k) (index : Fin 4) (ng : G≠0) (nq : Q≠0)
    (cop : IsRelPrime (toJet G) (toJet Q))
    (js : s.J≤s.B) (jt : t.J≤t.B)
    (capsG : K1_14_2_2.RowCaps (G^k) s) (capsQ : K1_14_2_2.RowCaps Q t)
    (on : ∀ I∈S, Active I ∧ dual I ∧ toJet G∈I ∧ orderOn I Q k) :
    (k*k)*mass S index≤pairCap s t index := by
  let : UniqueFactorizationMonoid Ambient := MvPolynomial.uniqueFactorizationMonoid (Fin 4)
  have hcop : IsRelPrime (toJet (G^k)) (toJet Q) := by rw [map_pow]; exact cop.pow_left
  apply sections (G^k) Q s t S index (k*k) (pow_ne_zero k ng) nq hcop js jt capsG capsQ (Nat.mul_pos pos pos)
  intro I hI
  obtain ⟨act,hd,hg,hq⟩ := on I hI
  have ho : orderOn I (G^k) k := by
    let _ := act.prime
    refine ⟨1,Ideal.one_notMem I,?_⟩
    rw [one_mul,map_pow]
    exact Ideal.mem_sup_left (Ideal.pow_mem_pow hg k)
  have len:=K1_14_2_2_4_4.proof (G^k) Q I act k pos ho hq
  rw [ite_eq_left hd,pow_two] at len
  exact ⟨act,fun _=>len⟩
open K1_14_2_2_3
open K1_14_2_2_3 (shiftedWord specialize_shiftedWord)
theorem dual_order_of_tests {I : Ideal Ambient} (act : Active I) (dualI : dual I)
    (R : Jet) (r : ℕ) (small : r<K1.p)
    (tests : ∀ t : List (Fin 2), t.length≤r → toJet (shiftedWord R t)∈I) :
    orderOn I R (r+1) := by
  let a := algebraMap K1_14.Seeds K1_14_2.SeedField
  have hc : fibreContact (I.map (specializeJets a)) (specializeJets a (toJet R)) r := by
    intro t ht
    rw [←specialize_shiftedWord]
    exact Ideal.mem_map_of_mem _ (tests _ ht)
  rw [←mapGenericJets_eq] at hc
  exact clear_dual dualI (K1_14_2_2_3_1.proof I act.prime act.jet_finite dualI act.jet_lt _ r small hc)
theorem not_two_common (s : Shape) (h N : ℕ) (hh : 0<h)
    (rows : ℕ→Submodule FX Jet) (G H P : Jet) (g : Irreducible G) (h' : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0<G.natDegree) (hs : 0<H.natDegree)
    (gu : K1_14_2.UsesSeed G) (hu : K1_14_2.UsesSeed H)
    (np : P≠0) (inside : P∈rows (N-1)) (small : s.U<K1.p)
    (pc : ∀ j i,((P.coeff j).coeff i).totalDegree≤s.U)
    (caps : ∀ W<N, ∀ R∈rows W,K1_14_3.RowCaps R s)
    (lead : ∀ W<N, ∀ R∈rows W,R≠0 →
      (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree)
    (shift : ∀ W<N,∀ R∈rows W,∀ i a,W+2*h*a≤N-1 → K1_14.seedHasse i a R∈rows (N-1))
    (supply : (∑ W∈range N, Lower6960.PowerLayers.layerCost s h N W 2 0 1) <
      ∑ W∈range N,Module.finrank FX (rows W))
    (allG : ∀ Q∈rows (N-1),G∣Q) (allH : ∀ Q∈rows (N-1),H∣Q) : False := by
  let F:=G*H
  have fn : F≠0 := mul_ne_zero g.ne_zero h'.ne_zero
  have ds : 2≤F.natDegree := by dsimp only [F];rw [natDegree_mul g.ne_zero h'.ne_zero];omega
  have du : 1≤K1_14_2_2_2_1.seedDegree F := by
    obtain ⟨j,i,pos⟩:=gu
    have ge := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    dsimp only [F]
    rw [K1_14_2_2_2_1.seedDegree_mul g.ne_zero h'.ne_zero]
    omega
  have dg : F.natDegree+0≤K1_14_2_2_2_1.jetDegree F := by
    have co : (F.coeff F.natDegree).coeff F.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr fn)
    have := (K1_14_2_2_2_1.jetDegree_le F _).1 le_rfl _ _ co
    omega
  apply Lower6960.PowerLayers.no_common_power s h N 2 0 1 rows F fn ds du dg caps lead supply
  intro W hw R hr
  apply product_power cop
  · exact Lower6960.PowerLayers.forced_power hh hw g gs gu np (allG P inside) small pc
      (fun i a ha=>allG _ (shift W hw R hr i a ha))
  · exact Lower6960.PowerLayers.forced_power hh hw h' hs hu np (allH P inside) small pc
      (fun i a ha=>allH _ (shift W hw R hr i a ha))
open K1_14_3R (fixed_of_no_seed)
theorem one_helper {ι : Type*} [Fintype ι] (P : ι→Jet) (ks : ι→ℕ)
    (V : Submodule FX Jet) (nonempty : ∃ H∈V,H≠0)
    (proper : ∀ i,P i≠0)
    (avoid : ∀ i G,Irreducible G → G∣P i → 0<G.natDegree → K1_14_2.UsesSeed G →
      ∃ H∈V, ¬ G∣H) :
    ∃ H∈V,H≠0 ∧ ∀ i,K1_14_3.NoMovingCommon (P i) (H^(ks i)) := by
  classical
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
  have prod : (∏ i,P i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>proper i)
  obtain ⟨H,inside,nh,all⟩:=K1_14_2_1.exists_layered (∏ i,P i) prod V nonempty (by
    intro G irr divides degree seeded
    obtain ⟨i,_,di⟩:=irr.prime.exists_mem_finset_dvd divides
    exact avoid i G irr di degree seeded)
  refine ⟨H,inside,nh,?_⟩
  intro i G irr left right degree
  apply fixed_of_no_seed
  intro seeded
  exact all G irr (left.trans (Finset.dvd_prod_of_mem P (Finset.mem_univ i))) degree seeded
    (irr.prime.dvd_of_dvd_pow right)
open P0_10R_1 (section_bound component_height)
open P1_7_4_1 (irreducible_cut)
def timesShape (k : ℕ) (s : Shape) : Shape := ⟨k*s.m,k*s.B,k*s.J,k*s.U⟩
theorem scaled_pair (k : ℕ) (s t : Shape) (i : Fin 4) :
    pairCap (timesShape k s) t i=k*pairCap s t i := by
  fin_cases i <;> simp [timesShape,pairCap,Nat.mul_sub,Nat.mul_add,
    Nat.mul_left_comm,Nat.mul_comm]
theorem exceptional_history (G Q : Jet) (s t : Shape) (S : Finset (Ideal Ambient))
    (k : ℕ) (hk : 0<k) (i : Fin 4) (ng : G≠0) (nq : Q≠0)
    (cop : IsRelPrime (toJet G) (toJet Q))
    (hs : s.J≤s.B) (ht : t.J≤t.B)
    (hc : K1_14_2_2.RowCaps (G^k) (timesShape k s)) (hq : K1_14_2_2.RowCaps Q t)
    (on : ∀ I∈S,Active I ∧ dual I ∧ toJet G∈I ∧ orderOn I Q k) :
    k*mass S i≤pairCap s t i := by
  have bound:=proper_power_mass G Q (timesShape k s) t S k hk i ng nq cop
    (Nat.mul_le_mul_left _ hs) ht hc hq on
  rw [scaled_pair,Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound hk
end Lower6960.HelperPrefix
end
end Merged_R6960HelperPrefix
end

section
section Merged_R6966ProofPadeFiltered
namespace Research6966.PadeFiltered
open Polynomial Finset Module
open K1_14 (Jet Shape Seeds FX L)
open K1_14_3 (SeedField SeedClosure fibreRow Parent Surface)
open K1_14_1 (PoleData CRTLift jetConstant)
open K1_14_1_4 (specialized rawPosition doubleMap substitute)
open PadeRank (positions)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
def physicalWindow (B J step W:ℕ) : Finset (ℕ×ℕ) :=
  (positions (B+1) (J+1)).filter (fun t=>step*t.2+(step-1)*t.1≤W)
end
end Research6966.PadeFiltered
end Merged_R6966ProofPadeFiltered
end
end

-- Source module LegacyPart216
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace MiscMom
open P1_7_1_3
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
def mn (x y : ℕ) : ℕ := cond (Nat.ble x y) x y
def mx (x y : ℕ) : ℕ := cond (Nat.ble x y) y x
theorem mn_eq (x y : ℕ) : mn x y = min x y := by
  unfold mn
  by_cases h : x ≤ y
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble x y = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, Nat.min_def, h]
theorem mx_eq (x y : ℕ) : mx x y = max x y := by
  unfold mx
  by_cases h : x ≤ y
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble x y = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, Nat.max_def, h]
theorem cond_ble {α : Type} (a b : ℕ) (x y : α) : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble a b = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, h]
theorem cond_blt {α : Type} (a b : ℕ) (x y : α) : cond (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · simp [Nat.blt_eq.mpr h, h]
  · have : Nat.blt a b = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h
    simp [this, h]
def psF (n a b : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 6 n) a) b) (Nat.mul (Nat.mul (Nat.mul 3 (Nat.add a b)) n) (Nat.sub n 1)))
    (Nat.mul (Nat.mul n (Nat.sub n 1)) (Nat.add (Nat.mul 2 (Nat.sub n 1)) 1))
theorem psF_eq (n a b : ℕ) : psF n a b = productSum6 n a b := by
  unfold psF productSum6; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
def rcF (N a : ℕ) : ℕ := Nat.mul (Nat.mul 3 (Nat.sub N a)) (Nat.add (Nat.sub N a) 1)
theorem rcF_eq (N a : ℕ) : rcF N a = rampCount6 N a := by
  unfold rcF rampCount6; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
def rwF (N a : ℕ) : ℕ := psF (Nat.sub N a) a 1
theorem rwF_eq (N a : ℕ) : rwF N a = rampWeight6 N a := by
  unfold rwF rampWeight6; simp only [psF_eq, Nat.sub_eq]
def reF (N k a : ℕ) : ℕ := psF (Nat.sub N (mx (Nat.add k 1) a)) (Nat.sub (mx (Nat.add k 1) a) k)
  (Nat.sub (Nat.add (mx (Nat.add k 1) a) 1) a)
theorem reF_eq (N k a : ℕ) : reF N k a = rampExcess6 N k a := by
  unfold reF rampExcess6; simp only [psF_eq, Nat.sub_eq, Nat.add_eq, mx_eq]
def lowF (J t : ℕ) : ℕ := Nat.sub J t
def highF (B J t : ℕ) : ℕ := mn J (Nat.sub (Nat.sub (Nat.add B (Nat.mul 2 J)) 1) t)
def edgeF (B J t : ℕ) : ℕ := Nat.sub (Nat.add B (Nat.mul 2 J)) t
def widthF (B J t : ℕ) : ℕ := Nat.sub (Nat.add (highF B J t) 1) (lowF J t)
def peakF (B J t : ℕ) : ℕ :=
  mn (widthF B J t) (Nat.div (Nat.add (Nat.sub (edgeF B J t) (lowF J t)) 1) 2)
theorem lowF_eq (J t : ℕ) : lowF J t = low J t := rfl
theorem highF_eq (B J t : ℕ) : highF B J t = high B J t := by
  unfold highF high; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, mn_eq]
theorem edgeF_eq (B J t : ℕ) : edgeF B J t = edge B J t := by
  unfold edgeF edge; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
theorem widthF_eq (B J t : ℕ) : widthF B J t = width B J t := by
  unfold widthF width; simp only [Nat.add_eq, Nat.sub_eq, highF_eq, lowF_eq]
theorem peakF_eq (B J t : ℕ) : peakF B J t = peak B J t := by
  unfold peakF peak; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq, mn_eq, widthF_eq, edgeF_eq, lowF_eq]
def pvF (B J t : ℕ) (stat : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (stat (lowF J t)) (stat (Nat.add (edgeF B J t) 1)))
    (Nat.add (stat (Nat.add (lowF J t) (peakF B J t))) (stat (Nat.sub (Nat.add (edgeF B J t) 1) (peakF B J t))))
theorem pvF_eq (B J t : ℕ) (stat : ℕ → ℕ) : pvF B J t stat = pivotVolume6 B J t stat := by
  unfold pvF pivotVolume6; simp only [Nat.add_eq, Nat.sub_eq, lowF_eq, edgeF_eq, peakF_eq]
def cvF (B J t : ℕ) (stat : ℕ → ℕ) : ℕ :=
  Nat.sub (stat (lowF J t)) (stat (Nat.add (lowF J t) (widthF B J t)))
theorem cvF_eq (B J t : ℕ) (stat : ℕ → ℕ) : cvF B J t stat = columnVolume6 B J t stat := by
  unfold cvF columnVolume6; simp only [Nat.add_eq, Nat.sub_eq, lowF_eq, widthF_eq]
def tcF (omitted : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun lo _ => lo)
    (fun _ ih lo hi =>
      cond (Nat.blt (Nat.add lo 1) hi)
        (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
          (ih (Nat.div (Nat.add lo hi) 2) hi) (ih lo (Nat.div (Nat.add lo hi) 2)))
        lo) fuel
theorem tcF_succ (omitted n lo hi : ℕ) : tcF omitted (n+1) lo hi =
    cond (Nat.blt (Nat.add lo 1) hi)
      (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
        (tcF omitted n (Nat.div (Nat.add lo hi) 2) hi) (tcF omitted n lo (Nat.div (Nat.add lo hi) 2)))
      lo := rfl
theorem tcF_eq (omitted fuel lo hi : ℕ) : tcF omitted fuel lo hi = triangularCut omitted fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ n ih =>
    rw [tcF_succ]
    simp only [triangularCut, cond_ble, cond_blt, Nat.add_eq, Nat.mul_eq, nat_div_eq]
    by_cases h : lo + 1 < hi
    · simp only [h, ite_true]
      by_cases h2 : (lo+hi)/2 * ((lo+hi)/2+1) ≤ 2*omitted
      · simp only [h2, ite_true]; exact ih _ _
      · simp only [h2, ite_false]; exact ih _ _
    · simp [h]
def thrF (B J t : ℕ) : ℕ :=
  cond (Nat.ble (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) (Nat.mul (widthF B J t) (Nat.sub (Nat.add B 1) (highF B J t))))
    (Nat.sub B (Nat.div (Nat.sub (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) 1) (widthF B J t)))
    (mn B (Nat.add (lowF J t)
      (tcF (Nat.sub (Nat.div (cvF B J t (rcF (Nat.add B 1))) 6) (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6)) 16 0
        (Nat.add (widthF B J t) 1))))
theorem rcF_fun : rcF = rampCount6 := funext fun N => funext fun a => rcF_eq N a
theorem rwF_fun : rwF = rampWeight6 := funext fun N => funext fun a => rwF_eq N a
theorem reF_fun (N k : ℕ) : reF N k = rampExcess6 N k := funext fun a => reF_eq N k a
theorem thrF_eq (B J t : ℕ) : thrF B J t = threshold B J t := by
  unfold thrF threshold
  simp only [cond_ble, Nat.add_eq, Nat.sub_eq, nat_div_eq, mn_eq, pvF_eq, cvF_eq, rcF_fun, widthF_eq, highF_eq,
    lowF_eq, tcF_eq, pivotRank6, columnVolume6, Nat.mul_eq]
  rfl
def offF (B J t : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add (Nat.mul (pvF B J t (rcF (Nat.add B 1))) (thrF B J t))
      (cvF B J t (reF (Nat.add B 1) (thrF B J t))))
    (pvF B J t (rwF (Nat.add B 1)))) 6
theorem offF_eq (B J t : ℕ) : offF B J t = offsetEstimate B J t := by
  unfold offF offsetEstimate
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, thrF_eq, pvF_eq, cvF_eq, rcF_fun, rwF_fun, reF_fun,
    pivotRank6, pivotWeight6, excess6]
def lp (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) n
theorem lp_eq (g : ℕ → ℕ) (f : ℕ → ℕ) (h : ∀ k, g k = f k) (n : ℕ) : lp g n = evaluate f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add _ _ = evaluate f n + f n
    rw [← h n]; exact congrArg (· + g n) ih
def momF (B J : ℕ) : ℕ := lp (fun i => offF B J (Nat.add J i)) (Nat.add B J)
theorem momF_eq (B J : ℕ) : momF B J = momentEstimate B J := by
  unfold momF momentEstimate blockEstimate
  exact lp_eq _ _ (fun i => offF_eq B J (J + i)) _
theorem moment_of_fast (B J total : ℕ) (h : Nat.beq (momF B J) total = true) : momentEstimate B J = total := by
  rw [← momF_eq]; exact Nat.eq_of_beq_eq_true h
end MiscMom
end
end
end PackLegacyPart216

section PackLegacyPart219
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
-- Source module LegacyPart217
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6966ProofHelperWindowPrefix
section Merged_R6966ProofHelperWindowPrefix
namespace Research6966.HelperWindowPrefix
open Finset
open K1_14 (Shape shapeSum)
open PadeFiltered (physicalWindow)
set_option maxHeartbeats 1100000
private theorem grade_sum (stop B J w : ℕ) (hw : 0 < w) :
    (∑ W ∈ range stop, (physicalWindow B J w W).card) =
      ∑ q ∈ range (B+1), ∑ j ∈ range (min q J+1), (stop+j-w*q) := by
  let s : Shape := ⟨0,B,J,0⟩
  have point (t : ℕ × ℕ) :
      (∑ W ∈ range stop, if w*t.2+(w-1)*t.1 ≤ W then 1 else 0) =
        stop+t.1-w*(t.1+t.2) := by
    have hj : t.1 ≤ w*(t.1+t.2) := by
      have h := Nat.mul_le_mul_right (t.1+t.2) (show 1 ≤ w from hw)
      omega
    have eq := K1_14_4.sum_interval stop t.1 (w*(t.1+t.2)) 0 1 hj
    rw [Nat.sub_zero, Nat.one_mul] at eq
    rw [← eq]
    apply sum_congr rfl
    intro W hW
    simp only [Nat.add_zero, mem_range.mp hW, and_true]
    have rel : w*(t.1+t.2) = w*t.2+(w-1)*t.1+t.1 := by
      rw [Nat.mul_add]
      have exp := congrArg (fun v => v*t.1) (Nat.sub_add_cancel hw : w-1+1=w)
      rw [Nat.add_mul, Nat.one_mul] at exp
      omega
    simp only [rel, Nat.add_le_add_iff_right]
  calc
    _ = ∑ W ∈ range stop, ∑ t ∈ PadeRank.positions (B+1) (J+1),
          if w*t.2+(w-1)*t.1 ≤ W then 1 else 0 := by
      apply sum_congr rfl
      intro W _
      rw [physicalWindow, card_filter]
    _ = ∑ t ∈ PadeRank.positions (B+1) (J+1), (stop+t.1-w*(t.1+t.2)) := by
      rw [sum_comm]; exact sum_congr rfl (fun t _ => point t)
    _ = ∑ j ∈ range (J+1), ∑ q ∈ Ico j (B+1), (stop+j-w*q) := by
      rw [PadeRank.positions, sum_filter, sum_product]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      have range_eq : (range (B+1)).filter (fun i => j+i < B+1) = range (B+1-j) := by
        ext i; simp only [mem_filter, mem_range]; omega
      rw [range_eq, sum_Ico_eq_sum_range]
    _ = _ := K1_14_4.shapeSum_swap s (fun q j => stop+j-w*q)
private def trianglePart (stop n w : ℕ) : ℕ :=
  let moment := n*(n+1)*(n+2)
  (3*stop*(n+1)*(n+2)+moment-2*w*moment)/6
private def tailPart (stop n r J w : ℕ) : ℕ :=
  let length := r-n
  (length*(2*stop*(J+1)+J*(J+1))-w*(J+1)*(r+n+1)*length)/2
def volume (stop B J w : ℕ) : ℕ :=
  if stop = 0 then 0 else
    let last := min B ((stop-1)/w)
    let n := min last J
    let length := min (last+1) J - (w*(last+1)-stop)
    trianglePart stop n w + tailPart stop n last J w +
      if last < B then length*(length+1)/2 else 0
private theorem row_scaled (stop q J w : ℕ) (live : w*q ≤ stop) :
    2*(∑ j ∈ range (J+1), (stop+j-w*q))+2*w*q*(J+1) =
      2*stop*(J+1)+J*(J+1) := by
  have move (j : ℕ) : stop+j-w*q = (stop-w*q)+j := by omega
  simp_rw [move]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hs := sum_range_id_mul_two (J+1)
  rw [Nat.add_sub_cancel] at hs
  have ht := Nat.sub_add_cancel live
  nlinarith only [hs, congrArg (fun x => 2*(J+1)*x) ht]
private theorem triangle_scaled (stop n w : ℕ) (live : w*n ≤ stop) :
    6*(∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (stop+j-w*q))+2*w*n*(n+1)*(n+2) =
      3*stop*(n+1)*(n+2)+n*(n+1)*(n+2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ]
    have prev := ih ((Nat.mul_le_mul_left w (Nat.le_succ n)).trans live)
    have row := row_scaled stop (n+1) (n+1) w live
    nlinarith only [prev, congrArg (3*·) row]
private theorem triangle_eq (stop n w : ℕ) (live : w*n ≤ stop) :
    (∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (stop+j-w*q)) = trianglePart stop n w := by
  have eq := triangle_scaled stop n w live
  unfold trianglePart
  dsimp only
  rw [show 2*w*(n*(n+1)*(n+2)) = 2*w*n*(n+1)*(n+2) by ring, ← eq,
    Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
private theorem tail_scaled (stop n count J w : ℕ) (live : w*(n+count) ≤ stop) :
    2*(∑ i ∈ range count, ∑ j ∈ range (J+1), (stop+j-w*(n+1+i)))+
      w*(J+1)*(2*n+count+1)*count = count*(2*stop*(J+1)+J*(J+1)) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ]
    have prev := ih ((Nat.mul_le_mul_left w (Nat.add_le_add_left (Nat.le_succ count) n)).trans live)
    have flip : n+(count+1)=n+1+count := by omega
    have row := row_scaled stop (n+1+count) J w (flip ▸ live)
    nlinarith only [prev,row]
private theorem tail_eq (stop n r J w : ℕ) (nr : n ≤ r) (live : w*r ≤ stop) :
    (∑ q ∈ Ico (n+1) (r+1), ∑ j ∈ range (J+1), (stop+j-w*q)) =
      tailPart stop n r J w := by
  rw [sum_Ico_eq_sum_range, show r+1-(n+1)=r-n by omega]
  have live' : w*(n+(r-n)) ≤ stop := by rwa [Nat.add_sub_of_le nr]
  have eq := tail_scaled stop n (r-n) J w live'
  have h := (show 2*n+(r-n)+1=r+n+1 by omega)
  rw [h] at eq
  unfold tailPart
  dsimp only
  rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
private theorem partial_scaled (J gap : ℕ) :
    2*(∑ j ∈ range (J+1), (j-gap)) = (J-gap)*(J-gap+1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    by_cases h : gap ≤ J
    · rw [show J+1-gap = J-gap+1 by omega]
      ring
    · rw [show J-gap=0 by omega, show J+1-gap=0 by omega]
private theorem partial_eq (stop q J w : ℕ) (dead : stop ≤ w*q) :
    (∑ j ∈ range (J+1), (stop+j-w*q)) =
      (J-(w*q-stop))*(J-(w*q-stop)+1)/2 := by
  have move (j : ℕ) : stop+j-w*q = j-(w*q-stop) := by omega
  simp_rw [move]
  rw [← partial_scaled, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
theorem volume_eq_sum (stop B J w : ℕ) (narrow : J < w) :
    volume stop B J w = ∑ W ∈ range stop, (physicalWindow B J w W).card := by
  classical
  have hw : 0 < w := by omega
  rw [grade_sum stop B J w hw]
  by_cases z : stop = 0
  · subst stop
    rw [volume, ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro q _
    apply sum_eq_zero
    intro j hj
    have jle : j ≤ q := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left _ _)
    have qle := Nat.mul_le_mul_right q (show 1 ≤ w from hw)
    omega
  rw [volume, ite_eq_right z]
  dsimp only
  let last := min B ((stop-1)/w)
  let n := min last J
  let grade (q : ℕ) := ∑ j ∈ range (min q J+1), (stop+j-w*q)
  have lB : last ≤ B := min_le_left _ _
  have nl : n ≤ last := min_le_left _ _
  have nJ : n ≤ J := min_le_right _ _
  have live : w*last ≤ stop := by
    have h := (Nat.le_div_iff_mul_le hw).mp (show last ≤ (stop-1)/w from min_le_right _ _)
    rw [Nat.mul_comm last w] at h
    omega
  have complete : (∑ q ∈ range (last+1), grade q) =
      trianglePart stop n w+tailPart stop n last J w := by
    rw [← sum_range_add_sum_Ico grade (Nat.succ_le_succ nl)]
    congr 1
    · rw [← triangle_eq stop n w ((Nat.mul_le_mul_left w nl).trans live)]
      apply sum_congr rfl
      intro q hq
      unfold grade
      rw [min_eq_left ((Nat.lt_succ_iff.mp (mem_range.mp hq)).trans nJ)]
    · rw [← tail_eq stop n last J w nl live]
      apply sum_congr rfl
      intro q hq
      have jle : J ≤ q := by
        have lo := (mem_Ico.mp hq).1
        have hi := (mem_Ico.mp hq).2
        dsimp only [n] at lo
        omega
      unfold grade
      rw [min_eq_right jle]
  change trianglePart stop n w+tailPart stop n last J w+
    (if last < B then
      (min (last+1) J-(w*(last+1)-stop))*(min (last+1) J-(w*(last+1)-stop)+1)/2
    else 0) = ∑ q ∈ range (B+1), grade q
  rw [← sum_range_add_sum_Ico grade (Nat.succ_le_succ lB), complete]
  congr 1
  by_cases more : last < B
  · rw [ite_eq_left more]
    have exactLast : last = (stop-1)/w := by
      dsimp only [last] at more ⊢
      omega
    have dead : stop ≤ w*(last+1) := by
      have h := (Nat.div_lt_iff_lt_mul hw).mp (show (stop-1)/w < last+1 by omega)
      rw [Nat.mul_comm (last+1) w] at h
      omega
    rw [sum_eq_single (last+1)]
    · exact (partial_eq _ _ _ _ dead).symm
    · intro q hq ne
      have lo := (mem_Ico.mp hq).1
      have paid := Nat.mul_le_mul_left w (show last+2 ≤ q by omega)
      rw [show last+2=(last+1)+1 by omega, Nat.mul_add, Nat.mul_one] at paid
      apply sum_eq_zero
      intro j hj
      have jle := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_right q J)
      omega
    · intro notMem
      exact (notMem (mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ more⟩)).elim
  · rw [ite_eq_right more, show last=B by omega, Ico_self, sum_empty]
theorem volume_eq_shapeSum (s : Shape) (stop w : ℕ) (narrow : s.J < w) :
    volume stop s.B s.J w = shapeSum s (fun q j => stop+j-w*q) := by
  exact (volume_eq_sum stop s.B s.J w narrow).trans (grade_sum stop s.B s.J w (by omega))
end Research6966.HelperWindowPrefix
end Merged_R6966ProofHelperWindowPrefix
end Merged_R6966ProofHelperWindowPrefix
section Merged_R6966ProofHelperWindowCertificate
section Merged_R6966ProofHelperWindowGrouping
namespace Research6966.HelperWindowGrouping
open Finset
open K1_14 (Shape)
open HelperWindowPrefix (volume)
open PadeFiltered (physicalWindow)
set_option maxHeartbeats 850000
def sumCount (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumCount f n + f n
theorem sumCount_eq (f : ℕ → ℕ) (n : ℕ) :
    sumCount f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [sumCount]
  | succ n ih => rw [sumCount, ih, sum_range_succ]
end Research6966.HelperWindowGrouping
end Merged_R6966ProofHelperWindowGrouping
end Merged_R6966ProofHelperWindowCertificate
section Merged_R6960FreeSource6960
section Merged_R6960FreeSource
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.FreeSource
open Finset
open K1_14 (Shape FX L shapeSum triangle slots)
open K1_14_1 (PoleData CRTLift evaluated)
open P1_7 (Bank debit)
open P1_7_5 (kept)
open HelperSource (cutoffCount WidthGuard)
def rawGain (s : Shape) (A h r : ℕ) : ℕ :=
  triangle s.U * shapeSum s (fun q j => cutoffCount s A h r+j-q*(131071-h))
theorem gain_eq_raw (s : Shape) (A h r : ℕ) (hk : 1≤131071-h) :
    HelperSource.gain s A h r (s.J+1) 0 0 = rawGain s A h r := by
  unfold HelperSource.gain rawGain shapeSum
  simp only [mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hjs : j<s.J+1 := Nat.lt_succ_of_le (hj'.trans (min_le_right _ _))
  have hjq : j≤q := hj'.trans (min_le_left _ _)
  have hweight : j≤q*(131071-h) := hjq.trans (by
    simpa using Nat.mul_le_mul_left q hk)
  have hwidth : s.m*A+j-q*(131071-h)-2*h*r = cutoffCount s A h r+j-q*(131071-h) := by
    unfold cutoffCount
    omega
  simp [HelperSource.coordinateGain, HelperSource.orderCap, Nat.div_eq_of_lt hjs,
    kept, slots, hwidth]
theorem buffered_fit (t : Bank) (A h r : ℕ) (width : WidthGuard t A h r) :
    (cutoffCount t.shape A h r-1)+2*h*r < t.shape.m*A := by
  change t.shape.B * (131071-h) < t.shape.m*A-2*h*r at width
  unfold cutoffCount
  omega
theorem nonzero_row {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (t : Bank) (A r : ℕ) (hh : 0<h) (hk : h≤131070) (checked : P3_7_1.BankOK t)
    (width : WidthGuard t A h r) (positive : debit h t < rawGain t.shape A h r) :
    ∃ P ∈ evaluated Crt word t.shape (cutoffCount t.shape A h r-1), P≠0 := by
  let N := cutoffCount t.shape A h r
  have hw : t.shape.B*(131071-h)<N := width
  have hs : N-1+1=N := by omega
  have floor := HelperSource.crt_rank_floor Crt word t hh hk checked.nodes checked.moment.1
    checked.moment.2 (N-1) (by
      intro q hq j _
      rw [hs]
      exact (Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right N j)))
  unfold K1_14_1.rawVolumeAt at floor
  rw [hs] at floor
  have hf : rawGain t.shape A h r ≤ debit h t +
      ∑ W ∈ range N, Module.finrank FX (evaluated Crt word t.shape W) := floor
  exact HelperSource.nonzero_of_supply Crt word t.shape N (by omega)
end Lower6960.FreeSource
end Merged_R6960FreeSource
end Merged_R6960FreeSource6960
section Merged_R6966ProofFarSourceArithmetic
namespace Research6966.FarSourceArithmetic
open Finset
open K1_14 (Shape slots)
open K1_14_4 (shapeSum_swap)
open Lower6960.HelperSource (phaseLayer compressedPhase column_eq gain_eq_compressed surplus WidthGuard)
open HelperWindowPrefix (volume volume_eq_shapeSum)
open HelperWindowGrouping (sumCount sumCount_eq)
set_option maxHeartbeats 1000000
def fastLayer (s : Shape) (A h r d c v δ i : ℕ) : ℕ :=
  let j := (i+δ)*d
  let used := (i+δ)*c
  let step := 131071-h
  if j≤s.J ∧ used+j≤s.B then
    slots s.U ((i+δ)*v)*
      volume (s.m*A-2*h*(r+i)-(step-1)*j) (s.B-used-j) (s.J-j) step
  else 0
theorem fastLayer_eq (s : Shape) (A h r d c v δ i : ℕ) (narrow : s.J<131071-h) :
    fastLayer s A h r d c v δ i = phaseLayer s A h r d c v δ i := by
  unfold fastLayer phaseLayer
  dsimp only
  rw [P1_7_1_3.evaluate_eq]
  simp_rw [column_eq]
  let j := (i+δ)*d
  let used := (i+δ)*c
  let step := 131071-h
  let stop := s.m*A-2*h*(r+i)-(step-1)*j
  let B := s.B-used-j
  let J := s.J-j
  let box : Shape := ⟨s.m,B,J,s.U⟩
  change (if j≤s.J ∧ used+j≤s.B then slots s.U ((i+δ)*v)*volume stop B J step else 0) =
    slots s.U ((i+δ)*v)*
      ∑ a ∈ range (s.J+1-j), ∑ q ∈ Ico (j+a) (s.B+1-used),
        (s.m*A+(j+a)-q*step-2*h*(r+i))
  by_cases room : j≤s.J ∧ used+j≤s.B
  · rw [ite_eq_left room]
    have nw : box.J<step := (Nat.sub_le _ _).trans_lt narrow
    rw [show volume stop B J step = _ from volume_eq_shapeSum box stop step nw,
      ← shapeSum_swap box, show s.J+1-j=J+1 by dsimp only [J];omega]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    have lengths : s.B+1-used-(j+a)=B+1-a := by dsimp only [B];omega
    rw [lengths]
    apply sum_congr rfl
    intro t _
    have pos : 1≤step := (Nat.zero_le _).trans_lt narrow
    have fixed : (step-1)*j+j=j*step := by
      have eq := congrArg (·*j) (Nat.sub_add_cancel pos : step-1+1=step)
      rwa [Nat.add_mul,Nat.one_mul,Nat.mul_comm step j] at eq
    have pays : a≤(a+t)*step := by
      exact (Nat.le_add_right a t).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a+t) pos)
    have product : (j+a+t)*step=j*step+(a+t)*step := by
      rw [Nat.add_assoc,Nat.add_mul]
    change stop+a-step*(a+t) = s.m*A+(j+a)-(j+a+t)*step-2*h*(r+i)
    rw [Nat.mul_comm step (a+t), product]
    dsimp only [stop]
    omega
  · rw [ite_eq_right room]
    symm
    apply mul_eq_zero.mpr
    right
    by_cases enough : j≤s.J
    · have large : s.B+1-used≤j := by omega
      apply sum_eq_zero
      intro a _
      rw [sum_Ico_eq_sum_range, show s.B+1-used-(j+a)=0 by omega, range_zero, sum_empty]
    · rw [show s.J+1-j=0 by omega,range_zero,sum_empty]
def fastPhase (s : Shape) (A h r d c v δ : ℕ) : ℕ :=
  sumCount (fastLayer s A h r d c v δ) (s.J/d+1)
theorem fastPhase_eq (s : Shape) (A h r d c v δ : ℕ) (narrow : s.J<131071-h) :
    fastPhase s A h r d c v δ = compressedPhase s A h r d c v δ := by
  unfold fastPhase compressedPhase
  rw [sumCount_eq,P1_7_1_3.evaluate_eq]
  exact sum_congr rfl (fun i _=>fastLayer_eq s A h r d c v δ i narrow)
structure Request where
  bank : P1_7.Bank
  reserve : ℕ
  slope : ℕ
  excess : ℕ
  seed : ℕ
end Research6966.FarSourceArithmetic
end Merged_R6966ProofFarSourceArithmetic
end
end

-- Source module LegacyPart219
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960HelperSource6960
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.HelperSource
open Finset Polynomial
open K1_14 (FX L Jet)
open K1_14_1 (PoleData CRTLift evaluated evaluated_mono evaluated_shape)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree jetDegree_le)
open P1_7 (Bank debit)
def helperBank : Bank := ⟨⟨294,408,89,7376⟩,777085255680,779461982⟩
theorem helper_bank_checked : P3_7_1.BankOK helperBank := by
  have moment : P1_7_1_3.momentEstimate 408 89 = 779461982 := by
    refine P1_7_1_3_2.moment_from_blocks
      [(128,109021770),(128,353396160),(128,272672821),(113,44371231)] ?_ rfl rfl
    exact ⟨rfl,rfl,rfl,rfl,True.intro⟩
  exact P3_7_1.checked helperBank rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) moment
inductive HelperTest where
  | twoSlopes | seedBoundary | mixedBoundary | jetBoundary
def HelperTest.slope : HelperTest → ℕ
  | .twoSlopes => 2
  | _ => 1
def HelperTest.excess : HelperTest → ℕ
  | .mixedBoundary => 1
  | .jetBoundary => 7
  | _ => 0
def HelperTest.seed : HelperTest → ℕ
  | .seedBoundary => 86
  | .mixedBoundary => 79
  | _ => 1
end Lower6960.HelperSource
end Merged_R6960HelperSource6960
section Merged_R6960PrefixReceipt
section Merged_R6960DifferentialContact
noncomputable section
namespace Lower6960.DifferentialContact
open MvPolynomial K1_14_2_2_3
open K1_14_2_2_3_1 (partial_append)
variable {K : Type*} [CommRing K]
abbrev A (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K
def Contact (I : Ideal (A K)) (n : ℕ) (f : A K) : Prop :=
  ∀ w : List (Fin 2),w.length<n → partialWord f w∈I
theorem zero_order (I : Ideal (A K)) (f : A K) : Contact I 0 f := by
  intro w h; omega
theorem succ_iff (I : Ideal (A K)) (n : ℕ) (f : A K) :
    Contact I (n+1) f ↔ f∈I ∧ ∀ i, Contact I n (pderiv i f) := by
  constructor
  · intro h; refine ⟨h [] (by simp),?_⟩
    intro i w hw
    rw [←partial_append]
    exact h _ (by simp; omega)
  · rintro ⟨hf,hd⟩ w hw
    induction w using List.reverseRecOn with
    | nil => exact hf
    | append_singleton ws i _ =>
      rw [partial_append]
      apply hd i ws
      simpa using hw
theorem weaken {I : Ideal (A K)} {n m : ℕ} {f : A K} (h : Contact I n f) (le : m≤n) :
    Contact I m f := fun w hw => h w (hw.trans_le le)
def testIdeal (I : Ideal (A K)) (n : ℕ) : Ideal (A K) where
  carrier := {f | Contact I n f}
  zero_mem' := by
    change Contact I n 0
    induction n with
    | zero => exact zero_order I _
    | succ n ih => exact (succ_iff I n 0).2 ⟨I.zero_mem, fun i=>by simpa using ih⟩
  add_mem' := by
    intro f g hf hg
    change Contact I n f at hf
    change Contact I n g at hg
    change Contact I n (f+g)
    induction n generalizing f g with
    | zero => exact zero_order I _
    | succ n ih =>
      obtain ⟨f0,df⟩ := (succ_iff ..).1 hf
      obtain ⟨g0,dg⟩ := (succ_iff ..).1 hg
      exact (succ_iff ..).2 ⟨I.add_mem f0 g0, fun i=>by rw [map_add];exact ih (df i) (dg i)⟩
  smul_mem' := by
    intro a f hf
    change Contact I n f at hf
    change Contact I n (a*f)
    induction n generalizing a f with
    | zero => exact zero_order I _
    | succ n ih =>
      obtain ⟨f0,df⟩ := (succ_iff ..).1 hf
      refine (succ_iff ..).2 ⟨I.mul_mem_left _ f0,?_⟩
      intro i; rw [pderiv_mul]
      have h1:=ih (pderiv i a) (weaken (m:=n) hf (by omega))
      have h2:=ih a (df i)
      intro w hw
      have distrib (g h : A K) : partialWord (g+h) w=partialWord g w+partialWord h w := by
        clear hw
        induction w with
        | nil => rfl
        | cons j w ih => simp only [partialWord,ih,map_add]
      rw [distrib]
      exact I.add_mem (h1 _ hw) (h2 _ hw)
theorem product {I : Ideal (A K)} (n m : ℕ) (f g : A K)
    (hf : Contact I n f) (hg : Contact I m g) : Contact I (n+m) (f*g) := by
  induction n generalizing m f g with
  | zero =>
    rw [Nat.zero_add]
    exact (testIdeal I m).mul_mem_left f hg
  | succ n ih =>
    induction m generalizing g with
    | zero =>
      rw [Nat.add_zero,mul_comm];exact (testIdeal I (n+1)).mul_mem_left g hf
    | succ m jh =>
      have df := ((succ_iff ..).1 hf).2
      have dg := ((succ_iff ..).1 hg).2
      refine (succ_iff ..).2 ⟨I.mul_mem_left f ((succ_iff ..).1 hg).1,?_⟩
      intro i; rw [pderiv_mul]
      apply (testIdeal I (n+1+m)).add_mem
      · change Contact I (n+1+m) ((pderiv i f)*g)
        simpa only [Nat.succ_add,Nat.add_succ] using ih (m+1) (pderiv i f) g (df i) hg
      · change Contact I (n+1+m) (f*(pderiv i g))
        exact jh (pderiv i g) (dg i)
theorem row_power {I : Ideal (A K)} {f : A K} {n : ℕ} (hf : Contact I n f) (k : ℕ) :
    Contact I (k*n) (f^k) := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact zero_order I _
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact product _ _ _ _ ih hf
theorem row_strip {I : Ideal (A K)} (prime : I.IsPrime) (n : ℕ) (g f : A K)
    (unit : g∉I) (h : Contact I n (g*f)) : Contact I n f := by
  induction n generalizing f with
  | zero => exact zero_order I _
  | succ n ih =>
    obtain ⟨prod0,dprod⟩ := (succ_iff ..).1 h
    refine (succ_iff ..).2 ⟨(prime.mem_or_mem prod0).resolve_left unit,?_⟩
    have low := ih f (weaken h (by omega))
    intro i
    apply ih
    have data:=dprod i
    rw [pderiv_mul] at data
    have first := (testIdeal I n).mul_mem_left (pderiv i g) low
    have diff := (testIdeal I n).sub_mem data first
    change g*(pderiv i f) ∈ testIdeal I n
    simpa only [add_sub_cancel_left] using diff
open K1_14 (Jet Seeds)
open K1_14_2 (Ambient toJet)
open K1_14_2_2_3 (shiftedWord specialize_shiftedWord)
def Native (J : Ideal Ambient) (n : ℕ) (P : Jet) : Prop :=
  ∀ w : List (Fin 2),w.length<n → toJet (shiftedWord P w)∈J
private def coords : Jet →+* A Seeds := seedPresentation.toRingHom.comp toJet
private theorem native_iff (J : Ideal Ambient) (n : ℕ) (P : Jet) :
    Native J n P ↔ Contact (J.comap seedPresentation.symm.toRingHom) n (coords P) := by
  have commute (w : List (Fin 2)) : partialWord (coords P) w=coords (shiftedWord P w) := by
    have hh:=specialize_shiftedWord (RingHom.id Seeds) P w
    simpa [coords,specializeJets,MvPolynomial.map_id] using hh.symm
  constructor
  · intro h w hw
    rw [commute]
    change seedPresentation.symm (seedPresentation (toJet (shiftedWord P w)))∈J
    simpa using h w hw
  · intro h w hw
    have mem:=h w hw
    rw [commute] at mem
    change seedPresentation.symm (seedPresentation (toJet (shiftedWord P w)))∈J at mem
    simpa using mem
theorem native_power {J : Ideal Ambient} {n k r : ℕ} {P : Jet} (h : Native J n P)
    (fit : r≤k*n) : Native J r (P^k) := by
  apply (native_iff ..).2
  rw [map_pow]
  exact weaken (row_power ((native_iff ..).1 h) k) fit
theorem native_strip {J : Ideal Ambient} (hJ : J.IsPrime) {G P : Jet} (n : ℕ)
    (outside : toJet G∉J) (h : Native J n (G*P)) : Native J n P := by
  let I := J.comap seedPresentation.symm.toRingHom
  let _ : J.IsPrime := hJ
  have mem := (native_iff ..).1 h
  rw [map_mul] at mem
  apply (native_iff ..).2
  apply row_strip (I:=I) (Ideal.IsPrime.comap seedPresentation.symm.toRingHom) n (coords G) (coords P) _ mem
  change seedPresentation.symm (seedPresentation (toJet G))∉J
  simpa using outside
end Lower6960.DifferentialContact
end
end Merged_R6960DifferentialContact
section Merged_R6960PrefixRows
noncomputable section
namespace Lower6960.PrefixRows
open Polynomial Finset
open K1 (I K)
open K1_14 (Shape Jet FX Seeds Equation L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2 (Ambient toJet UsesSeed jetMarkHom)
open Lower6960.DifferentialContact (Native native_strip native_power weaken)
open Lower6960.HelperPrefix (one_helper timesShape)
open K1_14_2_2_3 (shiftedWord shift_word)
open K1_14_2_2_2_1 (divisor_caps)
open scoped Classical
theorem contact_of_crt {h agreement W reserve : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (P : Jet)
    (inside : P ∈ evaluated Crt word s W) (width : W + 2*h*reserve < s.m*agreement)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (z : K) (S : (Polynomial K)) (residues : MarkResidues D z S)
    (degree : (liftPoly S).natDegree ≤ 131071+h)
    (hits : Finset I) (many : agreement ≤ hits.card)
    (agree : ∀ i ∈ hits, (liftPoly S).eval (nodeL i) = word i) :
    Native (RingHom.ker (jetMarkHom z S)) (reserve+1) P := by
  intro w hw
  have shift : K1_14_3.SeedShift h (evaluated Crt word) s :=
    fun _ _ hin i r => P0_10_1.evaluated_shift Crt word hin i r
  have mem := shift_word shift inside w
  have fit : W+2*h*w.length<s.m*agreement :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : w.length≤reserve)) _) width
  apply RingHom.mem_ker.mpr
  rw [K1_14_2.eval_toJet]
  exact P0_10_1.contact_vanish Crt word noPole z S residues degree hits many agree _ _ fit _ mem
def Common (V : Submodule FX Jet) (G : Jet) : Prop :=
  Irreducible G ∧ 0<G.natDegree ∧ UsesSeed G ∧ ∀ H∈V, G∣H
structure Prepared {ι : Type*} (P : ι→Jet) (s : ι→Shape) (ks : ι→ℕ)
    (V : Submodule FX Jet) (hs : Shape) where
  exception : Jet
  kind : exception=1 ∨ Common V exception
  free : ι→Jet
  helper : Jet
  helper_mem : helper∈V
  helper_ne : helper≠0
  free_ne : ∀ i,free i≠0
  stripped : ∀ i,∃ k : ℕ, P i=exception^k*free i
  free_caps : ∀ i,K1_14_2_2.RowCaps (free i) (s i)
  moving_caps : ∀ i,K1_14_2_2.RowCaps (helper^(ks i)) (timesShape (ks i) hs)
  no_moving : ∀ i,K1_14_3.NoMovingCommon (free i) (helper^(ks i))
  contacts : ∀ i (J : Ideal Ambient),J.IsPrime → toJet exception∉J →
    ∀ r a : ℕ, r≤ks i*a → Native J r (P i) → (∀ H∈V,Native J a H) →
      Native J r (free i) ∧ Native J r (helper^(ks i))
theorem power_caps {H : Jet} {hs : Shape} (hn : H≠0)
    (cap : K1_14_2_2.RowCaps H hs) (k : ℕ) :
    K1_14_2_2.RowCaps (H^k) (timesShape k hs) := by
  open K1_14_2_2_2_1 in
    obtain ⟨hb,hj,hu⟩ := (rowCaps_iff H hs).mp cap
    apply (rowCaps_iff ..).mpr
    have b : jetDegree (H^k)=k*jetDegree H := P1_7_4_1.factorDegree_pow hn k 0
    have u : seedDegree (H^k)=k*seedDegree H := P1_7_4_1.factorDegree_pow hn k 2
    rw [b,u,natDegree_pow]
    exact ⟨Nat.mul_le_mul_left k hb,Nat.mul_le_mul_left k hj,Nat.mul_le_mul_left k hu⟩
theorem prepare {ι : Type*} [Fintype ι] (P : ι→Jet) (s : ι→Shape) (ks : ι→ℕ)
    (V : Submodule FX Jet) (hs : Shape)
    (proper : ∀ i,P i≠0) (caps : ∀ i,K1_14_2_2.RowCaps (P i) (s i))
    (nonzero : ∃ H∈V,H≠0) (vcaps : ∀ H∈V,K1_14_2_2.RowCaps H hs)
    (unique : ∀ G H,Common V G → Common V H → IsRelPrime G H → False) :
    Nonempty (Prepared P s ks V hs) := by
  classical
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
  have select (G : Jet) (kind : G=1 ∨ Common V G) (F : ι→Jet)
      (fac : ∀ i,∃ n : ℕ,P i=G^n*F i) (none : ∀ i Q,Common V Q → ¬ Q∣F i) :
      Nonempty (Prepared P s ks V hs) := by
    have nf (i) : F i≠0 := by
      obtain ⟨n,e⟩ := fac i
      exact right_ne_zero_of_mul (e ▸ proper i)
    obtain ⟨H,mem,nh,avoid⟩ := one_helper F ks V nonzero nf (by
      intro i Q irr div pos useed
      by_contra! all
      exact none i Q ⟨irr,pos,useed,all⟩ div)
    refine ⟨⟨G,kind,F,H,mem,nh,nf,fac,?_,fun i=>power_caps nh (vcaps H mem) _,avoid,?_⟩⟩
    · intro i
      obtain ⟨n,e⟩ := fac i
      exact divisor_caps (proper i) (caps i) (dvd_trans (dvd_mul_left (F i) (G^n)) (dvd_of_eq e.symm))
    · intro i J prime regular r a fit hp hc
      obtain ⟨n,e⟩ := fac i
      rw [e] at hp
      have unit : toJet (G^n)∉J := by
        rw [map_pow]
        exact fun bad => regular (prime.mem_of_pow_mem _ bad)
      exact ⟨native_strip prime r unit hp,native_power (hc H mem) fit⟩
  by_cases ex : ∃ G,Common V G
  · obtain ⟨G,g⟩ := ex
    choose F eq avoid using fun i => (FiniteMultiplicity.of_prime_left g.1.prime (proper i)).exists_eq_pow_mul_and_not_dvd
    apply select G (Or.inr g) F (fun i=>⟨_,eq i⟩)
    intro i Q q div
    by_cases same : G∣Q
    · exact avoid i (same.trans div)
    · exact unique G Q g q (g.1.isRelPrime_iff_not_dvd.mpr same)
  · apply select 1 (Or.inl rfl) P (fun i=>⟨0,by simp⟩)
    exact fun _ Q q _ => ex ⟨Q,q⟩
end Lower6960.PrefixRows
end
end Merged_R6960PrefixRows
end Merged_R6960PrefixReceipt
end

section
section Merged_R6960MainPrefixSource
noncomputable section
namespace Lower6960.MainPrefixSource
open Polynomial
open K1_14 (Jet L liftPoly)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (jetMarkHom toJet)
open HelperSource (helperBank)
open DifferentialContact (Native)
open PrefixRows (Prepared)
open K1_14_2_6_2 (seedIndex)
open K1_14_2_4_2 (factorial_ne_zero)
open K1_14_2_2_3 (shiftedWord)
open K1_14_2_6_2 (seed_iter coordDeriv)
theorem hasse_at_mark {z : K1.K} {S : (Polynomial K1.K)} {P : Jet} {r : ℕ}
    (contact : Native (RingHom.ker (jetMarkHom z S)) (r+1) P)
    (j : Fin 2) (a : ℕ) (within : a≤r) (small : a<K1.p) :
    K1_14.jetAt (K1_14.seedHasse j a P) z S=0 := by
  have rep (n : ℕ) : toJet (shiftedWord P (List.replicate n j)) =
      (coordDeriv (seedIndex j))^[n] (toJet P) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,shiftedWord,Function.iterate_succ_apply',←ih]
      simpa using (seed_iter j 1 (shiftedWord P (List.replicate n j))).symm
  have van := RingHom.mem_ker.mp (contact (List.replicate a j) (by simpa using Nat.lt_succ_of_le within))
  rw [rep,seed_iter,map_nsmul,nsmul_eq_mul,K1_14_2.eval_toJet] at van
  exact (mul_eq_zero.mp van).resolve_left (factorial_ne_zero small)
end Lower6960.MainPrefixSource
end
end Merged_R6960MainPrefixSource
section Merged_R6960PrefixStage
noncomputable section
namespace Lower6960.PrefixStage
open Polynomial
open K1_14 (Jet Shape jetAt)
open K1_14_2 (Ambient toJet jetMarkHom OnJet)
open K1_14_2_2 (RowCaps Active dual orderOn)
open K1_14_2_2R (chainCompatible)
open DifferentialContact (Native)
open K1_14_2_2_3 (shiftedWord)
private theorem shifted_caps {P : Jet} {s : Shape} (hp : RowCaps P s) (w : List (Fin 2)) :
    RowCaps (shiftedWord P w) s := by
  induction w with
  | nil => exact hp
  | cons j w ih => exact P1_7_4_1_2.proof _ _ ih j 1
theorem failed_contact {J : Ideal Ambient} {P : Jet} {s : Shape} {r : ℕ}
    (cap : RowCaps P s) (fails : ¬Native J (r+1) P) :
    ∃ C : Jet, RowCaps C s ∧ toJet C∉J ∧
      ∀ z S, Native (RingHom.ker (jetMarkHom z S)) (r+1) P → jetAt C z S=0 := by
  classical
  unfold Native at fails
  push Not at fails
  obtain ⟨w,hw,fail⟩ := fails
  refine ⟨shiftedWord P w,shifted_caps cap w,fail,?_⟩
  intro z S marked
  exact K1_14_2.eval_toJet _ _ _ ▸ RingHom.mem_ker.mp (marked w hw)
theorem order_or_cut {J : Ideal Ambient} (active : Active J) (dualJ : dual J)
    {r : ℕ} (small : r<K1.p) {P Q : Jet} {s t : Shape}
    (cp : RowCaps P s) (cq : RowCaps Q t) (nq : Q≠0) (slope : 0<t.J) :
    (orderOn J P (r+1) ∧ orderOn J Q (r+1) ∧ chainCompatible P Q J) ∨
      ∃ C : Jet, (RowCaps C s ∨ RowCaps C t) ∧ toJet C∉J ∧
        ∀ z S, OnJet J z S →
          Native (RingHom.ker (jetMarkHom z S)) (r+1) P →
          Native (RingHom.ker (jetMarkHom z S)) (r+1) Q → jetAt C z S=0 := by
  classical
  by_cases p : Native J (r+1) P
  · by_cases q : Native J (r+1) Q
    · by_cases compat : chainCompatible P Q J
      · exact Or.inl ⟨HelperPrefix.dual_order_of_tests active dualJ P r small
          (fun w hw => p w (Nat.lt_succ_of_le hw)),
          HelperPrefix.dual_order_of_tests active dualJ Q r small
          (fun w hw => q w (Nat.lt_succ_of_le hw)),compat⟩
      · unfold chainCompatible at compat
        push Not at compat
        obtain ⟨f,_,_,_,div,mem,g,a,clear,proper⟩ := compat
        refine Or.inr ⟨K1_14_3R.chainCutter g,Or.inr
          (K1_14_3R.chainCutter_caps_of_dvd nq cq slope div clear),proper,?_⟩
        intro z S on _ _
        apply K1_14_3R.chainCutter_zero clear
        have hz := RingHom.mem_ker.mp (on mem)
        simpa only [K1_14_2.eval_toJet,jetAt,eval₂_C,coe_eval₂RingHom,K1_14.atMark] using hz
    · obtain ⟨C,cap,out,zero⟩ := failed_contact cq q
      exact Or.inr ⟨C,Or.inr cap,out,fun z S _ _ hq=>zero z S hq⟩
  · obtain ⟨C,cap,out,zero⟩ := failed_contact cp p
    exact Or.inr ⟨C,Or.inl cap,out,fun z S _ hp _=>zero z S hp⟩
open HelperSource (helperBank)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift evaluated nodeL MarkResidues)
open PrefixRows (Prepared)
end Lower6960.PrefixStage
end
end Merged_R6960PrefixStage
section Merged_R6960ExceptionalStage
noncomputable section
namespace Lower6960.ExceptionalStage
open Polynomial Finset
open K1_14 (Jet Shape jetAt)
open K1_14_2 (Ambient toJet jetMarkHom)
open K1_14_2_2 (RowCaps Active dual orderOn mass)
open K1_14_2_2_4 (pairCap)
open DifferentialContact (Native)
open K1_14_2_2_2_3 (jetEquiv jetEquiv_apply)
open Lower6960.PrefixRows (power_caps)
open Lower6960.PrefixStage (failed_contact)
theorem filter {G Q : Jet} (irr : Irreducible G) (avoid : ¬G∣Q) {s t : Shape}
    (gs : RowCaps G s) (qt : RowCaps Q t) (js : s.J≤s.B) (jt : t.J≤t.B)
    (parents : Finset (Ideal Ambient))
    (on : ∀ I∈parents, Active I ∧ dual I ∧ toJet G∈I) (r : ℕ) (small : r<K1.p) :
    ∃ survivors ⊆ parents,
      (∀ I∈survivors, Native I (r+1) Q) ∧
      (∀ c : Fin 4, (r+1)*mass survivors c≤pairCap s t c) ∧
      ∀ I∈parents, I∉survivors →
        ∃ C : Jet, RowCaps C t ∧ toJet C∉I ∧
          ∀ z S, Native (RingHom.ker (jetMarkHom z S)) (r+1) Q → jetAt C z S=0 := by
  classical
  let kept := parents.filter (fun I=>Native I (r+1) Q)
  have spec {I} : I∈kept ↔ I∈parents ∧ Native I (r+1) Q := mem_filter
  have ambientPrime : Irreducible (toJet G) := by
    rw [←jetEquiv_apply]
    exact (MulEquiv.irreducible_iff K1_14_2_2_2_3.jetEquiv).mpr irr
  have proper : IsRelPrime (toJet G) (toJet Q) := by
    apply ambientPrime.isRelPrime_iff_not_dvd.mpr
    rwa [←jetEquiv_apply,←jetEquiv_apply,map_dvd_iff]
  refine ⟨kept,fun _ hin=>(spec.mp hin).1,fun _ hin=>(spec.mp hin).2,?_,?_⟩
  · intro c
    apply HelperPrefix.exceptional_history G Q s t kept (r+1) (Nat.succ_pos _) c irr.ne_zero
      (fun hz=>avoid (hz ▸ dvd_zero G)) proper js jt (power_caps irr.ne_zero gs _) qt
    intro I hi
    obtain ⟨p,d,g⟩ := on I (spec.mp hi).1
    exact ⟨p,d,g,HelperPrefix.dual_order_of_tests p d Q r small
      (fun w hw=>(spec.mp hi).2 w (Nat.lt_succ_of_le hw))⟩
  · intro I inside fails
    exact failed_contact qt (fun pass=>fails (spec.mpr ⟨inside,pass⟩))
end Lower6960.ExceptionalStage
end
end Merged_R6960ExceptionalStage
end

section
section Merged_R6966ProofFarSourceData
namespace Research6966.FarSourceData
open FarSourceArithmetic (Request)
open Lower6960
def helper (test : HelperSource.HelperTest) : Request :=
  ⟨HelperSource.helperBank, 10, test.slope, test.excess, test.seed⟩
end Research6966.FarSourceData
end Merged_R6966ProofFarSourceData
end
end
end PackLegacyPart219

section PackLegacyPart243
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
-- Source module LegacyPart242
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option maxRecDepth 18000
namespace KShort
open P1_7_1_3 (blockEstimate block_append momentEstimate)
namespace Row0
def bank (w : ℕ) : P1_7.Bank := ⟨⟨760,1062,219,w⟩,12802161377280,33819070329⟩
private theorem receipt : momentEstimate 1062 219 = 33819070329 := MiscMom.moment_of_fast 1062 219 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=760) (B:=1062) (J:=219) (N:=12802161377280) (M:=33819070329)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row0
namespace Row1
def bank (w : ℕ) : P1_7.Bank := ⟨⟨871,1217,251,w⟩,19255759208448,58267679675⟩
private theorem receipt : momentEstimate 1217 251 = 58267679675 := MiscMom.moment_of_fast 1217 251 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=871) (B:=1217) (J:=251) (N:=19255759208448) (M:=58267679675)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row1
namespace Row3
def bank (w : ℕ) : P1_7.Bank := ⟨⟨977,1365,282,w⟩,27193228132352,92265005105⟩
private theorem receipt : momentEstimate 1365 282 = 92265005105 := MiscMom.moment_of_fast 1365 282 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=977) (B:=1365) (J:=282) (N:=27193228132352) (M:=92265005105)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row3
namespace Row5
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1237,1728,357,w⟩,55129899794432,236653480134⟩
private theorem receipt : momentEstimate 1728 357 = 236653480134 := MiscMom.moment_of_fast 1728 357 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1237) (B:=1728) (J:=357) (N:=55129899794432) (M:=236653480134)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row5
namespace Row10
def bank (w : ℕ) : P1_7.Bank := ⟨⟨2237,3127,645,w⟩,325236093878272,2528940567927⟩
private theorem receipt : momentEstimate 3127 645 = 2528940567927 := MiscMom.moment_of_fast 3127 645 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=2237) (B:=3127) (J:=645) (N:=325236093878272) (M:=2528940567927)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row10
namespace Row11
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3627,5068,1048,w⟩,1387348936359936,17465162298552⟩
private theorem receipt : momentEstimate 5068 1048 = 17465162298552 := MiscMom.moment_of_fast 5068 1048 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3627) (B:=5068) (J:=1048) (N:=1387348936359936) (M:=17465162298552)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row11
namespace Row13
def bank (w : ℕ) : P1_7.Bank := ⟨⟨4148,5796,1200,w⟩,2076785410310144,29899329427534⟩
private theorem receipt : momentEstimate 5796 1200 = 29899329427534 := MiscMom.moment_of_fast 5796 1200 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=4148) (B:=5796) (J:=1200) (N:=2076785410310144) (M:=29899329427534)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row13
namespace Row14
def bank (w : ℕ) : P1_7.Bank := ⟨⟨4769,6663,1379,w⟩,3154517829877760,52193807912618⟩
private theorem receipt : momentEstimate 6663 1379 = 52193807912618 := MiscMom.moment_of_fast 6663 1379 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=4769) (B:=6663) (J:=1379) (N:=3154517829877760) (M:=52193807912618)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row14
namespace Row17
def bank (w : ℕ) : P1_7.Bank := ⟨⟨452,630,132,w⟩,2732591153152,4263979417⟩
private theorem receipt : momentEstimate 630 132 = 4263979417 := MiscMom.moment_of_fast 630 132 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=452) (B:=630) (J:=132) (N:=2732591153152) (M:=4263979417)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row17
namespace Row18
def bank (w : ℕ) : P1_7.Bank := ⟨⟨513,715,150,w⟩,3993643515904,7069825871⟩
private theorem receipt : momentEstimate 715 150 = 7069825871 := MiscMom.moment_of_fast 715 150 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=513) (B:=715) (J:=150) (N:=3993643515904) (M:=7069825871)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row18
namespace Row22
def bank (w : ℕ) : P1_7.Bank := ⟨⟨590,822,175,w⟩,6134305914880,12472818008⟩
private theorem receipt : momentEstimate 822 175 = 12472818008 := MiscMom.moment_of_fast 822 175 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=590) (B:=822) (J:=175) (N:=6134305914880) (M:=12472818008)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row22
namespace Row23
def bank (w : ℕ) : P1_7.Bank := ⟨⟨759,1057,224,w⟩,12986430259200,33902411752⟩
private theorem receipt : momentEstimate 1057 224 = 33902411752 := MiscMom.moment_of_fast 1057 224 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=759) (B:=1057) (J:=224) (N:=12986430259200) (M:=33902411752)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row23
namespace Row27
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1040,1449,307,w⟩,33357674577920,119448313737⟩
private theorem receipt : momentEstimate 1449 307 = 119448313737 := MiscMom.moment_of_fast 1449 307 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1040) (B:=1449) (J:=307) (N:=33357674577920) (M:=119448313737)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row27
namespace Row28
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1410,1965,415,w⟩,82842096762880,402352377812⟩
private theorem receipt : momentEstimate 1965 415 = 402352377812 := MiscMom.moment_of_fast 1965 415 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1410) (B:=1965) (J:=415) (N:=82842096762880) (M:=402352377812)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row28
namespace Row29
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1563,2179,456,w⟩,112047562424320,603796303809⟩
private theorem receipt : momentEstimate 2179 456 = 603796303809 := MiscMom.moment_of_fast 2179 456 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1563) (B:=2179) (J:=456) (N:=112047562424320) (M:=603796303809)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row29
namespace Row31
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3212,4477,943,w⟩,975550719983616,10792945467574⟩
private theorem receipt : momentEstimate 4477 943 = 10792945467574 := MiscMom.moment_of_fast 4477 943 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3212) (B:=4477) (J:=943) (N:=975550719983616) (M:=10792945467574)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row31
namespace Row33
def bank (w : ℕ) : P1_7.Bank := ⟨⟨2790,3888,821,w⟩,640622005059584,6152853221308⟩
private theorem receipt : momentEstimate 3888 821 = 6152853221308 := MiscMom.moment_of_fast 3888 821 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=2790) (B:=3888) (J:=821) (N:=640622005059584) (M:=6152853221308)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row33
end KShort
end
end

-- Source module LegacyPart243
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option maxRecDepth 18000
namespace KShort
open P1_7_1_3 (blockEstimate block_append momentEstimate)
namespace Row2
def bank (w : ℕ) : P1_7.Bank := ⟨⟨919,1284,265,w⟩,22622253875200,72210151616⟩
private theorem receipt : momentEstimate 1284 265 = 72210151616 := MiscMom.moment_of_fast 1284 265 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=919) (B:=1284) (J:=265) (N:=22622253875200) (M:=72210151616)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row2
namespace Row4
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1012,1414,292,w⟩,30208354680832,106185699747⟩
private theorem receipt : momentEstimate 1414 292 = 106185699747 := MiscMom.moment_of_fast 1414 292 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1012) (B:=1414) (J:=292) (N:=30208354680832) (M:=106185699747)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row4
namespace Row6
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1472,2057,425,w⟩,92868353196032,474846141224⟩
private theorem receipt : momentEstimate 2057 425 = 474846141224 := MiscMom.moment_of_fast 2057 425 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1472) (B:=2057) (J:=425) (N:=92868353196032) (M:=474846141224)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row6
namespace Row7
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1945,2718,562,w⟩,214195331399680,1446878611304⟩
private theorem receipt : momentEstimate 2718 562 = 1446878611304 := MiscMom.moment_of_fast 2718 562 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1945) (B:=2718) (J:=562) (N:=214195331399680) (M:=1446878611304)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row7
namespace Row8
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1370,1915,395,w⟩,74808329502720,356333429758⟩
private theorem receipt : momentEstimate 1915 395 = 356333429758 := MiscMom.moment_of_fast 1915 395 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1370) (B:=1915) (J:=395) (N:=74808329502720) (M:=356333429758)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row8
namespace Row9
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1570,2195,453,w⟩,112599566647296,614971364555⟩
private theorem receipt : momentEstimate 2195 453 = 614971364555 := MiscMom.moment_of_fast 2195 453 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1570) (B:=2195) (J:=453) (N:=112599566647296) (M:=614971364555)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row9
namespace Row12
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3066,4286,885,w⟩,837581131218944,8926320004875⟩
private theorem receipt : momentEstimate 4286 885 = 8926320004875 := MiscMom.moment_of_fast 4286 885 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3066) (B:=4286) (J:=885) (N:=837581131218944) (M:=8926320004875)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row12
namespace Row15
def bank (w : ℕ) : P1_7.Bank := ⟨⟨4113,5751,1186,w⟩,2019614409359360,28892382211357⟩
private theorem receipt : momentEstimate 5751 1186 = 28892382211357 := MiscMom.moment_of_fast 5751 1186 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=4113) (B:=5751) (J:=1186) (N:=2019614409359360) (M:=28892382211357)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row15
namespace Row16
def bank (w : ℕ) : P1_7.Bank := ⟨⟨5267,7352,1533,w⟩,4270504724135936,77812994093461⟩
private theorem receipt : momentEstimate 7352 1533 = 77812994093461 := MiscMom.moment_of_fast 7352 1533 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=5267) (B:=7352) (J:=1533) (N:=4270504724135936) (M:=77812994093461)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row16
namespace Row19
def bank (w : ℕ) : P1_7.Bank := ⟨⟨525,732,154,w⟩,4290000977920,7781470079⟩
private theorem receipt : momentEstimate 732 154 = 7781470079 := MiscMom.moment_of_fast 732 154 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=525) (B:=732) (J:=154) (N:=4290000977920) (M:=7781470079)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row19
namespace Row20
def bank (w : ℕ) : P1_7.Bank := ⟨⟨460,641,135,w⟩,2890541301760,4586988475⟩
private theorem receipt : momentEstimate 641 135 = 4586988475 := MiscMom.moment_of_fast 641 135 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=460) (B:=641) (J:=135) (N:=2890541301760) (M:=4586988475)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row20
namespace Row21
def bank (w : ℕ) : P1_7.Bank := ⟨⟨536,747,158,w⟩,4581550194688,8472441750⟩
private theorem receipt : momentEstimate 747 158 = 8472441750 := MiscMom.moment_of_fast 747 158 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=536) (B:=747) (J:=158) (N:=4581550194688) (M:=8472441750)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row21
namespace Row24
def bank (w : ℕ) : P1_7.Bank := ⟨⟨816,1137,241,w⟩,16139382161408,45372450751⟩
private theorem receipt : momentEstimate 1137 241 = 45372450751 := MiscMom.moment_of_fast 1137 241 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=816) (B:=1137) (J:=241) (N:=16139382161408) (M:=45372450751)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row24
namespace Row25
def bank (w : ℕ) : P1_7.Bank := ⟨⟨724,1009,210,w⟩,11126915727360,27767960714⟩
private theorem receipt : momentEstimate 1009 210 = 27767960714 := MiscMom.moment_of_fast 1009 210 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=724) (B:=1009) (J:=210) (N:=11126915727360) (M:=27767960714)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row25
namespace Row26
def bank (w : ℕ) : P1_7.Bank := ⟨⟨849,1183,251,w⟩,18187564351488,53198611685⟩
private theorem receipt : momentEstimate 1183 251 = 53198611685 := MiscMom.moment_of_fast 1183 251 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=849) (B:=1183) (J:=251) (N:=18187564351488) (M:=53198611685)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row26
namespace Row30
def bank (w : ℕ) : P1_7.Bank := ⟨⟨2673,3726,785,w⟩,562542020132864,5180954916759⟩
private theorem receipt : momentEstimate 3726 785 = 5180954916759 := MiscMom.moment_of_fast 3726 785 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=2673) (B:=3726) (J:=785) (N:=562542020132864) (M:=5180954916759)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row30
namespace Row32
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3611,5033,1058,w⟩,1383761917247488,17207988050876⟩
private theorem receipt : momentEstimate 5033 1058 = 17207988050876 := MiscMom.moment_of_fast 5033 1058 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3611) (B:=5033) (J:=1058) (N:=1383761917247488) (M:=17207988050876)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row32
end KShort
end
end
end PackLegacyPart243
