-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart153
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Fast073
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_3R_3_1_3_5
noncomputable section
open K1_13_6_3_5_3 (CurvePlace)
open K1_14_3R_3_1 (pencilAlgebra)
open K1_14_3R_3_1_3 (GaussAt PlaceResidue placeConstants pencilAlgebra_polynomial)
open Polynomial
open scoped Polynomial WithZero
variable {k F : Type} [Field k] [Field F] [Algebra k F]
private theorem normalize (w : Valuation F ℤᵐ⁰) (hw : w.IsNontrivial)
    (hk : w.IsTrivialOn k) :
    ∃ p : CurvePlace k F, p.value.IsEquiv w ∧ (Function.Surjective w → p.value = w) := by
  let : w.IsNontrivial := hw
  let : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' w
  let e := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt w
  let f := e.toMonoidWithZeroHom
  have hmono : StrictMono f :=
    Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono w
  let f' : _ →*₀o WithZero (Multiplicative ℤ) := ⟨f, hmono.monotone⟩
  let v := w.restrict.map f'
  have he : v.IsEquiv w :=
    (Valuation.isEquiv_map_self_of_strictMono f' hmono.injective).trans w.isEquiv_restrict.symm
  let p : CurvePlace k F :=
    { value := v
      normalized := e.surjective.comp (MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _)
      on_constants := (he.symm.isTrivialOn hk).eq_one }
  refine ⟨p, he, fun hs => Valuation.ext fun x => ?_⟩
  exact Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hs x
section Extension
local instance : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k (F := F)
private theorem pencil_C (a : k) :
    algebraMap (RatFunc k) (RatFunc F) (RatFunc.C a) = RatFunc.C (algebraMap k F a) := by
  simpa only [Polynomial.map_C, RatFunc.algebraMap_C] using
    (pencilAlgebra_polynomial (F := F) (Polynomial.C a))
private theorem pencil_X :
    algebraMap (RatFunc k) (RatFunc F) RatFunc.X = RatFunc.X := by
  simpa only [Polynomial.map_X, RatFunc.algebraMap_X] using
    (pencilAlgebra_polynomial (F := F) (Polynomial.X : (Polynomial k)))
private theorem residue_zero_iff {L : Type} [Field L] (w : Valuation L ℤᵐ⁰)
    (z : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring z = 0 ↔ w (z : L) < 1 :=
  (IsLocalRing.residue_eq_zero_iff z).trans w.mem_maximalIdeal_iff
private theorem gauss_restriction (p : CurvePlace k F)
    (q : CurvePlace (RatFunc k) (RatFunc F))
    (he : p.value.IsEquiv (q.value.comap RatFunc.C))
    [FiniteDimensional k (PlaceResidue p)] (P : (Polynomial F)) :
    q.value (algebraMap (Polynomial F) (RatFunc F) P) =
      P.support.sup (fun i => q.value (RatFunc.C (P.coeff i))) := by
  classical
  let A := p.value.valuationSubring
  let B := q.value.valuationSubring
  let ι : A →+* B := (RatFunc.C.comp A.subtype).codRestrict B.toSubring
    (fun z => he.le_one_iff_le_one.mp z.2)
  let : IsLocalHom ι := ⟨fun z hz => by
    apply ((Valuation.valuationSubring.integers p.value).isUnit_iff_valuation_eq_one).mpr
    exact he.eq_one_iff_eq_one.mpr
      (((Valuation.valuationSubring.integers q.value).isUnit_iff_valuation_eq_one).mp hz)⟩
  let e : PlaceResidue p →+* PlaceResidue q := IsLocalRing.ResidueField.map ι
  let : Algebra (PlaceResidue p) (PlaceResidue q) := e.toAlgebra
  let : Algebra k (PlaceResidue q) := (e.comp (algebraMap k (PlaceResidue p))).toAlgebra
  let : IsScalarTower k (PlaceResidue p) (PlaceResidue q) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let r : RatFunc k →+* PlaceResidue q := (IsLocalRing.residue B).comp (placeConstants q)
  have hr : (algebraMap k (PlaceResidue q)).comp (RingHom.id k) =
      r.comp (algebraMap k (RatFunc k)) := by
    ext a
    change e (IsLocalRing.residue A (placeConstants p a)) =
      IsLocalRing.residue B (placeConstants q (algebraMap k (RatFunc k) a))
    dsimp only [e]
    rw [IsLocalRing.ResidueField.map_residue]
    apply congrArg (IsLocalRing.residue B)
    apply Subtype.ext
    change RatFunc.C (algebraMap k F a) =
      algebraMap (RatFunc k) (RatFunc F) (algebraMap k (RatFunc k) a)
    rw [RatFunc.algebraMap_eq_C, pencil_C]
  let x : B := placeConstants q (RatFunc.X : RatFunc k)
  have hx : (x : RatFunc F) = RatFunc.X := pencil_X
  have ht : Transcendental k (IsLocalRing.residue B x) :=
    RatFunc.transcendental_X.ringHom_of_comp_eq (f := RingHom.id k) (g := r)
      (fun a => ⟨a, rfl⟩) r.injective hr
  let : Algebra.IsAlgebraic k (PlaceResidue p) := Algebra.IsAlgebraic.of_finite _ _
  have ht' : Transcendental (PlaceResidue p) (IsLocalRing.residue B x) :=
    (Algebra.IsAlgebraic.transcendental_iff k (PlaceResidue p)).mp ht
  obtain rfl | hP := eq_or_ne P 0
  · simp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.mpr hP) (fun i => q.value (RatFunc.C (P.coeff i)))
  let b := P.coeff m
  have hb : b ≠ 0 := mem_support_iff.mp hm
  have hvb : 0 < q.value (RatFunc.C b) := q.value.pos_iff.mpr ((_root_.map_ne_zero RatFunc.C).2 hb)
  have hd (i : ℕ) : p.value (P.coeff i / b) ≤ 1 := by
    apply he.le_one_iff_le_one.mpr
    change q.value (RatFunc.C (P.coeff i / b)) ≤ 1
    rw [map_div₀, q.value.map_div, div_le_one₀ hvb]
    by_cases hi : i ∈ P.support
    · exact (Finset.le_sup (f := fun j => q.value (RatFunc.C (P.coeff j))) hi).trans_eq hmax
    · simp [notMem_support_iff.mp hi]
  let d (i : ℕ) : A := ⟨P.coeff i / b, hd i⟩
  let S : (Polynomial A) := ∑ i ∈ P.support, monomial i (d i)
  have hcoeff : S.coeff m = d m := by
    simp [S, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, hm]
  have hdm : d m = 1 := Subtype.ext (div_self hb)
  let T := S.map (IsLocalRing.residue A)
  have hT : T ≠ 0 := by
    intro h
    have hh : T.coeff m = 1 := by simp [T, hcoeff, hdm]
    simp [h] at hh
  let z : B := S.eval₂ ι x
  have hz : IsLocalRing.residue B z = aeval (IsLocalRing.residue B x) T := by
    dsimp only [z, T]
    rw [Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
  have hzval : q.value (z : RatFunc F) = 1 := by
    refine le_antisymm z.2 (le_of_not_gt fun hlt => hT ?_)
    have hzero := (residue_zero_iff q.value z).mpr hlt
    rw [hz] at hzero
    exact (transcendental_iff_injective.mp ht') (by simpa using hzero)
  have hscale : algebraMap (Polynomial F) (RatFunc F) P = RatFunc.C b * (z : RatFunc F) := by
    have hpoly : algebraMap (Polynomial F) (RatFunc F) P = P.eval₂ RatFunc.C RatFunc.X := by
      rw [← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_def, RatFunc.algebraMap_eq_C]
    rw [hpoly, eval₂_eq_sum, sum_def]
    change _ = RatFunc.C b * B.subtype (S.eval₂ ι x)
    rw [Polynomial.hom_eval₂]
    change _ = RatFunc.C b * S.eval₂ (RatFunc.C.comp A.subtype) (x : RatFunc F)
    rw [hx]
    simp only [S, eval₂_finsetSum, eval₂_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = RatFunc.C b * (RatFunc.C (P.coeff i / b) * RatFunc.X ^ i)
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hb]
  rw [hscale, map_mul, hzval, mul_one]
  exact hmax.symm
private theorem restriction_surjective (q : CurvePlace (RatFunc k) (RatFunc F))
    (h : ∀ P : (Polynomial F), q.value (algebraMap (Polynomial F) (RatFunc F) P) =
      P.support.sup (fun i => q.value (RatFunc.C (P.coeff i)))) :
    Function.Surjective (q.value.comap RatFunc.C) := by
  classical
  have hpoly (P : (Polynomial F)) :
      ∃ a : F, q.value (RatFunc.C a) = q.value (algebraMap (Polynomial F) (RatFunc F) P) := by
    obtain rfl | hp := eq_or_ne P 0
    · exact ⟨0, by simp⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup P.support
      (Polynomial.support_nonempty.mpr hp) (fun i => q.value (RatFunc.C (P.coeff i)))
    exact ⟨P.coeff i, hi.symm.trans (h P).symm⟩
  intro γ
  obtain ⟨y, rfl⟩ := q.normalized γ
  induction y using RatFunc.induction_on with
  | _ P Q _ =>
    obtain ⟨a, ha⟩ := hpoly P
    obtain ⟨b, hb⟩ := hpoly Q
    refine ⟨a / b, ?_⟩
    change q.value (RatFunc.C (a / b)) = _
    rw [map_div₀, q.value.map_div, q.value.map_div, ha, hb]
end Extension
theorem proof : K1_14_3R_3_1_3.c5 := by
  intro k F _ _ _ hres q
  let : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k (F := F)
  by_cases h : ∀ x : F, q.value (RatFunc.C x) ≤ 1
  · exact Or.inl h
  right
  obtain ⟨x, hx⟩ := not_forall.mp h
  have hx' := lt_of_not_ge hx
  let w := q.value.comap RatFunc.C
  have hw : w.IsNontrivial := ⟨⟨x, (zero_lt_one.trans hx').ne', hx'.ne'⟩⟩
  have hk : w.IsTrivialOn k := ⟨fun a ha => by
    change q.value (RatFunc.C (algebraMap k F a)) = 1
    rw [← pencil_C]
    exact q.on_constants _ ((_root_.map_ne_zero RatFunc.C).2 ha)⟩
  obtain ⟨p, he, hp⟩ := normalize w hw hk
  let : FiniteDimensional k (PlaceResidue p) := hres p
  have hG := gauss_restriction p q he
  have hw' := hp (restriction_surjective q hG)
  have hcoeff (a : F) : p.value a = q.value (RatFunc.C a) :=
    DFunLike.congr_fun hw' a
  refine ⟨p, fun P => ?_⟩
  simpa only [hcoeff] using hG P
end
end K1_14_3R_3_1_3_5
end
section
namespace K1_14_3_6_2
noncomputable section
open K1 K1_13_5 K1_13_5_3 K1_14_3_6 Polynomial PolynomialDifferential
open K1_13 (Geom Row atJet embed extend jet)
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem eval_at_center (S : (Polynomial Geom)) : (S.map constants).eval center = toCenter S := by
  rw [Polynomial.eval_map]
  change eval₂RingHom constants center S = toCenter S
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    simp [constants]
  · simp [center]
theorem specialization_flatten (f : Row 2) (S : (Polynomial Geom)) :
    differentialSpecialization (flatten f) S = atJet f S := by
  let x : Option (Fin 2) → (Polynomial Geom) := fun
    | none => Polynomial.X
    | some i => jet S i
  have h := MvPolynomial.aeval_optionEquivRight_symm (R := Geom) x f
  have hx : x none = Polynomial.X := rfl
  have hj : (fun i => x (some i)) = jet S := rfl
  rw [hx, hj, Polynomial.aeval_X_left] at h
  rw [show (AlgHom.id Geom (Polynomial Geom)).toRingHom = RingHom.id ((Polynomial Geom)) from rfl,
    MvPolynomial.map_id, MvPolynomial.aeval_eq_eval] at h
  unfold flatten at *
  unfold atJet differentialSpecialization
  refine (AlgHom.congr_fun ?_ _).trans h
  apply MvPolynomial.algHom_ext
  intro v
  rw [differentialSpecializationHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  cases v <;> rfl
end
end K1_14_3_6_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_3R_3_1_3_3
noncomputable section
open K1_14_3R_3_1 (SeparatingParameter pencilAlgebra)
open K1_14_3R_3_1_3 (pencilAlgebra_polynomial)
open scoped Polynomial nonZeroDivisors RatFunc
variable {k F : Type} [Field k] [Field F] [Algebra k F]
attribute [local instance] Polynomial.algebra
private theorem transcendental_C {t : F} (ht : Transcendental k t) :
    let := pencilAlgebra k (F := F)
    Transcendental (RatFunc k) (RatFunc.C t) := by
  let := pencilAlgebra k (F := F)
  let j := algebraMap (Polynomial (Polynomial k)) (Polynomial (RatFunc k))
  let f := (Polynomial.aeval (R := RatFunc k) (RatFunc.C t)).toRingHom
  let g := (algebraMap (Polynomial F) (RatFunc F)).comp
    ((Polynomial.mapRingHom (Polynomial.aeval (R := k) t).toRingHom).comp
      (Polynomial.Bivariate.swap (R := k)).toRingHom)
  have hfg : f.comp j = g := by
    apply Polynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, f, g, j, Polynomial.algebraMap_def,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      change Polynomial.aeval (R := RatFunc k) (RatFunc.C t)
        (Polynomial.C (algebraMap (Polynomial k) (RatFunc k) q)) =
        algebraMap (Polynomial F) (RatFunc F)
          ((Polynomial.Bivariate.swap (Polynomial.C q)).map
            (Polynomial.aeval (R := k) t).toRingHom)
      rw [Polynomial.aeval_C, pencilAlgebra_polynomial, Polynomial.Bivariate.swap_C,
        Polynomial.map_map]
      have hmap : (Polynomial.aeval (R := k) t).toRingHom.comp Polynomial.C =
          algebraMap k F := by
        apply RingHom.ext
        intro a
        exact Polynomial.aeval_C t a
      rw [hmap]
    · simp only [RingHom.comp_apply, f, g, j, Polynomial.algebraMap_def,
        Polynomial.coe_mapRingHom, Polynomial.map_X]
      change Polynomial.aeval (R := RatFunc k) (RatFunc.C t) Polynomial.X =
        algebraMap (Polynomial F) (RatFunc F)
          ((Polynomial.Bivariate.swap (Polynomial.X : (Polynomial (Polynomial k)))).map
            (Polynomial.aeval (R := k) t).toRingHom)
      rw [Polynomial.Bivariate.swap_Y, Polynomial.map_C]
      simp
  have hg : Function.Injective g :=
    (RatFunc.algebraMap_injective F).comp
      ((Polynomial.map_injective _ (transcendental_iff_injective.mp ht)).comp
        (Polynomial.Bivariate.swap (R := k)).injective)
  let M := ((Polynomial k)⁰).map (Polynomial.C : (Polynomial k) →+* (Polynomial (Polynomial k))).toMonoidHom
  let : IsLocalization M (Polynomial (RatFunc k)) := Polynomial.isLocalization _ _
  apply transcendental_iff.mpr
  intro p hp
  obtain ⟨⟨q, d⟩, hd⟩ := IsLocalization.surj M p
  change p * j (d : (Polynomial (Polynomial k))) = j q at hd
  have hz : g q = 0 := by
    rw [← hfg]
    change f (j q) = 0
    change f p = 0 at hp
    rw [← hd, map_mul, hp, zero_mul]
  have hq : q = 0 := hg (hz.trans (map_zero g).symm)
  rw [hq, map_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_right (IsLocalization.map_units (Polynomial (RatFunc k)) d).ne_zero
private def constantsComap {L : Type} [Field L] [Algebra L F]
    (S : Subfield (RatFunc F)) (h : ∀ a : L, RatFunc.C (algebraMap L F a) ∈ S) :
    IntermediateField L F :=
  (S.comap (RatFunc.C : F →+* RatFunc F)).toIntermediateField
    (fun a => Subfield.mem_comap.mpr (h a))
private theorem ratFunc_mem (S : Subfield (RatFunc F))
    (hC : ∀ a : F, RatFunc.C a ∈ S) (hX : RatFunc.X ∈ S) (z : RatFunc F) :
    z ∈ S := by
  have hpoly (p : (Polynomial F)) : algebraMap (Polynomial F) (RatFunc F) p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact map_add (algebraMap (Polynomial F) (RatFunc F)) p q ▸ S.add_mem hp hq
    | monomial n a =>
      rw [RatFunc.algebraMap_monomial]
      exact S.mul_mem (hC a) (S.pow_mem hX _)
  induction z using RatFunc.induction_on with
  | f p q _ => exact S.div_mem (hpoly p) (hpoly q)
theorem proof : K1_14_3R_3_1_3.c3 := by
  intro k F _ _ _ t ht
  let := pencilAlgebra k (F := F)
  let E := IntermediateField.adjoin k ({t} : Set F)
  let D := IntermediateField.adjoin (RatFunc k) ({RatFunc.C t} : Set (RatFunc F))
  let : FiniteDimensional E F := ht.2.1
  let : Algebra.IsSeparable E F := ht.2.2
  have hconst (a : k) : RatFunc.C (algebraMap k F a) ∈ D := by
    have h := D.algebraMap_mem (RatFunc.C a)
    rw [← RatFunc.algebraMap_C, pencilAlgebra_polynomial, Polynomial.map_C,
      RatFunc.algebraMap_C] at h
    exact h
  have hX : RatFunc.X ∈ D := by
    have h := D.algebraMap_mem (RatFunc.X : RatFunc k)
    rw [← RatFunc.algebraMap_X, pencilAlgebra_polynomial, Polynomial.map_X,
      RatFunc.algebraMap_X] at h
    exact h
  have hE (a : E) : RatFunc.C (a : F) ∈ D := by
    let S := constantsComap D.toSubfield hconst
    have hle : E ≤ S := IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    exact hle a.property
  let i : E →+* D := (RatFunc.C.comp (algebraMap E F)).codRestrict D.toSubring hE
  obtain ⟨a, ha⟩ := Field.exists_primitive_element E F
  let B := IntermediateField.adjoin D ({RatFunc.C a} : Set (RatFunc F))
  have hgen : B = ⊤ := by
    apply top_unique
    intro z _
    have hB (b : E) : RatFunc.C (algebraMap E F b) ∈ B :=
      B.algebraMap_mem (⟨_, hE b⟩ : D)
    let S := constantsComap B.toSubfield hB
    have hle : IntermediateField.adjoin E ({a} : Set F) ≤ S :=
      IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    have hC (b : F) : RatFunc.C b ∈ B := by
      apply hle
      rw [ha]
      exact IntermediateField.mem_top
    exact ratFunc_mem B.toSubfield hC (B.algebraMap_mem (⟨_, hX⟩ : D)) z
  have hsep : IsSeparable D (RatFunc.C a) := by
    have ha_sep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
    refine ha_sep.map.of_dvd (minpoly.dvd D (RatFunc.C a) (p := (minpoly E a).map i) ?_)
    have hmap : (algebraMap D (RatFunc F)).comp i = RatFunc.C.comp (algebraMap E F) := rfl
    have heval := Polynomial.map_aeval_eq_aeval_map hmap (minpoly E a) a
    rw [minpoly.aeval, map_zero] at heval
    exact heval.symm
  let equiv : B ≃ₐ[D] RatFunc F :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  refine ⟨transcendental_C ht.1, ?_, ?_⟩
  · let : FiniteDimensional D B := IntermediateField.adjoin.finiteDimensional hsep.isIntegral
    exact equiv.toLinearEquiv.finiteDimensional
  · let : Algebra.IsSeparable D B := by
      apply (IntermediateField.isSeparable_adjoin_iff_isSeparable D (RatFunc F)).mpr
      simpa using hsep
    exact AlgEquiv.Algebra.isSeparable equiv
end
end K1_14_3R_3_1_3_3
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open MvPolynomial
def previous (i : Fin 5) : Form →+* Form :=
  eval₂Hom C (fun j => MvPolynomial.X j + C (if j = i then -1 else 0))
def backwardDiff (i : Fin 5) : Form →+ Form :=
  AddMonoidHom.id Form - (previous i).toAddMonoidHom
theorem backwardDiff_apply (i : Fin 5) (p : Form) :
    backwardDiff i p = p - previous i p := rfl
theorem previous_eval (i : Fin 5) (p : Form) (t : Grade) :
    eval (fun j => ((t + unitGrade i) j : ℚ)) (previous i p) =
      eval (fun j => (t j : ℚ)) p := by
  let R := eval (fun j => (t j : ℚ))
  let L := (eval (fun j => ((t + unitGrade i) j : ℚ))).comp (previous i)
  have h : L = R := by
    ext j
    · simp [L, R, previous]
    · by_cases hij : i = j
      · subst j
        simp [L, R, previous, unitGrade]
      · simp [L, R, previous, unitGrade, Finsupp.single_apply, hij, Ne.symm hij]
  exact DFunLike.congr_fun h p
theorem eq_sub_previous (i : Fin 5) {f g h : Grade → ℕ} {p q r : Form}
    (hp : Represents p (fun t => f t)) (hq : Represents q (fun t => g t))
    (hr : Represents r (fun t => h t))
    (hex : ∀ t, f (t + unitGrade i) + h t = g (t + unitGrade i)) :
    p = q - previous i r := by
  obtain ⟨N, hN⟩ := hp
  obtain ⟨M, hM⟩ := hq
  obtain ⟨L, hL⟩ := hr
  refine eq_of_grid (N := max (max N M) L + 1) fun u hu => ?_
  have he (j : Fin 5) : unitGrade i j ≤ 1 := by
    simp only [unitGrade, Finsupp.single_apply]
    split <;> omega
  let t : Grade := Finsupp.equivFunOnFinite.symm fun j => u j - unitGrade i j
  have hut : t + unitGrade i = u := by
    ext j
    have h := hu j
    have h' := he j
    change u j - unitGrade i j + unitGrade i j = u j
    omega
  have hprev : eval (fun j => (u j : ℚ)) (previous i r) = eval (fun j => (t j : ℚ)) r := by
    rw [← hut, previous_eval]
  have hNu : ∀ j, N ≤ u j := fun j => by have := hu j; omega
  have hMu : ∀ j, M ≤ u j := fun j => by have := hu j; omega
  have hLt (j : Fin 5) : L ≤ t j := by
    have h := hu j
    have h' := he j
    change L ≤ u j - unitGrade i j
    omega
  rw [map_sub, hprev, hN _ hNu, hM _ hMu, hL _ hLt, eq_sub_iff_add_eq]
  change (f u : ℚ) + (h t : ℚ) = (g u : ℚ)
  exact_mod_cast (hut ▸ hex t)
private theorem previous_erase (i : Fin 5) (a : Grade) (r : ℚ) :
    previous i (monomial (a.erase i) r) = monomial (a.erase i) r := by
  rw [previous, eval₂Hom_monomial, monomial_eq]
  congr 1
  apply Finsupp.prod_congr
  intro j hj
  have hij : j ≠ i := fun h => (Finsupp.mem_support_iff.mp hj) (by simp [h])
  simp [hij]
private theorem shiftedPower (i : Fin 5) (a : Grade) (r : ℚ) :
    previous i (monomial a r) =
      ∑ k ∈ Finset.range (a i + 1),
        monomial (a.erase i + Finsupp.single i k)
          (r * ((-1 : ℚ) ^ (a i - k) * ((a i).choose k : ℚ))) := by
  have hm : monomial a r = MvPolynomial.X i ^ a i * monomial (a.erase i) r := by
    conv_lhs => rw [← Finsupp.erase_add_single i a, add_comm]
    exact monomial_single_add
  rw [hm, map_mul, map_pow, previous_erase]
  have hx : previous i (MvPolynomial.X i) = MvPolynomial.X i + C (-1) := by simp [previous]
  rw [hx, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, ← map_natCast (MvPolynomial.C : ℚ →+* Form) ((a i).choose k)]
  calc
    _ = (C ((-1 : ℚ) ^ (a i - k)) * C ((a i).choose k : ℚ)) *
        (MvPolynomial.X i ^ k * monomial (a.erase i) r) := by ring
    _ = _ := by
      rw [← map_mul, ← monomial_single_add, C_mul_monomial,
        add_comm (Finsupp.single i k) (a.erase i), mul_comm _ r]
private theorem backward_monomial (i : Fin 5) (a : Grade) (r : ℚ) :
    backwardDiff i (monomial a r) =
      ∑ k ∈ Finset.range (a i),
        monomial (a.erase i + Finsupp.single i k)
          (-(r * ((-1 : ℚ) ^ (a i - k) * ((a i).choose k : ℚ)))) := by
  rw [backwardDiff_apply, shiftedPower, Finset.sum_range_succ]
  simp [Finsupp.erase_add_single, ← Finset.sum_neg_distrib]
private theorem erase_degree (i : Fin 5) (a : Grade) :
    (a.erase i).degree + a i = a.degree := by
  simpa using congrArg Finsupp.degree (Finsupp.erase_add_single i a)
theorem backwardDiff_coeff_eq_zero (i : Fin 5) {p : Form} (a : Grade)
    (h : p.totalDegree ≤ a.degree) : (backwardDiff i p).coeff a = 0 := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb' : b.degree ≤ a.degree := (le_totalDegree hb).trans h
  rw [backward_monomial, coeff_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  apply coeff_eq_zero_of_totalDegree_lt
  have hd := erase_degree i b
  have hk' := Finset.mem_range.mp hk
  have hb'' : (b.erase i + Finsupp.single i k).degree < a.degree := by
    rw [map_add, Finsupp.degree_single]
    omega
  exact (totalDegree_monomial_le _ _).trans_lt hb''
theorem backwardDiff_degree_le (i : Fin 5) {p : Form} {d : ℕ}
    (h : p.totalDegree ≤ d + 1) : (backwardDiff i p).totalDegree ≤ d := by
  refine Finset.sup_le fun a ha => ?_
  by_contra! hda
  exact (mem_support_iff.mp ha) (backwardDiff_coeff_eq_zero i a (h.trans hda))
theorem previous_coeff (i : Fin 5) {p : Form} (a : Grade)
    (h : p.totalDegree ≤ a.degree) : (previous i p).coeff a = p.coeff a := by
  have hz := backwardDiff_coeff_eq_zero i a h
  rw [backwardDiff_apply, coeff_sub] at hz
  exact (sub_eq_zero.mp hz).symm
theorem previous_degree_le (i : Fin 5) {p : Form} {d : ℕ}
    (h : p.totalDegree ≤ d) : (previous i p).totalDegree ≤ d := by
  refine Finset.sup_le fun a ha => ?_
  by_contra! hda
  have h' := h.trans hda.le
  exact (mem_support_iff.mp ha)
    ((previous_coeff i a h').trans (coeff_eq_zero_of_totalDegree_lt (h.trans_lt hda)))
private theorem backward_monomial_coeff (i : Fin 5) {a b : Grade}
    (ha : a i = 0) (hb : b.degree ≤ a.degree + 1) (r : ℚ) :
    (backwardDiff i (monomial b r)).coeff a = (monomial b r).coeff (a + unitGrade i) := by
  classical
  rw [backward_monomial, coeff_sum]
  by_cases he : b = a + unitGrade i
  · subst b
    have hv : (a + unitGrade i) i = 1 := by simp [unitGrade, ha]
    have herr : (a + unitGrade i).erase i + Finsupp.single i 0 = a := by
      ext j
      by_cases hj : j = i <;> simp [unitGrade, hj, ha]
    rw [hv, Finset.sum_range_one, herr]
    norm_num
  · rw [coeff_monomial, ite_eq_right he]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [coeff_monomial, ite_eq_right]
    intro heq
    have hk0 : k = 0 := by
      have hp := congrArg (fun t : Grade => t i) heq
      simpa [ha] using hp
    subst k
    have heq' : a = b.erase i := by simpa using heq.symm
    have hd := erase_degree i b
    have hk' := Finset.mem_range.mp hk
    rw [← heq'] at hd
    have hb' : b i = 1 := by omega
    exact he (by rw [heq', unitGrade, ← hb', Finsupp.erase_add_single])
theorem backwardDiff_coeff_squarefree (i : Fin 5) {I : Finset (Fin 5)} (hi : i ∉ I)
    {p : Form} (h : p.totalDegree ≤ I.card + 1) :
    (backwardDiff i p).coeff (squarefree I) = p.coeff (squarefree (insert i I)) := by
  have ha : squarefree I i = 0 := by simp [squarefree_apply, hi]
  rw [squarefree_insert hi, ← p.support_sum_monomial_coeff, map_sum, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  exact backward_monomial_coeff i ha
    (by rw [squarefree_degree]; exact (le_totalDegree hb).trans h) (p.coeff b)
end
end K1_13_6_2_4_1
end
section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
namespace K1_14_2_2_7_3_3_2
noncomputable section
open K1_14_2 K1_14_3R_3_1
open Polynomial
open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
private theorem eval_finrank {K E : Type} [Field K] [Field E] [Algebra K E] (z : E) :
    letI : Algebra (Polynomial K) E := (aeval z : (Polynomial K) →ₐ[K] E).toRingHom.toAlgebra
    Module.finrank (Polynomial K) E = functionDegree K z := by
  classical
  let : Algebra (Polynomial K) E := (aeval z : (Polynomial K) →ₐ[K] E).toRingHom.toAlgebra
  unfold functionDegree
  split_ifs with hz
  · apply Module.finrank_eq_zero_of_not_faithfulSMul
    exact fun hf => (isAlgebraic_iff_not_injective.mp hz)
      ((faithfulSMul_iff_algebraMap_injective (Polynomial K) E).mp hf)
  · let B := IntermediateField.adjoin K ({z} : Set E)
    let U := Algebra.adjoin K ({z} : Set E)
    have ht : Transcendental K z := hz
    let e := Polynomial.algEquivOfTranscendental K z ht
    let : Algebra (Polynomial K) B := ((algebraMap U B).comp e.toRingHom).toAlgebra
    let : IsFractionRing (Polynomial K) B := IsFractionRing.of_ringEquiv_left e.toRingEquiv fun _ => rfl
    let : IsScalarTower (Polynomial K) B E := IsScalarTower.of_algebraMap_eq fun p => by
      change aeval z p = (Polynomial.algEquivOfTranscendental K z ht p : E)
      rw [Polynomial.algEquivOfTranscendental_apply, aeval_subalgebra_coe]
    exact (IsFractionRing.finrank_right_eq (Polynomial K) B E).symm
private def polyToRat (A F : Type) [CommRing A] [Field F] [Algebra A F] :
    (Polynomial A) →+* RatFunc F :=
  (algebraMap (Polynomial F) (RatFunc F)).comp (Polynomial.mapRingHom (algebraMap A F))
@[simp] private theorem polyToRat_C {A F : Type} [CommRing A] [Field F] [Algebra A F] (a : A) :
    polyToRat A F (C a) = RatFunc.C (algebraMap A F a) := by simp [polyToRat]
@[simp] private theorem polyToRat_X (A F : Type) [CommRing A] [Field F] [Algebra A F] :
    polyToRat A F Polynomial.X = RatFunc.X := by simp [polyToRat]
private theorem polyToRat_isFractionRing (A F : Type) [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] :
    letI : Algebra (Polynomial A) (RatFunc F) := (polyToRat A F).toAlgebra
    IsFractionRing (Polynomial A) (RatFunc F) := by
  let : Algebra (Polynomial A) (RatFunc F) := (polyToRat A F).toAlgebra
  let : FaithfulSMul (Polynomial A) (RatFunc F) := (faithfulSMul_iff_algebraMap_injective ..).mpr <|
    (IsFractionRing.injective (Polynomial F) (RatFunc F)).comp
      (Polynomial.map_injective _ (IsFractionRing.injective A F))
  apply IsFractionRing.of_field
  let M : Submonoid (Polynomial A) := A⁰.map Polynomial.C
  let : Algebra (Polynomial A) (Polynomial F) := Polynomial.algebra A F
  let : IsLocalization M (Polynomial F) := Polynomial.isLocalization A⁰ F
  let j := algebraMap (Polynomial F) (RatFunc F)
  intro z
  obtain ⟨r, s, -, hz⟩ := IsFractionRing.div_surjective (Polynomial F) z
  obtain ⟨a, b, d, ha, hb⟩ := IsLocalization.surj₂ M (Polynomial F) r s
  let t := algebraMap (Polynomial A) (Polynomial F) (d : (Polynomial A))
  have ht : j t ≠ 0 := ((IsLocalization.map_units (Polynomial F) d).map j).ne_zero
  have ha' : j r * j t = polyToRat A F a := by
    rw [← map_mul]
    exact congrArg j ha
  have hb' : j s * j t = polyToRat A F b := by
    rw [← map_mul]
    exact congrArg j hb
  change ∃ a b, z = polyToRat A F a / polyToRat A F b
  exact ⟨a, b, by rw [← ha', ← hb', mul_div_mul_right _ _ ht, hz]⟩
private def nested (k : Type) [Field k] : Parameters k ≃+* Polynomial (Polynomial k) :=
  (MvPolynomial.finSuccEquiv k 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv)
@[simp] private theorem nested_C {k : Type} [Field k] (c : k) :
    nested k (MvPolynomial.C c) = C (C c) := by
  simp [nested, MvPolynomial.finSuccEquiv_apply, MvPolynomial.uniqueAlgEquiv_apply]
@[simp] private theorem nested_X0 {k : Type} [Field k] :
    nested k (MvPolynomial.X 0) = Polynomial.X (R := Polynomial k) := by
  change Polynomial.map _ (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
@[simp] private theorem nested_X1 {k : Type} [Field k] :
    nested k (MvPolynomial.X 1) = C (Polynomial.X (R := k)) := by
  let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  change Polynomial.map e.toRingHom
    (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  apply congrArg C
  change MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) (MvPolynomial.X 0) = _
  rw [MvPolynomial.eval₂_X]
private def interceptOuter (k : Type) [Field k] : Parameters k ≃+* Polynomial (Polynomial k) :=
  (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans (nested k)
@[simp] private theorem interceptOuter_C {k : Type} [Field k] (c : k) :
    interceptOuter k (MvPolynomial.C c) = C (C c) := by simp [interceptOuter]
@[simp] private theorem interceptOuter_X0 {k : Type} [Field k] :
    interceptOuter k (MvPolynomial.X 0) = C (Polynomial.X (R := k)) := by simp [interceptOuter]
@[simp] private theorem interceptOuter_X1 {k : Type} [Field k] :
    interceptOuter k (MvPolynomial.X 1) = Polynomial.X (R := Polynomial k) := by simp [interceptOuter]
private theorem pencilAlgebra_polynomial {k F : Type} [Field k] [Field F] [Algebra k F]
    (p : (Polynomial k)) :
    letI := pencilAlgebra k (F := F)
    algebraMap (RatFunc k) (RatFunc F) (algebraMap (Polynomial k) (RatFunc k) p) =
      polyToRat k F p := by
  let : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k
  change RatFunc.mapRingHom _ _ (algebraMap (Polynomial k) (RatFunc k) p) = _
  simp only [polyToRat, RingHom.comp_apply, RatFunc.coe_mapRingHom_eq_coe_map]
  simpa using RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap k F))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k F).injective)) p 1
variable {k : Type} [Field k] (H : Ideal (Ambient k)) [H.IsPrime]
theorem pencil_finrank (g h : Ambient k) :
    parameterRank H g h =
      jetPencilDegree k (toFunction (Ideal.Quotient.mk H g))
        (toFunction (Ideal.Quotient.mk H h)) := by
  let A := CoordinateRing H
  let F := FractionRing A
  let L := RatFunc F
  let R := Parameters k
  let T := Polynomial (Polynomial k)
  let S := (Polynomial (RatFunc k))
  let D := (Polynomial A)
  let J := polyToRat A F
  let aRD : Algebra R D := (parameterEval H g h).toAlgebra
  let : Module R D := aRD.toModule
  let : SMul R D := aRD.toSMul
  let aDL : Algebra D L := J.toAlgebra
  let : SMul D L := aDL.toSMul
  let : IsFractionRing D L := polyToRat_isFractionRing A F
  let aRL : Algebra R L := (J.comp (parameterEval H g h)).toAlgebra
  let : SMul R L := aRL.toSMul
  let : Module R L := aRL.toModule
  let : IsScalarTower R D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Module.finrank R D = _
  rw [IsFractionRing.finrank_left_eq (S := D) R L]
  let : Algebra (RatFunc k) L := pencilAlgebra k
  let z := J (intercept H g h)
  have hz : z = algebraMap F L (toFunction (Ideal.Quotient.mk H g)) +
      RatFunc.X * algebraMap F L (toFunction (Ideal.Quotient.mk H h)) := by
    change J (intercept H g h) = RatFunc.C (algebraMap A F (Ideal.Quotient.mk H g)) +
      RatFunc.X * RatFunc.C (algebraMap A F (Ideal.Quotient.mk H h))
    simp only [J, intercept, map_add, map_mul, polyToRat_C, polyToRat_X]
  rw [jetPencilDegree, ← hz, ← eval_finrank z]
  let aSL : Algebra S L := (aeval z : S →ₐ[RatFunc k] L).toRingHom.toAlgebra
  let : SMul S L := aSL.toSMul
  let aTS : Algebra T S := Polynomial.algebra (Polynomial k) (RatFunc k)
  let : SMul T S := aTS.toSMul
  let aTL : Algebra T L := ((algebraMap S L).comp (algebraMap T S)).toAlgebra
  let : SMul T L := aTL.toSMul
  let : IsScalarTower T S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M : Submonoid T := (Polynomial k)⁰.map Polynomial.C
  let : IsLocalization M S := Polynomial.isLocalization (Polynomial k)⁰ (RatFunc k)
  have hm : M ≤ T⁰ := map_le_nonZeroDivisors_of_injective Polynomial.C Polynomial.C_injective le_rfl
  rw [IsLocalization.finrank_eq S M hm]
  apply Algebra.finrank_eq_of_equiv_equiv (interceptOuter k) (RingEquiv.refl L)
  apply MvPolynomial.ringHom_ext
  · intro c
    change aeval z ((interceptOuter k (MvPolynomial.C c)).map (algebraMap (Polynomial k) (RatFunc k))) =
      J (parameterEval H g h (MvPolynomial.C c))
    simp only [interceptOuter_C, map_C, aeval_C, pencilAlgebra_polynomial,
      parameterEval_C, J, polyToRat_C]
    exact congrArg (RatFunc.C (K := F)) (IsScalarTower.algebraMap_apply k A F c)
  · intro i
    fin_cases i
    · change aeval z ((interceptOuter k (MvPolynomial.X 0)).map
          (algebraMap (Polynomial k) (RatFunc k))) = J (parameterEval H g h (MvPolynomial.X 0))
      simp only [interceptOuter_X0, map_C, aeval_C, pencilAlgebra_polynomial,
        parameterEval_X0, J, polyToRat_X]
    · change aeval z ((interceptOuter k (MvPolynomial.X 1)).map
          (algebraMap (Polynomial k) (RatFunc k))) = J (parameterEval H g h (MvPolynomial.X 1))
      simp [z]
theorem vertical_finrank (g : Ambient k) :
    parameterRank H g 0 =
      functionDegree k (toFunction (Ideal.Quotient.mk H g)) := by
  let A := CoordinateRing H
  let F := FractionRing A
  let L := RatFunc F
  let R := Parameters k
  let T := Polynomial (Polynomial k)
  let D := (Polynomial A)
  let P := (Polynomial F)
  let J := polyToRat A F
  let aRD : Algebra R D := (parameterEval H g 0).toAlgebra
  let : Module R D := aRD.toModule
  let : SMul R D := aRD.toSMul
  let aDL : Algebra D L := J.toAlgebra
  let : SMul D L := aDL.toSMul
  let : IsFractionRing D L := polyToRat_isFractionRing A F
  let aRL : Algebra R L := (J.comp (parameterEval H g 0)).toAlgebra
  let : SMul R L := aRL.toSMul
  let : Module R L := aRL.toModule
  let : IsScalarTower R D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let v := toFunction (Ideal.Quotient.mk H g)
  let : Algebra (Polynomial k) F := (aeval v : (Polynomial k) →ₐ[k] F).toRingHom.toAlgebra
  let aTP : Algebra T P := Polynomial.algebra (Polynomial k) F
  let : Module T P := aTP.toModule
  let : SMul T P := aTP.toSMul
  let aTL : Algebra T L := ((algebraMap P L).comp (algebraMap T P)).toAlgebra
  let : SMul T L := aTL.toSMul
  let : IsScalarTower T P L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Module.finrank R D = _
  rw [IsFractionRing.finrank_left_eq (S := D) R L, ← eval_finrank v]
  calc
    Module.finrank R L = Module.finrank T L := by
      apply Algebra.finrank_eq_of_equiv_equiv (nested k) (RingEquiv.refl L)
      apply MvPolynomial.ringHom_ext
      · intro c
        change algebraMap P L ((nested k (MvPolynomial.C c)).map (algebraMap (Polynomial k) F)) =
          J (parameterEval H g 0 (MvPolynomial.C c))
        simp [RingHom.algebraMap_toAlgebra, J, polyToRat]
        exact congrArg (RatFunc.C (K := F)) (IsScalarTower.algebraMap_apply k A F c)
      · intro i
        fin_cases i
        · change algebraMap P L ((nested k (MvPolynomial.X 0)).map (algebraMap (Polynomial k) F)) =
            J (parameterEval H g 0 (MvPolynomial.X 0))
          simp [J, polyToRat]
          rfl
        · change algebraMap P L ((nested k (MvPolynomial.X 1)).map (algebraMap (Polynomial k) F)) =
            J (parameterEval H g 0 (MvPolynomial.X 1))
          simp [RingHom.algebraMap_toAlgebra, J, polyToRat, intercept, v, toFunction]
          rfl
    _ = Module.finrank T P := (IsFractionRing.finrank_left_eq (S := P) T L).symm
    _ = Module.finrank (Polynomial k) F := congrArg Cardinal.toNat (rank_polynomial_polynomial (Polynomial k) F)
end
end K1_14_2_2_7_3_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_7_3_3_2
noncomputable section
open K1_14_2_2_7_3 K1_14_2_2_7_3_3
theorem proof : K1_14_2_2_7_3_3.c2 := by
  intro k _ H _ _ _ _
  constructor
  · have hi : fibreIdeal H (MvPolynomial.X 0) (MvPolynomial.X 1) =
        H.map (genericBase k) ⊔ Ideal.span
          {MvPolynomial.X 0 + MvPolynomial.C (planeScalar k 0) * MvPolynomial.X 1 -
            MvPolynomial.C (planeScalar k 1)} := by
      simp only [fibreIdeal, fibreEquation, MvPolynomial.map_X]
    have h := (fibre_finrank H (MvPolynomial.X 0) (MvPolynomial.X 1)).trans
      (pencil_finrank H (MvPolynomial.X 0) (MvPolynomial.X 1))
    rw [hi] at h
    exact h
  · have hi : fibreIdeal H (MvPolynomial.X 3) 0 =
        H.map (genericBase k) ⊔ Ideal.span
          {MvPolynomial.X 3 - MvPolynomial.C (planeScalar k 1)} := by
      simp only [fibreIdeal, fibreEquation, MvPolynomial.map_X, map_zero, mul_zero, add_zero]
    have h := (fibre_finrank H (MvPolynomial.X 3) 0).trans (vertical_finrank H (MvPolynomial.X 3))
    rw [hi] at h
    exact h
end
end K1_14_2_2_7_3_3_2
end
section
namespace K1_14_2_5
noncomputable section
open K1 K1_13 K1_14 K1_14_2 Polynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private def odeView : MvPolynomial (Fin 2) FX ≃ₐ[FX] ODE :=
  (firstView FX).trans (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv FX (Fin 1)))
private theorem odeView_coeff (q : MvPolynomial (Fin 2) FX) (m : Fin 2 →₀ ℕ) :
    (((odeView q).coeff (m 1)).coeff (m 0)) = q.coeff m := by
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom
    (firstView FX q)).coeff (m 1)).coeff (m 0) = _
  rw [Polynomial.coeff_map]
  change (MvPolynomial.uniqueAlgEquiv FX (Fin 1) ((firstView FX q).coeff (m 1))).coeff
    (m 0) = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, firstView,
    AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_coeff_coeff]
  have hm : (Finsupp.single (default : Fin 1) (m 0)).optionElim (m 1) =
      m.mapDomain finSuccEquivLast := by
    ext o
    cases o with
    | none =>
      rw [Finsupp.optionElim_apply_none,
        ← show finSuccEquivLast (1 : Fin 2) = none from finSuccEquivLast_last,
        Finsupp.mapDomain_apply_of_injective finSuccEquivLast.injective]
    | some i =>
      have hi : i = default := Subsingleton.elim _ _
      subst i
      rw [Finsupp.optionElim_apply_some, Finsupp.single_eq_same,
        ← finSuccEquivLast_castSucc (default : Fin 1),
        Finsupp.mapDomain_apply_of_injective finSuccEquivLast.injective]
      rfl
  rw [hm, MvPolynomial.coeff_rename_mapDomain _ finSuccEquivLast.injective]
private theorem odeView_eval (q : MvPolynomial (Fin 2) FX) (S : (Polynomial K)) :
    fixedAt (odeView q) S = MvPolynomial.eval ![atX S, atX S.derivative] q := by
  have h := MvPolynomial.optionEquivLeft_elim_eval FX (Fin 1) (fun _ : Fin 1 => atX S) (atX S.derivative)
    (MvPolynomial.rename finSuccEquivLast q)
  rw [MvPolynomial.eval_rename] at h
  have hvec : (fun o : Option (Fin 1) => o.elim (atX S.derivative) (fun _ => atX S)) ∘
      finSuccEquivLast = ![atX S, atX S.derivative] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at h
  rw [fixedAt, Polynomial.eval₂_eq_eval_map]
  change ((Polynomial.map (evalRingHom (atX S))
    (Polynomial.map (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom (firstView FX q))).eval
      (atX S.derivative)) = _
  have hcomp : (evalRingHom (atX S)).comp
      (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 => atX S) := by
    apply RingHom.ext
    intro f
    change (MvPolynomial.uniqueAlgEquiv FX (Fin 1) f).eval (atX S) =
      MvPolynomial.eval (fun _ : Fin 1 => atX S) f
    simpa only [Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
      (MvPolynomial.eval₂_const_uniqueAlgEquiv (f := f) (φ := RingHom.id FX) (a := atX S))
  rw [Polynomial.map_map, hcomp]
  exact h.symm
private theorem eval_lift (q : Row 2) (S : (Polynomial K)) :
    MvPolynomial.eval ![atX S, atX S.derivative] (MvPolynomial.map
      (algebraMap (Polynomial Geom) FX) q) = algebraMap (Polynomial Geom) FX (atJet q (extend S)) := by
  have h : ![atX S, atX S.derivative] = algebraMap (Polynomial Geom) FX ∘ jet (extend S) := by
    funext i
    fin_cases i
    · simp [atX, liftPoly, jet]
    · simp [atX, liftPoly, jet, Polynomial.derivative_map]
  rw [h, atJet, MvPolynomial.map_eval]
theorem clear_equation (G : ODE) {B J : ℕ} (hG : G ≠ 0) (hJ : G.natDegree ≤ J)
    (hB : ∀ j i, (G.coeff j).coeff i ≠ 0 → i+j ≤ B) :
    ∃ q : Row 2, q ≠ 0 ∧ q.totalDegree ≤ B ∧ q.degreeOf 1 ≤ J ∧
      ∀ S : (Polynomial K), fixedAt G S = 0 → atJet q (extend S) = 0 := by
  classical
  let f := odeView.symm G
  let D := ((Polynomial Geom)⁰).map (MvPolynomial.C (σ := Fin 2))
  obtain ⟨⟨q, d⟩, he⟩ := IsLocalization.surj D f
  obtain ⟨a, ha, hd⟩ := d.property
  have hmap : f * MvPolynomial.C (algebraMap (Polynomial Geom) FX a) =
      MvPolynomial.map (algebraMap (Polynomial Geom) FX) q := by
    change f * MvPolynomial.map (algebraMap (Polynomial Geom) FX) (d : Row 2) =
      MvPolynomial.map (algebraMap (Polynomial Geom) FX) q at he
    rwa [← hd, MvPolynomial.map_C] at he
  have hinj : Function.Injective (algebraMap (Polynomial Geom) FX) := IsFractionRing.injective _ _
  have hne : f ≠ 0 := (map_ne_zero_iff _ odeView.symm.injective).mpr hG
  have haq : algebraMap (Polynomial Geom) FX a ≠ 0 := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero ha)
  have hq : q ≠ 0 := by
    intro hz
    exact mul_ne_zero hne ((map_ne_zero_iff _ (MvPolynomial.C_injective (Fin 2) FX)).mpr haq)
      (by simpa only [hz, map_zero] using hmap)
  have hc (m : Fin 2 →₀ ℕ) (hm : m ∈ q.support) : (G.coeff (m 1)).coeff (m 0) ≠ 0 := by
    have hh := congrArg (fun z : MvPolynomial (Fin 2) FX => z.coeff m) hmap
    rw [mul_comm f, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, ← odeView_coeff,
      show odeView f = G from odeView.apply_symm_apply G] at hh
    intro hz
    exact (map_ne_zero_iff _ hinj).mpr (MvPolynomial.mem_support_iff.mp hm)
      (by simpa only [hz, mul_zero] using hh.symm)
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro m hm
    change m.sum (fun _ n => n) ≤ B
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    exact hB _ _ (hc m hm)
  · rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le
    intro m hm
    refine le_trans ?_ hJ
    by_contra! hgt
    exact hc m hm (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_zero])
  · intro S hS
    have h := congrArg (MvPolynomial.eval ![atX S, atX S.derivative]) hmap
    rw [eval_lift, map_mul, ← odeView_eval, show odeView f = G from odeView.apply_symm_apply G,
      hS, zero_mul] at h
    exact hinj (h.symm.trans (map_zero _).symm)
end
end K1_14_2_5
end
section
namespace K1_14_2_1_2
noncomputable section
open K1_14 K1_14_2_1 Polynomial Finset
open scoped BigOperators
theorem seed_finrank (U : ℕ) :
    Module.finrank FX (MvPolynomial.restrictTotalDegree (Fin 2) FX U) = triangle U := by
  rw [MvPolynomial.restrictTotalDegree,
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport FX _),
    Nat.card_coe_set_eq]
  change {e : Fin 2 →₀ ℕ | e.degree ≤ U}.ncard = triangle U
  rw [Finsupp.ncard_setOf_degree_le]
  simp [triangle, Nat.choose_two_right, Nat.mul_comm (U + 2)]
end
end K1_14_2_1_2
end
end Merged_Fast073
section Merged_Fast075
set_option autoImplicit true
section
namespace K1_14_2_2_7_3_3_1_4
theorem proof : K1_14_2_2_7_3_3_1.c4 :=
  K1_14_3R_3_1_3_5.proof
end K1_14_2_2_7_3_3_1_4
end
section
namespace K1_14_2_2_7_2_3
theorem proof : K1_14_2_2_7_2.c3 :=
  of_place_laws K1_14_3R_3_1_3_1.proof K1_14_3R_3_1_3_2.proof
    K1_14_3R_3_1_3_3.proof K1_14_3R_3_1_3_4.proof K1_14_3R_3_1_3_5.proof
end K1_14_2_2_7_2_3
end
end Merged_Fast075
end

/- The Hilbert function of the section is independent of the pole count. -/
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open K1_13_6 MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem standard_piece_rank {σ : Type} (s : σ → Fin 5) (m : MonomialOrder σ)
    (J : Ideal (MvPolynomial σ GeoField)) (hJ : J.IsHomogeneous (piece s)) (t : Grade) :
    gradedHilbert s J t =
      {a ∈ m.standardExponents J | Finsupp.weight (slotWeight s) a = t}.ncard := by
  let A := {a ∈ m.standardExponents J | Finsupp.weight (slotWeight s) a = t}
  let S := restrictSupport GeoField A
  let T := (piece s t).map (Ideal.Quotient.mkₐ GeoField J).toLinearMap
  let L : S →ₗ[GeoField] T :=
    ((Ideal.Quotient.mkₐ GeoField J).toLinearMap.domRestrict S).codRestrict T fun z =>
      ⟨z.val, fun _ he => (z.property (mem_support_iff.mpr he)).2, rfl⟩
  have hinj : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    apply m.eq_of_mem_standardSpace_of_sub_mem
    · exact fun _ ha => (x.property ha).1
    · exact fun _ ha => (y.property ha).1
    · exact Ideal.Quotient.eq.mp (congrArg Subtype.val h)
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨b, hb, hby⟩ := y.property
    obtain ⟨q, hq, hbq, _⟩ := m.exists_mem_standardSpace_sub_mem J b
    let r := weightedHomogeneousComponent (slotWeight s) t q
    have hr : r ∈ S := by
      intro a ha
      have hw : r.IsWeightedHomogeneous (slotWeight s) t :=
        weightedHomogeneousComponent_isWeightedHomogeneous t q
      refine ⟨hq ?_, hw (mem_support_iff.mp ha)⟩
      change a ∈ (weightedHomogeneousComponent (slotWeight s) t q).support at ha
      rw [support_weightedHomogeneousComponent] at ha
      exact (Finset.mem_filter.mp ha).1
    have hbr : b - r ∈ J := by
      have hc := weightedHomogeneousComponent_mem_of_mem _ _ hJ hbq t
      rwa [map_sub, weightedHomogeneousComponent_eq_self (show
        b.IsWeightedHomogeneous (slotWeight s) t from hb)] at hc
    exact ⟨⟨r, hr⟩, Subtype.ext ((Ideal.Quotient.eq.mpr hbr).symm.trans hby)⟩
  let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  change Module.finrank GeoField T = A.ncard
  rw [← e.finrank_eq, Module.finrank_eq_nat_card_basis (basisRestrictSupport GeoField A),
    Nat.card_coe_set_eq]
theorem forms_of_counts
    (hc : ∀ (σ : Type) [Finite σ] (s : σ → Fin 5) (A C : Finset (σ →₀ ℕ)),
      outside C ⊆ outside A → ∃ p q : Form,
        Represents p (fun t => sliceCount s A t) ∧
        Represents q (fun t => sliceCount s C t) ∧ TopNonnegative (p - q))
    (σ : Type) [Finite σ] (s : σ → Fin 5) (J K : Ideal (MvPolynomial σ GeoField))
    (hJ : J.IsHomogeneous (piece s)) (hK : K.IsHomogeneous (piece s)) (hJK : J ≤ K) :
    ∃ p q : Form, Represents p (fun t => gradedHilbert s J t) ∧
      Represents q (fun t => gradedHilbert s K t) ∧ TopNonnegative (p - q) := by
  let _ := Fintype.ofFinite σ
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m : MonomialOrder σ := MonomialOrder.degLex
  obtain ⟨A, hA⟩ := m.exists_finset_standardExponents_iff J
  obtain ⟨C, hC⟩ := m.exists_finset_standardExponents_iff K
  have hJA : m.standardExponents J = outside A := Set.ext hA
  have hKC : m.standardExponents K = outside C := Set.ext hC
  have hsub : outside C ⊆ outside A := by
    rw [← hJA, ← hKC]
    intro a ha p hp
    exact ha p (hJK hp)
  obtain ⟨p, q, hp, hq, hpq⟩ := hc σ s A C hsub
  have hilbertJ (t : Grade) : gradedHilbert s J t = sliceCount s A t := by
    rw [standard_piece_rank s m J hJ t, hJA]
    rfl
  have hilbertK (t : Grade) : gradedHilbert s K t = sliceCount s C t := by
    rw [standard_piece_rank s m K hK t, hKC]
    rfl
  exact ⟨p, q, by simpa only [hilbertJ] using hp, by simpa only [hilbertK] using hq, hpq⟩
end
end K1_13_6_2_4_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1 MvPolynomial
open scoped BigOperators
private theorem degree_add_eq_max {p q : Form} (hp : TopNonnegative p)
    (hq : TopNonnegative q) : (p + q).totalDegree = max p.totalDegree q.totalDegree := by
  classical
  rcases lt_trichotomy p.totalDegree q.totalDegree with h | h | h
  · rw [totalDegree_add_eq_right_of_totalDegree_lt h, max_eq_right h.le]
  · rw [← h, max_self]
    refine le_antisymm ((totalDegree_add p q).trans_eq (by rw [← h, max_self])) ?_
    by_cases he : p = 0
    · simp [he]
    obtain ⟨a, ha, hd⟩ := p.support.exists_mem_eq_sup (by simpa using he)
      (fun m : Grade => m.degree)
    change p.totalDegree = a.degree at hd
    have hpa : 0 < p.coeff a :=
      lt_of_le_of_ne (hp a hd.le) (Ne.symm (mem_support_iff.mp ha))
    have hqa := hq a (h.symm.trans_le hd.le)
    have hsum : a ∈ (p + q).support := mem_support_iff.mpr (by
      change p.coeff a + q.coeff a ≠ 0
      exact (add_pos_of_pos_of_nonneg hpa hqa).ne')
    exact hd.le.trans (le_totalDegree hsum)
  · rw [totalDegree_add_eq_left_of_totalDegree_lt h, max_eq_left h.le]
private theorem top_add {p q : Form} (hp : TopNonnegative p) (hq : TopNonnegative q) :
    TopNonnegative (p + q) := by
  intro a ha
  rw [degree_add_eq_max hp hq] at ha
  change 0 ≤ p.coeff a + q.coeff a
  exact add_nonneg (hp a ((le_max_left _ _).trans ha)) (hq a ((le_max_right _ _).trans ha))
theorem top_sum {ι : Type} (S : Finset ι) (f : ι → Form)
    (h : ∀ i ∈ S, TopNonnegative (f i)) : TopNonnegative (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [TopNonnegative]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact top_add (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private theorem top_mul {p q : Form} (hp : TopNonnegative p) (hq : TopNonnegative q) :
    TopNonnegative (p * q) := by
  classical
  by_cases hpn : p = 0
  · simp [hpn, TopNonnegative]
  by_cases hqn : q = 0
  · simp [hqn, TopNonnegative]
  intro a ha
  rw [totalDegree_mul_of_isDomain hpn hqn] at ha
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro bc hbc
  have hd := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hbc)
  rw [map_add] at hd
  by_cases hb : p.totalDegree < bc.1.degree
  · rw [coeff_eq_zero_of_totalDegree_lt hb, zero_mul]
  by_cases hc : q.totalDegree < bc.2.degree
  · rw [coeff_eq_zero_of_totalDegree_lt hc, mul_zero]
  exact mul_nonneg (hp _ (by omega)) (hq _ (by omega))
private theorem top_C {r : ℚ} (hr : 0 ≤ r) : TopNonnegative (C r : Form) := by
  intro a _
  rw [coeff_C]
  split <;> simp_all
private theorem top_prod {ι : Type} (S : Finset ι) (f : ι → Form)
    (h : ∀ i ∈ S, TopNonnegative (f i)) : TopNonnegative (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (top_C (r := 1) zero_le_one)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact top_mul (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private theorem top_linear (j : Fin 5) (r : ℚ) : TopNonnegative (MvPolynomial.X j + C r : Form) := by
  classical
  intro a ha
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by simp), totalDegree_X] at ha
  have hr : (C r : Form).totalDegree < a.degree := by
    simpa only [totalDegree_C] using Nat.lt_of_succ_le ha
  change 0 ≤ (MvPolynomial.X j : Form).coeff a + (C r : Form).coeff a
  rw [coeff_eq_zero_of_totalDegree_lt hr, add_zero, coeff_X]
  split <;> simp
noncomputable def slotForm (j : Fin 5) (d k : ℕ) : Form :=
  C ((d.factorial : ℚ)⁻¹) *
    ∏ r ∈ Finset.range d, (MvPolynomial.X j + C ((r : ℚ) + 1 - (k : ℚ)))
theorem slotForm_top (j : Fin 5) (d k : ℕ) : TopNonnegative (slotForm j d k) := by
  exact top_mul (top_C (by positivity))
    (top_prod _ _ fun r _ => top_linear j _)
private theorem asc_eval (d : ℕ) (z : ℚ) :
    (ascPochhammer ℚ d).eval z = ∏ r ∈ Finset.range d, (z + (r : ℚ)) := by
  induction d with
  | zero => simp [ascPochhammer_zero]
  | succ d ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]
theorem slotForm_eval (j : Fin 5) (d k : ℕ) (t : Grade) (h : k ≤ t j + d) :
    eval (fun i => (t i : ℚ)) (slotForm j d k) = ((t j + d - k).choose d : ℚ) := by
  rw [← Polynomial.preHilbertPoly_eq_choose_add_sub ℚ d h]
  simp only [slotForm, map_mul, eval_C, map_prod, map_add, eval_X, Polynomial.preHilbertPoly,
    Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, asc_eval]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by ring
theorem top_product (f : Fin 5 → Form) (h : ∀ i, TopNonnegative (f i)) :
    TopNonnegative (∏ i, f i) :=
  top_prod _ _ fun i _ => h i
end K1_13_6_2_4_1_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1
open scoped BigOperators
abbrev Cell {σ : Type} (b : σ →₀ ℕ) := (x : σ) → Fin (b x + 1)
def clip {σ : Type} (b a : σ →₀ ℕ) : Cell b :=
  fun x => ⟨min (a x) (b x), Nat.lt_succ_of_le (min_le_right _ _)⟩
noncomputable def base {σ : Type} [Finite σ] {b : σ →₀ ℕ} (u : Cell b) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => (u x).val
@[simp] theorem base_apply {σ : Type} [Finite σ] {b : σ →₀ ℕ} (u : Cell b) (x : σ) :
    base u x = (u x).val := rfl
private theorem outside_clip {σ : Type} [Finite σ] {b : σ →₀ ℕ}
    {A : Finset (σ →₀ ℕ)} (hA : ∀ d ∈ A, d ≤ b) (a : σ →₀ ℕ) :
    base (clip b a) ∈ outside A ↔ a ∈ outside A := by
  change (∀ d ∈ A, ¬ d ≤ base (clip b a)) ↔ (∀ d ∈ A, ¬ d ≤ a)
  have hd (d : σ →₀ ℕ) (hm : d ∈ A) : d ≤ base (clip b a) ↔ d ≤ a := by
    constructor
    · intro h x
      exact (h x).trans (min_le_left _ _)
    · intro h x
      exact le_min (h x) (hA d hm x)
  exact ⟨fun h d hm hle => h d hm ((hd d hm).mpr hle),
    fun h d hm hle => h d hm ((hd d hm).mp hle)⟩
theorem weight_apply_slot {σ : Type} [Fintype σ] (s : σ → Fin 5) (a : σ →₀ ℕ)
    (j : Fin 5) : Finsupp.weight (slotWeight s) a j =
      ∑ x ∈ Finset.univ.filter (fun x => s x = j), a x := by
  rw [Finsupp.weight_eq_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : s x = j
  · simp [slotWeight, unitGrade, h]
  · simp [slotWeight, unitGrade, h, Ne.symm h]
private theorem finite_weight_fiber {σ : Type} [Fintype σ] (s : σ → Fin 5) (t : Grade) :
    {a : σ →₀ ℕ | Finsupp.weight (slotWeight s) a = t}.Finite := by
  classical
  apply (Finsupp.finite_of_degree_le (σ := σ) (∑ x : σ, t (s x))).subset
  intro a ha
  change Finsupp.weight (slotWeight s) a = t at ha
  rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← ha, weight_apply_slot]
  exact Finset.single_le_sum (f := fun v => a v) (fun _ _ => Nat.zero_le _)
    (by simp)
def cellSlice {σ : Type} (s : σ → Fin 5) {b : σ →₀ ℕ} (u : Cell b)
    (t : Grade) : Set (σ →₀ ℕ) :=
  {a | clip b a = u ∧ Finsupp.weight (slotWeight s) a = t}
noncomputable def cells {σ : Type} [Fintype σ] {b : σ →₀ ℕ}
    (A : Finset (σ →₀ ℕ)) : Finset (Cell b) := by
  classical
  exact Finset.univ.filter fun u => base u ∈ outside A
theorem cells_mono {σ : Type} [Fintype σ] {b : σ →₀ ℕ} {A C : Finset (σ →₀ ℕ)}
    (h : outside C ⊆ outside A) : cells (b := b) C ⊆ cells A := by
  classical
  intro u hu
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact h hu
theorem sliceCount_eq_sum {σ : Type} [Fintype σ] (s : σ → Fin 5)
    (b : σ →₀ ℕ) (A : Finset (σ →₀ ℕ)) (hA : ∀ d ∈ A, d ≤ b) (t : Grade) :
    sliceCount s A t = ∑ u ∈ cells (b := b) A, (cellSlice s u t).ncard := by
  classical
  let S := cells (b := b) A
  have heq : {a ∈ outside A | Finsupp.weight (slotWeight s) a = t} =
      ⋃ u ∈ (S : Set (Cell b)), cellSlice s u t := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, cellSlice]
    constructor
    · rintro ⟨ha, ht⟩
      exact ⟨clip b a, by simpa [S, cells] using (outside_clip hA a).mpr ha, rfl, ht⟩
    · rintro ⟨u, hu, rfl, ht⟩
      exact ⟨(outside_clip hA a).mp (by simpa [S, cells] using hu), ht⟩
  have hf (u : Cell b) : (cellSlice s u t).Finite :=
    (finite_weight_fiber s t).subset fun _ ha => ha.2
  have hd : (S : Set (Cell b)).PairwiseDisjoint (fun u => cellSlice s u t) := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr fun _ ha hb => huv (ha.1.symm.trans hb.1)
  rw [sliceCount, heq,
    (Finset.finite_toSet S).ncard_biUnion (fun u _ => hf u) hd,
    finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet S)]
  have hS : (Finset.finite_toSet S).toFinset = S := by
    ext u
    rw [Set.Finite.mem_toFinset, Finset.mem_coe]
  rw [hS]
end K1_13_6_2_4_1_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1 MvPolynomial
open scoped BigOperators
section
variable {σ : Type} [Fintype σ] {b : σ →₀ ℕ}
private theorem clip_eq_iff (u : Cell b) (a : σ →₀ ℕ) :
    clip b a = u ↔ base u ≤ a ∧ ∀ x, (u x).val < b x → a x = base u x := by
  constructor
  · intro h
    have hx (x : σ) : min (a x) (b x) = (u x).val :=
      congrArg (fun v : Cell b => (v x).val) h
    refine ⟨fun x => (hx x).symm.le.trans (min_le_left _ _), fun x hlt => ?_⟩
    have hm := hx x
    change a x = (u x).val
    rw [min_def] at hm
    split at hm <;> omega
  · rintro ⟨hle, hfix⟩
    funext x
    apply Fin.ext
    change min (a x) (b x) = (u x).val
    have hcap := Nat.le_of_lt_succ (u x).isLt
    by_cases hlt : (u x).val < b x
    · have hfixx : a x = (u x).val := hfix x hlt
      rw [hfixx, min_eq_left hcap]
    · have he : (u x).val = b x := by omega
      have hlex : (u x).val ≤ a x := hle x
      rw [he, min_eq_right (he ▸ hlex)]
private def free (s : σ → Fin 5) (u : Cell b) (j : Fin 5) : Finset σ :=
  Finset.univ.filter fun x => s x = j ∧ (u x).val = b x
private theorem mem_free {s : σ → Fin 5} {u : Cell b} {j : Fin 5} {x : σ} :
    x ∈ free s u j ↔ s x = j ∧ (u x).val = b x := by
  simp [free]
private noncomputable def offset (s : σ → Fin 5) (u : Cell b) : Grade :=
  Finsupp.weight (slotWeight s) (base u)
omit [Fintype σ] in
private theorem zero_off {S : Finset σ} {r : σ →₀ ℕ} (hs : r.support ⊆ S)
    {x : σ} (hx : x ∉ S) : r x = 0 :=
  Finsupp.notMem_support_iff.mp (fun hm => hx (hs hm))
private abbrev Choices [DecidableEq σ] (s : σ → Fin 5) (u : Cell b) (t : Grade) :=
  ∀ j : Fin 5, (free s u j).finsuppAntidiag (t j - offset s u j)
private noncomputable def toChoices [DecidableEq σ] (s : σ → Fin 5) (u : Cell b)
    (t : Grade) (a : cellSlice s u t) : Choices s u t := by
  let r := a.val - base u
  have hc := (clip_eq_iff u a.val).mp a.prop.1
  have hrt : r + base u = a.val := tsub_add_cancel_of_le hc.1
  have hw := congrArg (fun e : σ →₀ ℕ => Finsupp.weight (slotWeight s) e) hrt
  rw [map_add, a.prop.2] at hw
  intro j
  refine ⟨r.filter (fun x => s x = j), Finset.mem_finsuppAntidiag.mpr ⟨?_, ?_⟩⟩
  · have h := congrArg (fun g : Grade => g j) hw
    change Finsupp.weight (slotWeight s) r j + offset s u j = t j at h
    have hrj : Finsupp.weight (slotWeight s) r j = t j - offset s u j := by omega
    rw [← hrj, weight_apply_slot]
    calc
      _ = ∑ x ∈ free s u j, r x := by
        exact Finset.sum_congr rfl fun x hx =>
          Finsupp.filter_apply_pos _ _ (mem_free.mp hx).1
      _ = _ := Finset.sum_subset
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_free.mp hx).1⟩)
        (fun x hx hn => by
          have he : (u x).val ≠ b x := fun he =>
            hn (mem_free.mpr ⟨(Finset.mem_filter.mp hx).2, he⟩)
          have hlt : (u x).val < b x :=
            lt_of_le_of_ne (Nat.le_of_lt_succ (u x).isLt) he
          change (a.val - base u) x = 0
          rw [Finsupp.tsub_apply, hc.2 x hlt, tsub_self])
  · intro x hx
    rw [Finsupp.support_filter, Finset.mem_filter] at hx
    refine mem_free.mpr ⟨hx.2, ?_⟩
    by_contra he
    have hlt : (u x).val < b x := lt_of_le_of_ne (Nat.le_of_lt_succ (u x).isLt) he
    exact (Finsupp.mem_support_iff.mp hx.1) (by
      change (a.val - base u) x = 0
      rw [Finsupp.tsub_apply, hc.2 x hlt, tsub_self])
private noncomputable def fromChoices [DecidableEq σ] (s : σ → Fin 5) (u : Cell b)
    (t : Grade) (ht : ∀ j, offset s u j ≤ t j) (v : Choices s u t) : cellSlice s u t := by
  let r : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun x => (v (s x)).val x)
  have hv (j : Fin 5) := Finset.mem_finsuppAntidiag.mp (v j).prop
  refine ⟨base u + r, (clip_eq_iff u _).mpr ⟨le_add_right le_rfl, ?_⟩, ?_⟩
  · intro x hx
    have hr : r x = 0 := zero_off (hv (s x)).2 (fun h => hx.ne (mem_free.mp h).2)
    simp [hr]
  · rw [map_add]
    ext j
    change offset s u j + Finsupp.weight (slotWeight s) r j = t j
    rw [weight_apply_slot]
    have hs : (∑ x ∈ Finset.univ.filter (fun x => s x = j), r x) =
        ∑ x ∈ free s u j, (v j).val x := by
      calc
        _ = ∑ x ∈ Finset.univ.filter (fun x => s x = j), (v j).val x := by
          apply Finset.sum_congr rfl
          intro x hx
          change (v (s x)).val x = (v j).val x
          rw [(Finset.mem_filter.mp hx).2]
        _ = _ := (Finset.sum_subset
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_free.mp hx).1⟩)
          (fun _ _ h => zero_off (hv j).2 h)).symm
    rw [hs, (hv j).1]
    exact Nat.add_sub_of_le (ht j)
private noncomputable def cellEquiv [DecidableEq σ] (s : σ → Fin 5) (u : Cell b)
    (t : Grade) (ht : ∀ j, offset s u j ≤ t j) : cellSlice s u t ≃ Choices s u t where
  toFun := toChoices s u t
  invFun := fromChoices s u t ht
  left_inv a := by
    apply Subtype.ext
    ext x
    change base u x + (toChoices s u t a (s x)).val x = a.val x
    change base u x + ((a.val - base u).filter fun y => s y = s x) x = a.val x
    rw [Finsupp.filter_apply, ite_eq_left (rfl : s x = s x), Finsupp.tsub_apply]
    exact Nat.add_sub_of_le ((clip_eq_iff u a.val).mp a.prop.1 |>.1 x)
  right_inv v := by
    funext j
    apply Subtype.ext
    ext x
    let r : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun y => (v (s y)).val y)
    change ((base u + r - base u).filter fun y => s y = j) x = (v j).val x
    rw [add_comm (base u) r, add_tsub_cancel_right, Finsupp.filter_apply]
    split
    · rename_i hx
      change (v (s x)).val x = (v j).val x
      rw [hx]
    · rename_i hx
      exact (zero_off (Finset.mem_finsuppAntidiag.mp (v j).prop).2
        (fun h => hx (mem_free.mp h).1)).symm
private theorem cellSlice_ncard (s : σ → Fin 5) (u : Cell b) (t : Grade)
    (ht : ∀ j, offset s u j ≤ t j) :
    (cellSlice s u t).ncard = ∏ j, (free s u j).card.multichoose (t j - offset s u j) := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (cellEquiv s u t ht),
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose]
noncomputable def cellForm (s : σ → Fin 5) (u : Cell b) : Form :=
  ∏ j : Fin 5, if (free s u j).card = 0 then 0
    else slotForm j ((free s u j).card - 1) (offset s u j)
theorem cellForm_top (s : σ → Fin 5) (u : Cell b) : TopNonnegative (cellForm s u) := by
  apply top_product
  intro j
  split
  · simp [TopNonnegative]
  · exact slotForm_top _ _ _
private theorem offset_le (s : σ → Fin 5) (u : Cell b) (j : Fin 5) :
    offset s u j ≤ b.degree := by
  rw [offset, weight_apply_slot, Finsupp.degree_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_ |>.trans ?_
  · exact fun _ _ _ => Nat.zero_le _
  · exact Finset.sum_le_sum fun x _ => Nat.le_of_lt_succ (u x).isLt
theorem cellForm_eval (s : σ → Fin 5) (u : Cell b) (t : Grade)
    (ht : ∀ j, b.degree < t j) :
    eval (fun j => (t j : ℚ)) (cellForm s u) = ((cellSlice s u t).ncard : ℚ) := by
  have ho (j : Fin 5) : offset s u j < t j := (offset_le s u j).trans_lt (ht j)
  rw [cellSlice_ncard s u t (fun j => (ho j).le), Nat.cast_prod, cellForm, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hk : (free s u j).card with
  | zero =>
    have hh : t j - offset s u j = (t j - offset s u j - 1) + 1 := by
      have := ho j
      omega
    rw [ite_eq_left rfl, map_zero, hh, Nat.multichoose_zero_succ, Nat.cast_zero]
  | succ d =>
    have hh := ho j
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, slotForm_eval _ _ _ _ (by omega),
      Nat.multichoose_eq]
    congr 1
    rw [show d.succ + (t j - offset s u j) - 1 = t j + d - offset s u j by omega]
    exact Nat.choose_symm_of_eq_add (by omega : t j + d - offset s u j =
      d + (t j - offset s u j))
end
end K1_13_6_2_4_1_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open K1_13_6 K1_13_6_2 K1_13_6_2_4 MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
def c1 : Prop :=
  ∀ (σ : Type) [Finite σ] (s : σ → Fin 5) (A C : Finset (σ →₀ ℕ)),
    outside C ⊆ outside A → ∃ p q : Form,
      Represents p (fun t => sliceCount s A t) ∧
      Represents q (fun t => sliceCount s C t) ∧ TopNonnegative (p - q)
end
end K1_13_6_2_4_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_2
noncomputable section
open K1_13_6 K1_13_6_2 K1_13_6_2_4 K1_13_6_2_4_1 MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.weightedGradedAlgebra
private theorem monomial_preimage {S : Set Exponent} {n : ℕ} {m : Exponent} (hm : m ∈ n • S) :
    ∃ a : MvPolynomial S GeoField, a.totalDegree ≤ n ∧
      monomialMap GeoField S a = monomial m 1 := by
  induction n generalizing m with
  | zero =>
      rw [zero_smul, Set.mem_zero] at hm
      subst m
      exact ⟨1, by simp, by simp⟩
  | succ n ih =>
      rw [succ_nsmul] at hm
      obtain ⟨b, hb, c, hc, rfl⟩ := hm
      obtain ⟨a, ha, hφ⟩ := ih hb
      refine ⟨a * MvPolynomial.X ⟨c, hc⟩, (totalDegree_mul _ _).trans ?_, ?_⟩
      · simpa only [totalDegree_X] using Nat.add_le_add_right ha 1
      · rw [map_mul, hφ, monomialMap_X, monomial_mul_monomial, one_mul]
theorem affine_image (S : Set Exponent) (h0 : 0 ∈ S) (n : ℕ) :
    (restrictTotalDegree S GeoField n).map (monomialMap GeoField S).toLinearMap =
      restrictSupport GeoField (n • S) := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact monomialMap_mem_restrictSupport_nsmul h0 ((mem_restrictTotalDegree S n a).mp ha)
  · rw [restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨a, ha, hφ⟩ := monomial_preimage hm
    exact ⟨a, (mem_restrictTotalDegree S n a).mpr ha, hφ⟩
theorem quotient_image_finrank {A : Type*} [CommRing A] [Algebra GeoField A]
    (V : Submodule GeoField A) (I : Ideal A) (P : Ideal GeoJets5) (φ : A →ₐ[GeoField] GeoJets5)
    (hle : I ≤ P.comap φ) (hker : ∀ a ∈ V, φ a ∈ P → a ∈ I) :
    Module.finrank GeoField (V.map (Ideal.Quotient.mkₐ GeoField I).toLinearMap) =
      Module.finrank GeoField ((V.map φ.toLinearMap).map
        (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
  let W := V.map (Ideal.Quotient.mkₐ GeoField I).toLinearMap
  let f := Ideal.quotientMapₐ P φ hle
  have hinj : Function.Injective (f.toLinearMap.domRestrict W) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x, hx⟩ hx0
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
    change Ideal.Quotient.mk P (φ a) = 0 at hx0
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker a ha (Ideal.Quotient.eq_zero_iff_mem.mp hx0))
  have hmap : W.map f.toLinearMap =
      (V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ GeoField P).toLinearMap := by
    simp only [W, ← Submodule.map_comp, ← AlgHom.comp_toLinearMap, f,
      Ideal.quotient_map_comp_mkₐ]
  rw [← hmap, ← LinearMap.range_domRestrict W f.toLinearMap]
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq
end
end K1_13_6_2_4_1_2
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1 MvPolynomial
open scoped BigOperators
private theorem represents_cell_sum {σ : Type} [Fintype σ] (s : σ → Fin 5)
    (b : σ →₀ ℕ) (A : Finset (σ →₀ ℕ)) (hA : ∀ a ∈ A, a ≤ b) :
    Represents (∑ u ∈ cells (b := b) A, cellForm s u) (fun t => sliceCount s A t) := by
  refine ⟨b.degree + 1, fun t ht => ?_⟩
  change eval (fun j => (t j : ℚ)) (∑ u ∈ cells (b := b) A, cellForm s u) =
    (sliceCount s A t : ℚ)
  rw [map_sum, sliceCount_eq_sum s b A hA, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ => cellForm_eval s u t (fun j => Nat.lt_of_succ_le (ht j))
theorem proof : K1_13_6_2_4_1.c1 := by
  classical
  intro σ _ s A C h
  let _ := Fintype.ofFinite σ
  let b := (A ∪ C).sup id
  let U := cells (b := b) A
  let V := cells (b := b) C
  refine ⟨∑ u ∈ U, cellForm s u, ∑ u ∈ V, cellForm s u, ?_, ?_, ?_⟩
  · exact represents_cell_sum s b A (fun _ ha => Finset.le_sup (f := id) (Finset.mem_union_left C ha))
  · exact represents_cell_sum s b C (fun _ hc => Finset.le_sup (f := id) (Finset.mem_union_right A hc))
  · rw [← Finset.sum_sdiff (cells_mono (b := b) h) (f := cellForm s), add_sub_cancel_right]
    exact top_sum _ _ (fun u _ => cellForm_top s u)
end K1_13_6_2_4_1_1
end
