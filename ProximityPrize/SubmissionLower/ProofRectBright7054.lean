import ProximityPrize.SubmissionLower.ProofRectSection7054
import ProximityPrize.SubmissionLower.Fast005

set_option autoImplicit false
set_option Elab.async false

section RectBright7054

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}


open Koala7049.Lift
open Koala7000.FloorBeforeFrob (hasseZ5 coeff_hasseZ5)
open Koala7000.StaticDiff (natCast_ne_zero_baseField)

def box (W : Ideal Poly5) (m g : ℕ) (f : Poly5) :=
  ∀ i ≤ m, ∀ j ≤ g, Polynomial.hasseDeriv j (hasseZ5 i f) ∈ W

lemma box.order (h : box W m g f) : orderAt W m g f := by
  intro i hi j hj
  rw [mix_pack]
  exact (liftIdeal W).nsmul_mem ((liftIdeal W).nsmul_mem (mem_pack.mpr (h i hi j hj)) _) _

lemma box.mono {V : Ideal Poly5} (h : box W m g f) (hWV : W ≤ V) :
    box V m g f :=
  fun i hi j hj => hWV (h i hi j hj)

lemma box.first (h : box W m g f) : f ∈ W := by
  have he : hasseZ5 0 f = f := by
    ext j
    rw [coeff_hasseZ5,hasseZ4_zero]
  simpa only [he,Polynomial.hasseDeriv_zero,LinearMap.id_apply] using h 0 (by omega) 0 (by omega)

lemma box.next (h : box W m (g+1) f) : box W m g (Polynomial.hasseDeriv 1 f) := by
  intro i hi j hj
  rw [←Koala7000.FloorBeforeFrob.hasseDeriv_hasseZ5_comm,Koala7044.Seed.iter]
  exact W.mul_mem_left _ (h i hi _ (by omega))

lemma box.ordinary {p : Poly4} (hz : ∀ i ≤ m, Polynomial.C (hasseZ4 i p) ∈ W) :
    box W m g (Polynomial.C p) := by
  intro i hi j hj
  have he : hasseZ5 i (Polynomial.C p) = Polynomial.C (hasseZ4 i p) := by
    ext l
    rw [coeff_hasseZ5,Polynomial.coeff_C,Polynomial.coeff_C]
    split <;> simp
  rw [he]
  cases j with
  | zero => simpa using hz i hi
  | succ j => simp [Polynomial.hasseDeriv_C]

def bright (m : ℕ) (f : Poly5) (W : Ideal Poly5) :=
  ∃ i ≤ m, Live (hasseZ5 i f) W

theorem bright.axes (hw : W.IsPrime) {p : Poly4}
    (hp : Polynomial.C p ∈ W) (hz : ∃ j < p7000, Polynomial.C (hasseZ4 j p) ∉ W)
    (hb : bright m f V) (hwv : W ≤ V) (hf : box W m g f)
    {c : Class4} {b : ℕ} (hc : Size f c b) (hsmall : b < p7000) :
    ∃ x y, Axes (liftIdeal W) x y := by
  rcases hb with ⟨i,hi,live⟩
  have sf : Safe (hasseZ5 i f) := by
    intro l hl hl'
    have hd : (hasseZ5 i f).natDegree ≤ b := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro t ht
      rw [coeff_hasseZ5,Polynomial.coeff_eq_zero_of_natDegree_lt (hc.deg.trans_lt ht),map_zero]
    have hu := isUnit_iff_ne_zero.mpr (natCast_ne_zero_baseField hl (hl'.trans_lt (hd.trans_lt hsmall)))
    simpa only [map_natCast] using (hu.map (algebraMap BaseField Poly5))
  have mem : hasseZ5 i f ∈ W := by simpa using hf i hi 0 (Nat.zero_le _)
  exact two_axes hw hp hz (live.mono hwv) sf mem

end Rect

end
end Koala7054

end RectBright7054

section RectSaturate7054

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4 (sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply forms_of_counts)
open K1_13_7_2_5_4 (saturate le_saturate regular_saturate)
attribute [local instance] Shape.finite

-- The same diagonal Hilbert argument as in FiveCycle7044 applies to any
-- colon ideal. We use it here for inclusion of intermediate ideals.
private theorem mass_step (b : Shape)
    {S : Finset (Fin 5)} {J Q : Ideal Poly5} (hJ : Bound J S.card) {a : Poly5}
    (ha : ∀ x : Poly5, x * a ∈ J ↔ x ∈ Q) :
    mass b J S = mass b (J ⊔ Ideal.span {a}) S + mass b Q S := by
  classical
  have hcolon := geo_colon ha
  have hdiag (U : Finset (Fin 5)) :
      let f := MvPolynomial.monomialMap GeoField (diagonalExponents b.B (positiveDiagonal U))
      (MvPolynomial.affineHilbertPolynomial ((geo J).comap f)).coeff S.card =
        (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (geo J) (up a)).comap f)).coeff S.card +
          (MvPolynomial.affineHilbertPolynomial ((geo Q).comap f)).coeff S.card := by
    let t := positiveDiagonal U
    have ht : ∀ i, 0 < t i := fun i => by rw [positiveDiagonal_apply]; split <;> decide
    let f := MvPolynomial.monomialMap GeoField (diagonalExponents b.B t)
    have hf : Function.Surjective f :=
      Low48BentCycle.diagonal_surjective b.zero b.coords ht
    obtain ⟨A, hA⟩ := hf (up a)
    change (MvPolynomial.affineHilbertPolynomial ((geo J).comap f)).coeff S.card =
      (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (geo J) (up a)).comap f)).coeff S.card +
        (MvPolynomial.affineHilbertPolynomial ((geo Q).comap f)).coeff S.card
    have hsection : (sectionIdeal (geo J) (up a)).comap f = (geo J).comap f ⊔ Ideal.span {A} := by
      have hk : (geo J).comap f ⊔ Ideal.span {A} =
          ((geo J).comap f ⊔ Ideal.span {A}) ⊔ Ideal.comap f ⊥ :=
        (sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)).symm
      calc
        (sectionIdeal (geo J) (up a)).comap f =
            (((geo J).comap f ⊔ Ideal.span {A}).map f).comap f := by
          rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_span,
            Set.image_singleton, hA, sectionIdeal]
        _ = (geo J).comap f ⊔ Ideal.span {A} :=
          (Ideal.comap_map_of_surjective f hf _).trans hk.symm
    have hAann (x : MvPolynomial (diagonalExponents b.B t) GeoField) :
        x * A ∈ (geo J).comap f ↔ x ∈ (geo Q).comap f := by
      simp only [Ideal.mem_comap, map_mul, hA, hcolon]
    have hd := Low48BentCycle.diagonal_degree_le b.B (geo J) t hJ
    have hlow := K1_13_7_6_1.hilbertCoeff_step
      (J := (geo J).comap f) (K := (geo J).comap f ⊔ Ideal.span {A})
      le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
    rw [hsection]
    exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
  unfold mass mixedDegree
  rw [geo_sup_span, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hdiag U, mul_add]


theorem mass_mono (b : Shape) {S : Finset (Fin 5)} {I J : Ideal Poly5}
    (h : I ≤ J) (hi : Bound I S.card) : mass b J S ≤ mass b I S := by
  revert h hi
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal Poly5)) with
  | h I ih =>
    intro h hi
    by_cases he : J ≤ I
    · rw [le_antisymm h he]
    obtain ⟨a,hj,hx⟩ := Set.not_subset.mp he
    let K := I ⊔ Ideal.span {a}
    have hk : K ≤ J := sup_le h ((Ideal.span_singleton_le_iff_mem _).mpr hj)
    have hlt : I < K := lt_of_le_not_ge le_sup_left (fun h => hx
      (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))))
    let J₁ : Ideal Poly5 := I.colon {a}
    have hz (x : Poly5) : x * a ∈ I ↔ x ∈ J₁ := by
      rw [show J₁ = I.colon {a} from rfl,Submodule.mem_colon_singleton,smul_eq_mul]
    have hs : I ≤ J₁ := fun x hu => (hz x).mp (I.mul_mem_right _ hu)
    apply le_trans (ih K hlt hk (Bound.mono hlt.le hi))
    exact (le_add_of_nonneg_right (mass_nonneg b J₁ S (Bound.mono hs hi))).trans
      (mass_step b hi hz).ge

def strict (I : Ideal Poly5) (a : Poly5) := saturate I a ⊔ Ideal.span {a}

theorem strict_step (b : Shape) (I : Ideal Poly5) (S : Finset (Fin 5)) (i : Fin 5)
    (hi : i ∉ S) (hd : Bound I (S.card+1)) (a : Poly5) (ha : Fits b i a) :
    Bound (strict I a) S.card ∧ mass b (strict I a) S ≤ mass b I (insert i S) := by
  have hs := Bound.mono (le_saturate I a) hd
  exact ⟨after_section (regular_saturate I a) hs, (cut_mass b _ _ i hi hs a ha
    (regular_saturate I a)).trans (mass_mono b (le_saturate I a) (by rwa [card_insert_of_notMem hi]))⟩

end Rect
end
end Koala7054

end RectSaturate7054

section RectReference7054

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial IsLocalRing RingTheory.Sequence
open Ideal (span)
open scoped Pointwise

-- Translate the coordinate sequence as in the rational special fibre
-- argument of Fast075, now over the coefficient field of the jet equations.
set_option maxHeartbeats 260000
variable {L : Type} [Field L]
private abbrev FiveVariables (L : Type) [Field L] := MvPolynomial (Fin 5) L
private theorem variable_cancel {d : ℕ} {s : Set (Fin d)} {i : Fin d} (hi : i ∉ s)
    (p : MvPolynomial (Fin d) L) (hp : MvPolynomial.X i * p ∈ span (MvPolynomial.X '' s)) :
    p ∈ span (MvPolynomial.X '' s) := by
  rw [mem_ideal_span_X_image] at hp ⊢
  intro m hm
  have hcoeff := coeff_X_mul m i p
  have hmem : Finsupp.single i 1 + m ∈ (MvPolynomial.X i * p).support :=
    mem_support_iff.mpr (hcoeff.trans_ne (mem_support_iff.mp hm))
  obtain ⟨j, hj, hne⟩ := hp _ hmem
  have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
  exact ⟨j, hj, by simpa [Finsupp.add_apply, Finsupp.single_apply, hij] using hne⟩
private theorem ofList_take_variables {d n : ℕ} (hn : n ≤ d) :
    Ideal.ofList ((List.ofFn (MvPolynomial.X : Fin d → MvPolynomial (Fin d) L)).take n) =
      span (MvPolynomial.X '' {j : Fin d | j.val < n}) := by
  rw [← Fin.ofFn_take_eq_take_ofFn hn]
  apply congrArg (Ideal.span : Set (MvPolynomial (Fin d) L) → Ideal (MvPolynomial (Fin d) L))
  ext p
  change p ∈ List.ofFn (Fin.take n hn MvPolynomial.X) ↔
    p ∈ MvPolynomial.X '' {j : Fin d | j.val < n}
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.castLE hn j, j.isLt, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j.val, hj⟩, rfl⟩
private theorem variables_weaklyRegular (d : ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin d) L)
      (List.ofFn (MvPolynomial.X : Fin d → MvPolynomial (Fin d) L)) := by
  classical
  refine ⟨?_⟩
  intro n hn
  have hn' : n < d := by simpa only [List.length_ofFn] using hn
  rw [Ideal.smul_eq_mul, Ideal.mul_top, ofList_take_variables hn'.le, List.getElem_ofFn]
  let s : Set (Fin d) := {j | j.val < n}
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem
    (span ((MvPolynomial.X : Fin d → MvPolynomial (Fin d) L) '' s))
    (MvPolynomial.X ⟨n, hn'⟩)).mpr
    (variable_cancel (s := s) (i := ⟨n, hn'⟩) (Nat.lt_irrefl n))
private def translation (z : Fin 5 → L) : FiveVariables L ≃ₐ[L] FiveVariables L :=
  AlgEquiv.ofAlgHom (aeval (fun i => MvPolynomial.X i - C (z i))) (aeval (fun i => MvPolynomial.X i + C (z i)))
    (MvPolynomial.algHom_ext (fun i => by simp))
    (MvPolynomial.algHom_ext (fun i => by simp))


private lemma reg_transfer {F R : Type} [Field F] [CommRing R] (e : MvPolynomial (Fin 5) F ≃+* R) :
    IsWeaklyRegular R ((List.ofFn (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) F)).map e) := by
  let rs := List.ofFn (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) F)
  have hc : List.Forall₂ (fun (r : MvPolynomial (Fin 5) F) (s : R) =>
      ∀ t : MvPolynomial (Fin 5) F, e (r • t) = s • e t) rs (rs.map e) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ t => e.map_mul r t)
  exact (e.toAddEquiv.isWeaklyRegular_congr hc).mp (variables_weaklyRegular 5)

abbrev lifted (z : Poly4) (x : Fin 4 → BaseField) : Fin 5 → BaseField :=
  Fin.lastCases (MvPolynomial.eval x z) (fun i => x i)

theorem packed_evaluation (z : Poly4) (x : Fin 4 → BaseField) (p : Poly5) :
    MvPolynomial.eval (lifted z x) (pack BaseField p) =
      MvPolynomial.eval x (Polynomial.eval z p) := by
  have hc (g : Poly4) :
      MvPolynomial.eval (lifted z x) (pack BaseField (Polynomial.C g)) = MvPolynomial.eval x g := by
    rw [pack_C,MvPolynomial.eval_rename]
    have h : lifted z x ∘ Fin.castSucc = x := by
      ext i
      simp [lifted]
    rw [h]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.eval_add,map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,hc,pack_X,
      MvPolynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,map_mul,map_pow]
    rw [show lifted z x 4 = eval x z by
      change lifted z x (Fin.last 4) = _
      rw [lifted,Fin.lastCases_last]]

lemma reference {z : Poly4} {x : Fin 4 → BaseField} [h : (point z x).IsPrime] :
    ∃ rs : List (Localization.AtPrime (point z x)), rs.length = 5 ∧
      (∀ a ∈ rs, a ∈ maximalIdeal _) ∧ IsRegular (Localization.AtPrime (point z x)) rs := by
  let R := Localization.AtPrime (point z x)
  let e := ((translation (lifted z x)).trans (pack BaseField).symm).toRingEquiv
  let rs := List.ofFn (MvPolynomial.X : Fin 5 → Jets5)
  have hwr : IsWeaklyRegular Poly5 (rs.map e) := reg_transfer e
  have hm (p : Poly5) (hp : p ∈ rs.map e) : p ∈ point z x := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    change MvPolynomial.eval x (Polynomial.eval z (e (MvPolynomial.X i))) = 0
    rw [←packed_evaluation]
    change MvPolynomial.eval (lifted z x) (pack BaseField ((pack BaseField).symm
      (aeval (fun j => MvPolynomial.X j - C (lifted z x j)) (MvPolynomial.X i)))) = 0
    rw [AlgEquiv.apply_symm_apply,aeval_X,map_sub,eval_X,eval_C,sub_self]
  refine ⟨(rs.map e).map (algebraMap Poly5 R), by simp [rs], ?_,
    hwr.isRegular_of_isLocalization_of_mem R (point z x) hm⟩
  intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R (point z x) w).mpr (hm w hw)

end Rect
end
end Koala7054

end RectReference7054

section RectPrefix7054

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}


open K1_13_7_2_5_4 (saturate le_saturate regular_saturate)
open IsLocalRing RingTheory.Sequence
open scoped Pointwise

-- Contraction from a principal open set.
theorem in_saturation {R : Type*} [CommRing R] (I : Ideal R) (d x : R) :
    x ∈ saturate I d ↔ ∃ n : ℕ, d ^ n * x ∈ I := by
  change algebraMap R (Localization.Away d) x ∈ I.map _ ↔ _
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers d)]
  simp only [Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨d ^ n, ⟨n, rfl⟩, hn⟩

theorem mapped_sat {R A₁ : Type*} [CommRing R] [CommRing A₁] (e : R →+* A₁)
    (I : Ideal R) (d : R) (h : IsLeftRegular (Ideal.Quotient.mk (I.map e) (e d))) :
    (saturate I d).map e = I.map e := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono (le_saturate I d))
  intro u hu
  obtain ⟨n,hn⟩ := (in_saturation I d u).mp hu
  have h' := Ideal.mem_map_of_mem e hn
  rw [map_mul,map_pow,←Ideal.Quotient.eq_zero_iff_mem,map_mul,map_pow] at h'
  rw [Ideal.mem_comap,←Ideal.Quotient.eq_zero_iff_mem]
  exact (h.pow n) (h'.trans (mul_zero _).symm)

def seq (l : List Poly5) := l.foldl strict (⊥ : Ideal Poly5)

theorem seq_after {R : Type*} [CommRing R] (e : Poly5 →+* R) (l : List Poly5)
    (h : IsWeaklyRegular R (l.map e)) :
    (seq l).map e = Ideal.ofList (l.map e) := by
  induction l using List.reverseRecOn with
  | nil => simp [seq,Ideal.ofList]
  | append_singleton l x ih =>
    rw [List.map_append,List.map_singleton] at h ⊢
    obtain ⟨h1,h2⟩ := (isWeaklyRegular_append_iff R (l.map e) [e x]).mp h
    have hc := (isWeaklyRegular_singleton_iff _ _).mp h2
    rw [Ideal.smul_eq_mul,Ideal.mul_top,←ih h1] at hc
    rw [show seq (l++[x]) = strict (seq l) x by simp [seq],strict,
      Ideal.map_sup,mapped_sat e _ _ hc,ih h1,Ideal.map_span,Set.image_singleton,
      Ideal.ofList_append,Ideal.ofList_singleton]

lemma ofList_map {R R₁ : Type*} [CommRing R] [CommRing R₁] (e : R →+* R₁) (l : List R) :
    Ideal.ofList (l.map e) = (Ideal.ofList l).map e := by
  rw [Ideal.ofList,Ideal.ofList,Ideal.map_span]
  congr 1
  ext x
  exact List.mem_map

end Rect

end
end Koala7054

end RectPrefix7054

section RectComplete7054

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}


open IsLocalRing RingTheory.Sequence
open scoped Pointwise

def complete (P : Ideal Poly5) (l : List Poly5) :=
  ∃ t : List Poly5, (l ++ t).length = 5 ∧ (Ideal.ofList (l++t)).IsMinimalPrime P

theorem seq_regular {z : Poly4} {x : Fin 4 → BaseField} [h : (point z x).IsPrime]
    {l : List Poly5} (hc : complete (point z x) l) :
    IsWeaklyRegular (Localization.AtPrime (point z x))
      (l.map (algebraMap Poly5 (Localization.AtPrime (point z x)))) := by
  obtain ⟨t,hlen,ht⟩ := hc
  let R := Localization.AtPrime (point z x)
  let e := algebraMap Poly5 R
  let _ : Algebra BaseField R := (e.comp (algebraMap BaseField Poly5)).toAlgebra
  have hRad : (Ideal.ofList ((l++t).map e)).radical = maximalIdeal R := by
    rw [ofList_map]
    exact (IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
      R (point z x) _ ht).trans (IsLocalization.AtPrime.map_eq_maximalIdeal _ _)
  obtain ⟨u,hu,hmem,hreg⟩ := reference (z := z) (x := x)
  have hInf : Infinite BaseField := Infinite.of_injective _ (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
  have hp := K1_13_7_5_3_3_1.weaklyRegular_of_parameters (k := BaseField) u ((l++t).map e)
    (by rw [hu,List.length_map,hlen]) hmem hreg hRad
  rw [List.map_append] at hp
  exact ((isWeaklyRegular_append_iff R _ _).mp hp).1

lemma seq_clear {z : Poly4} {x : Fin 4 → BaseField}
    {l : List Poly5} (hc : complete (point z x) l) (a : Poly5) (ha : a ∈ seq l) :
    ∃ d ∉ point z x, d * a ∈ Ideal.ofList l := by
  let P := point z x
  have : P.IsPrime := point_prime _ _
  let R := Localization.AtPrime P
  let e := algebraMap Poly5 R
  have hh : e a ∈ (Ideal.ofList l).map e := by
    rw [←ofList_map,←seq_after e _ (seq_regular hc)]
    exact Ideal.mem_map_of_mem e ha
  change algebraMap Poly5 R a ∈ _ at hh
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hh
  exact hh

lemma seq_le {l : List Poly5} : Ideal.ofList l ≤ seq l := by
  induction l using List.reverseRecOn with
  | nil => simp [Ideal.ofList]
  | append_singleton l d ih =>
    rw [show seq (l++[d]) = strict (seq l) d by simp [seq],strict,
      Ideal.ofList_append,Ideal.ofList_singleton]
    exact sup_le_sup_right (ih.trans (K1_13_7_2_5_4.le_saturate _ _)) _

theorem seq_min {z : Poly4} {x : Fin 4 → BaseField}
    {l : List Poly5} (hc : complete (point z x) l) {P : Ideal Poly5}
    (h : (Ideal.ofList l).IsMinimalPrime P) (hx : P ≤ point z x) :
    (seq l).IsMinimalPrime P := by
  refine ⟨⟨h.isPrime,?_⟩,fun Q hq hle => h.2 ⟨hq.1,seq_le.trans hq.2⟩ hle⟩
  intro a ha
  obtain ⟨d,hd,he⟩ := seq_clear hc a ha
  exact (h.isPrime.mem_or_mem (h.le he)).resolve_left (fun h => hd (hx h))

end Rect

end
end Koala7054

end RectComplete7054

section RectVisible7054

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}


theorem same_length {z : Poly4} {x : Fin 4 → BaseField}
    {l : List Poly5} (hc : complete (point z x) l) {P : Ideal Poly5}
    (hp : P.IsPrime) (hx : P ≤ point z x) :
    localLength (seq l) P hp = localLength (Ideal.ofList l) P hp := by
  have := hp
  let R := Localization.AtPrime P
  let e := algebraMap Poly5 R
  have he : (seq l).map e = (Ideal.ofList l).map e := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono seq_le)
    intro b hb
    obtain ⟨d,hd,he⟩ := seq_clear hc b hb
    change algebraMap Poly5 R b ∈ (Ideal.ofList l).map (algebraMap Poly5 R)
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl]
    exact ⟨d,show d ∉ P from fun h => hd (hx h),he⟩
  change Module.length R (R ⧸ (seq l).map e) = Module.length R (R ⧸ (Ideal.ofList l).map e)
  rw [he]

lemma of_three : Ideal.ofList [f,r,s] = triple f r s := by
  rw [trio_span,Ideal.ofList]
  congr 1
  ext
  simp

structure Scheme (D : Bounds) (f r s : Poly5) : Prop where
  hf : Size f (D.c 0) (D.b 0)
  hr : Size r (D.c 1) (D.b 1)
  hs : Size s (D.c 2) (D.b 2)

theorem Scheme.total (h : Scheme D f r s) :
    Bound (seq [f,r,s]) 2 ∧
    mass D.shape (seq [f,r,s]) {3,4} ≤ (volume D.c D.b : ℚ) := by
  obtain ⟨hf,ef⟩ := strict_step D.shape ⊥ {1,2,3,4} 0 (by decide) ambient f (D.fits _ h.hf)
  rw [show ({0,1,2,3,4} : Finset (Fin 5)) = univ by decide,D.full] at ef
  obtain ⟨hr,er⟩ := strict_step D.shape _ {2,3,4} 1 (by decide) hf r (D.fits _ h.hr)
  obtain ⟨hs,es⟩ := strict_step D.shape _ {3,4} 2 (by decide) hr s (D.fits _ h.hs)
  exact ⟨hs,es.trans (er.trans ef)⟩

def visible (f r s : Poly5) (W : Ideal Poly5) :=
  ∃ z x, complete (point z x) [f,r,s] ∧ W ≤ point z x

lemma visible.minimum (hv : visible f r s W) (hw : (triple f r s).IsMinimalPrime W) :
    (seq [f,r,s]).IsMinimalPrime W := by
  obtain ⟨z,x,hc,hx⟩ := hv
  exact seq_min hc (of_three.symm ▸ hw) hx

lemma visible.eq (hv : visible f r s W) (hw : W.IsPrime) :
    localLength (seq [f,r,s]) W hw = localLength (triple f r s) W hw := by
  obtain ⟨z,x,hc,hx⟩ := hv
  rw [same_length hc hw hx,of_three]

/-- A global degree bound for isolated components of the expected
dimension. Shared components away from the marked points are harmless. -/
theorem Scheme.charge (h : Scheme D f r s) (T : Finset (Ideal Poly5)) (w : Ideal Poly5 → ℕ)
    (hm : ∀ W ∈ T, visible f r s W ∧ ∃ hw : (triple f r s).IsMinimalPrime W,
      (w W : ℕ∞) ≤ localLength (triple f r s) W hw.isPrime) :
    (∑ W ∈ T, (w W : ℚ) * mass D.shape W {3,4}) ≤ (volume D.c D.b : ℚ) := by
  refine le_trans (cycleComparison D.shape _ {3,4} h.total.1 T id w (Set.injOn_id _) ?_)
    h.total.2
  intro W hw
  obtain ⟨hv,hmin,hl⟩ := hm W hw
  exact ⟨hv.minimum hmin,hl.trans (hv.eq hmin.isPrime).ge⟩

end Rect

end
end Koala7054

end RectVisible7054

section RectAvoid7054

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}


variable {P I : Ideal Poly5} {n : ℕ}

/-- An upper bound on the dimension at a specified prime, ignoring components
which have no specialization at that prime. -/
def localBound (I P : Ideal Poly5) (n : ℕ) :=
  ∀ V : Ideal Poly5, V.IsPrime → I ≤ V → V < P → d5 V ≤ n

lemma localBound.step (h : localBound I P (n+1)) :
    ∃ b ∈ P, localBound (I ⊔ Ideal.span {b}) P n := by
  let A := {V ∈ I.minimalPrimes | V < P}
  have hf : A.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).subset
    (fun _ hv => hv.1)
  have he : ¬ ((P : Set Poly5) ⊆ ⋃ V ∈ A, (V : Set Poly5)) := by
    intro hh
    obtain ⟨V,hv,hp⟩ := (P.subset_union_prime_finite hf (f := id) ⊥ ⊥
      (fun V hv _ _ => (show I.IsMinimalPrime V from hv.1).isPrime)).mp hh
    exact hv.2.not_ge hp
  obtain ⟨b,hb,hnot⟩ := Set.not_subset.mp he
  refine ⟨b,hb,?_⟩
  intro V hv hle hlt
  have := hv
  obtain ⟨J,hj,hjv⟩ := Ideal.exists_minimalPrimes_le (show I ≤ V from le_sup_left.trans hle)
  have hj' : J < P := lt_of_le_of_lt hjv hlt
  have hbj : b ∉ J := fun hh => hnot (Set.mem_iUnion₂.mpr ⟨J,⟨hj,hj'⟩,hh⟩)
  have hlt' : J < V := lt_of_le_not_ge hjv (fun hh => hbj
    (hh (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
  have h1 := strict_dim hj.isPrime hv hlt'
  have h2 := h J hj.isPrime hj.le hj'
  omega

lemma localBound.close (h : localBound I P 0) (hp : P.IsPrime) (hle : I ≤ P) :
    I.IsMinimalPrime P := by
  refine ⟨⟨hp,hle⟩,fun V hv hs => ?_⟩
  by_contra hn
  have hlt := lt_of_le_not_ge hs hn
  have h1 := strict_dim hv.1 hp hlt
  have h2 := h V hv.1 hv.2 hlt
  omega

lemma localBound.three (h : localBound (triple f r s) P 2)
    (hp : P.IsPrime) (hle : triple f r s ≤ P) : complete P [f,r,s] := by
  obtain ⟨b,hb,h1⟩ := h.step
  obtain ⟨c,hc,h2⟩ := h1.step
  have he := h2.close hp (sup_le (sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hb))
      ((Ideal.span_singleton_le_iff_mem _).mpr hc))
  refine ⟨[b,c],rfl,?_⟩
  rw [show [b,c] = [b] ++ [c] from rfl,←List.append_assoc,Ideal.ofList_append,
    Ideal.ofList_append,Ideal.ofList_singleton,Ideal.ofList_singleton,of_three]
  exact he

lemma localBound.of_min (h : ∀ V, I.IsMinimalPrime V → V < P → d5 V ≤ n) :
    localBound I P n := by
  intro V hv hle hlt
  have := hv
  obtain ⟨J,hj,he⟩ := Ideal.exists_minimalPrimes_le hle
  have hd := h J hj (lt_of_le_of_lt he hlt)
  rcases he.eq_or_lt with rfl|h'
  · exact hd
  exact (strict_dim hj.isPrime hv h').le.trans hd

end Rect

end
end Koala7054

end RectAvoid7054

section RectLocal7054

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect
local instance : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

theorem local_estimate (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (cov : leClass4 unitClass4 (D.c 0)) (cp : Scheme D f r s) (hk : 0 ≤ κ)
    (hd : Δ ⊆ Γ) (hda : Δ ⊆ A)
    (hb : ∀ γ ∈ Δ, localBound (triple f r s) (mark M F γ) 2)
    (ho : ∀ γ ∈ Δ, ∃ W, Prepared D M F A κ f r s W ∧ W ≤ mark M F γ) :
    (Δ.card : ℚ) ≤ κ * (volume D.c D.b : ℚ) := by
  let P := fun W => visible f r s W ∧ Prepared D M F A κ f r s W
  have ho' (γ : K) (hγ : γ ∈ Δ) : ∃ W, P W ∧ W ≤ mark M F γ := by
    obtain ⟨W,hp,hm⟩ := ho γ hγ
    have hh : triple f r s ≤ mark M F γ := by
      obtain ⟨hw,-⟩ := hp
      exact hw.le.trans hm
    exact ⟨W,⟨⟨parameter,jetPoint M F γ,(hb γ hγ).three (point_prime _ _) hh,hm⟩,hp⟩,hm⟩
  have ex : ∀ W, P W → ∃ n : ℕ, ∃ a : Poly5, ∃ hw : (triple f r s).IsMinimalPrime W,
      (n : ℕ∞) ≤ localLength (triple f r s) W hw.isPrime ∧
      Plan D M F A (κ * n) W a ∧ ∀ γ ∈ A, W ≤ mark M F γ → a ∈ mark M F γ := by
    rintro W ⟨_,hw,n,a,h1,h2,h3⟩
    exact ⟨n,a,hw,h1,h2,h3⟩
  choose! n a data using ex
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ P (fun W γ => W ≤ mark M F γ) 1
    (fun W => κ * ((n W : ℚ) * mass D.shape W {3,4})) _ ho'
  · intro W hw E he hs
    obtain ⟨hmin,_,hp,ha⟩ := data W hw
    rw [one_mul,←mul_assoc]
    exact hp.count rule hm cov (Bound.mono (hw.1.minimum hmin).le cp.total.1) (he.trans hda) (he.trans hd)
      (fun γ hγ => ⟨hs _ hγ,ha _ (hda (he hγ)) (hs _ hγ)⟩)
  · intro T ht
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ hk
    refine cp.charge T n ?_
    intro W hw
    obtain ⟨hmin,h,_⟩ := data W (ht W hw)
    exact ⟨(ht W hw).1,hmin,h⟩


end Rect

end
end Koala7054

end RectLocal7054
