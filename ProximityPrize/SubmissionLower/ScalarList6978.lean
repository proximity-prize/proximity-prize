import ProximityPrize.SubmissionLower.ScalarSource6978
import ProximityPrize.SubmissionLower.DdZZ6ou4c

section Merged_KListCore6978

section Merged_KListTariff6978

section Merged_KListCompanion6978

section Merged_KListDefs6978

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

/-! Scalar list definitions and chart-geometry helpers at agreement 179,652
using the pure-nominal order-two source `small6978 = (66, 90, 28, 12)`. -/

namespace Koala6978.Profile
abbrev agreement : ℕ := 179652
abbrev listCap : ℕ := 74200296968640
end Koala6978.Profile

section Z6978KListDefs
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 12000

namespace Koala6978.ProfileList
noncomputable section
open i4 PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation bo8 Moments donorCaps donor_shape ke chartOpen tW)
open scoped BigOperators

abbrev A := Profile.agreement
abbrev donorMargin : ℕ := 23799565665303340
abbrev small : Source := Koala6978.ScalarSource.small6978
abbrev small_shape : Rz small := Koala6978.ScalarSource.small6978_shape
def smallCaps : Jn := ⟨90, 28, 12⟩
def chartCaps : Jn := ⟨a₀ small, D small, e small⟩
def properDegree (a : Jn) : ℕ :=
  tW (smallCaps.wD a).repair (donorCaps.wD a).repair chartCaps
def componentCap (a : Jn) : ℕ := (90 - a.B) * (6251 - a.B)

structure ProperCharts6978 (L R : BL 2) where
  count : ℕ
  component : Fin count → Ideal (BL 2)
  distinct : Function.Injective component
  minimal : ∀ i, component i ∈ (ke L R).minimalPrimes
  bY : Fin count → Chart 2
  den_reg : ∀ i, (bY i).denominator ∉ component i
  bands : ∀ i, bHP small (bY i).denominator ∧
    ∀ j, bHP small ((bY i).numerator j)
  recover : ∀ i x, x ∈ chartOpen (component i) (bY i) →
    ∀ j : Fin 3, awb ((bY i).output x) j.val = x j

def ProperCharts6978.image {L R : BL 2} (F : ProperCharts6978 L R) (i : Fin F.count) :=
  (F.bY i).output '' chartOpen (F.component i) (F.bY i)

def ProperCharts6978.ideal {L R : BL 2} (F : ProperCharts6978 L R) (i : Fin F.count) :
    Ideal jo := vanishingIdeal nU (F.image i)

structure FactorCharts6978 (L R : BL 2) where
  count : ℕ
  factor : Fin count → Equation
  bKQ : (∏ i, apQ.initial (factor i)) ∣ L
  charts : ∀ i, ProperCharts6978 (apQ.initial (factor i)) R

theorem agreement_ok : aRk A := ⟨by decide, by decide, by decide, by decide⟩
theorem donor_width : bo8.m ≤ bo8.m * A - N * bo8.B := by decide

private theorem stack_le {a : ℕ} {s : Source} {r : ℕ} (hs : Rz s)
    (hw : s.m ≤ s.m * a - N * s.B) (hr : aWw s (s.B + 1) ≤ r) (w : Node → K) :
    Vv a s w ≤ n * r := by
  have ht : axY s (s.B + 1) := by
    intro j hj hj'
    have := (hs.support j hj).1
    omega
  exact (cw9.proof a s hs hw w).trans
    (Nat.mul_le_mul_left _ ((a9M.proof a s (s.B + 1) hs hw le_rfl ht).trans hr))

theorem donor_surplus (w : Node → K) :
    Vv A bo8 w + donorMargin ≤ Fintype.card (apU A bo8) := by
  obtain ⟨hr, hm⟩ := P5_8_2.of_children qHvCGFa.proof qNtJgmd.proof qZtSHva.proof P6_8_1.proof
  have hR := stack_le donor_shape donor_width hr w
  have hdim := cqa A bo8 donor_shape donor_width
  rcases hm with ⟨hT, hS, hV⟩
  rw [hT, hS, hV] at hdim
  have hnum : n * 0x62703852f02 + donorMargin + N * 0x1098bf757c00 =
      bo8.m * A * 0x12e20e912 + 0x5e143ee4d6c := by decide
  omega

theorem A9_6978 :
    0 < chartCaps.C ∧ 2 * chartCaps.C < chartCaps.J ∧ chartCaps.J < chartCaps.B := by
  have hB : small.B = 90 := rfl
  have hJ : small.J = 28 := rfl
  have hC : small.C = 12 := rfl
  simp only [chartCaps, a₀, D, e, hB, hJ, hC]
  decide

theorem bct_6978 : chartCaps.C ≤ chartCaps.B ∧ 2 * chartCaps.C ≤ chartCaps.J ∧
    chartCaps.J ≤ chartCaps.B + chartCaps.C := by
  obtain ⟨_, hCJ, hJB⟩ := A9_6978
  refine ⟨?_, hCJ.le, ?_⟩ <;> omega

end
end Koala6978.ProfileList

section Divisibility6978
set_option autoImplicit true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 600000
namespace Koala6978.ProfileList
noncomputable section
open i4 (K p)
open P5_8 (Equation donorCaps)
open P5_8_3 (mem_nativeBand)
open PolynomialDifferential MvPolynomial

private theorem separant_not_dvd_6978 {F : Equation} {i : Fin 3}
    (hF : F ≠ 0) (hi : 0 < jetDegree F i) (hc : jetDegree F i < ringChar K) :
    ¬ F ∣ separant F i := by
  have hn := separant_ne_zero F i
    (jetDegreeCastsNeZero_of_ringChar (Or.inr hc) _ hi le_rfl)
  have hd := jetDegree_separant_le_sub_one F i
  rintro ⟨S, he⟩
  have hS : S ≠ 0 := fun h => hn (by rw [he, h, mul_zero])
  unfold jetDegree at hd hi
  rw [he, degreeOf_mul_eq hF hS] at hd
  omega

private theorem cNr_6978 (i : Fin 3) {F : Equation} (hF : Prime F)
    (hsep : ¬ F ∣ separant F i) (a : ℕ) (ha : a < ringChar K)
    {S : Equation} (hS : ¬ F ∣ S) :
    ¬ F ∣ jetDerivative (F ^ a * S) i a := by
  induction a generalizing S with
  | zero => simpa only [pow_zero, one_mul, jetDerivative_zero] using hS
  | succ a ih =>
    let V := ((a + 1 : ℕ) : Equation) * (separant F i * S) + F * separant S i
    have hstep : separant (F ^ (a + 1) * S) i = F ^ a * V := by
      rw [separant, pderiv_mul, pderiv_pow, Nat.add_sub_cancel, pow_succ F a]
      dsimp only [V, separant]
      ring
    have hu : IsUnit ((a + 1 : ℕ) : Equation) := by
      rw [← map_natCast (C : K →+* Equation)]
      exact (isUnit_iff_ne_zero.mpr
        (natCast_ne_zero_of_ringChar_eq_zero_or_lt (Or.inr ha) (Nat.succ_pos _) le_rfl)).map C
    have hV : ¬ F ∣ V := by
      intro hd
      have h := (dvd_add_left (dvd_mul_right F (separant S i))).mp hd
      exact (hF.dvd_or_dvd (hu.dvd_mul_left.mp h)).elim hsep hS
    rw [jetDerivative_eq_iterate, Function.iterate_succ_apply]
    change ¬ F ∣ jetDerivative (separant (F ^ (a + 1) * S) i) i a
    rw [hstep]
    exact ih (Nat.lt_of_succ_lt ha) hV

private theorem exact_power_6978 {F R : Equation} {l : ℕ}
    (h : ¬ F ^ l ∣ R) : ∃ a < l, F ^ a ∣ R ∧ ¬ F ^ (a + 1) ∣ R := by
  induction l with
  | zero => exact (h (by rw [pow_zero]; exact one_dvd _)).elim
  | succ a ih =>
    by_cases hd : F ^ a ∣ R
    · exact ⟨a, Nat.lt_succ_self a, hd, h⟩
    · obtain ⟨b, hb, hdiv, hnext⟩ := ih hd
      exact ⟨b, hb.trans (Nat.lt_succ_self a), hdiv, hnext⟩

theorem c3_6978 :
    ∀ (F R : Equation) (l : ℕ), Irreducible F → 0 < jetTotalDegree F →
      jetTotalDegree F ≤ smallCaps.B → R ∈ P5_8_3.nativeBand donorCaps →
      (∀ (i : Fin 3) (r : ℕ), r < l → F ∣ jetDerivative R i r) → F ^ l ∣ R := by
  intro F R l hF hpos hsmall hband hderiv
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, 0 < jetDegree F i := by
    by_contra! hn
    have hw := jetTotalDegree_le_mul F hn
    simp only [Nat.mul_zero] at hw
    exact (Nat.not_lt_of_ge hw) hpos
  have hchar : ringChar K = p := ringChar.eq K p
  have hf : jetDegree F i < ringChar K := by
    rw [hchar]
    exact (jetDegree_le_total F i).trans_lt (hsmall.trans_lt (by decide))
  have hr : jetDegree R i < ringChar K := by
    rw [hchar]
    exact (jetDegree_le_total R i).trans_lt ((mem_nativeBand.mp hband).1.trans_lt (by decide))
  by_contra hnot
  obtain ⟨a, hal, ⟨S, hRS⟩, hnext⟩ := exact_power_6978 hnot
  have hR : R ≠ 0 := by
    rintro rfl
    exact hnot (dvd_zero _)
  have hS : S ≠ 0 := fun h => hR (by rw [hRS, h, mul_zero])
  have hquot : ¬ F ∣ S := by
    rintro ⟨U, rfl⟩
    exact hnext ⟨U, hRS.trans (by rw [pow_succ F a, mul_assoc])⟩
  have hdeg : jetDegree R i = a * jetDegree F i + jetDegree S i := by
    rw [hRS]
    simp only [jetDegree, degreeOf_mul_eq (pow_ne_zero _ hF.ne_zero) hS,
      degreeOf_pow_eq _ _ _ hF.ne_zero]
  have ha : a ≤ jetDegree R i := by
    rw [hdeg]
    calc
      a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * jetDegree F i := Nat.mul_le_mul_left a hi
      _ ≤ _ := Nat.le_add_right _ _
  exact cNr_6978 i hF.prime (separant_not_dvd_6978 hF.ne_zero hi hf)
    a (ha.trans_lt hr) hquot (hRS ▸ hderiv i a hal)

end
end Koala6978.ProfileList
end Divisibility6978

section ChartGeometry6978
set_option autoImplicit true
set_option synthInstance.maxHeartbeats 400000
namespace Koala6978.ProfileList
noncomputable section
open i4 P5_8 P5_8_5 MvPolynomial
open aFz (GS aIz bJy)
open scoped BigOperators

private theorem ab6_6978 (L R : BL 2) :
    ke L R = Ideal.span {L} ⊔ Ideal.span {R} := by
  simp only [ke, ← Ideal.span_union, Set.singleton_union]

private theorem cancel_cut_6978 {L R x : BL 2} (h : IsRelPrime L R)
    (hx : R * x ∈ Ideal.span {L}) : x ∈ Ideal.span {L} :=
  Ideal.mem_span_singleton.mpr (h.dvd_of_dvd_mul_left (Ideal.mem_span_singleton.mp hx))

private theorem bDL_6978 {L R : BL 2} (hrel : IsRelPrime L R) :
    Function.Injective (LinearMap.mulLeft nU (Ideal.Quotient.mk (Ideal.span {L}) R)) := by
  intro x y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk (Ideal.span {L}) R * Ideal.Quotient.mk (Ideal.span {L}) a =
    Ideal.Quotient.mk (Ideal.span {L}) R * Ideal.Quotient.mk (Ideal.span {L}) b at h
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (cancel_cut_6978 hrel h)

theorem component_count_6978 {L R : BL 2} (hL : L ≠ 0)
    (hrel : IsRelPrime L R) (F : ProperCharts6978 L R) :
    F.count ≤ L.totalDegree * R.totalDegree := by
  classical
  by_cases he : F.count = 0
  · simp [he]
  let I : Ideal (BL 2) := Ideal.span {L}
  have hI : I ≠ ⊤ := by
    have hF := F.minimal ⟨0, Nat.pos_of_ne_zero he⟩
    rw [ab6_6978] at hF
    intro ht
    exact hF.isPrime.ne_top (top_le_iff.mp (ht ▸ le_sup_left.trans hF.le))
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hL hI
  rw [Nat.card_fin] at hd
  change (affineHilbertPolynomial I).natDegree + 1 = 3 at hd
  have hdI : (affineHilbertPolynomial I).natDegree = 2 := by omega
  have hpure (P : Ideal (BL 2)) (hP : P ∈ (ke L R).minimalPrimesFinset) :
      (affineHilbertPolynomial P).natDegree = 1 :=
    dOy hL hrel (Ideal.mem_minimalPrimesFinset.mp hP)
  have hsum := principalCut_sum_factorial_mul_leadingCoeff_minimalPrimes_le (bDL_6978 hrel)
    (le_rfl : R.totalDegree ≤ R.totalDegree) (fun P hP => by
      change _ = (affineHilbertPolynomial I).natDegree - 1
      rw [hpure P (by rwa [ab6_6978]), hdI])
  rw [← ab6_6978, mul_assoc] at hsum
  change _ ≤ (R.totalDegree : ℚ) * affineDegree I at hsum
  rw [affineDegree_span_singleton hL, mul_comm] at hsum
  have hs : (∑ P ∈ (ke L R).minimalPrimesFinset, affineDegree P) ≤
      (L.totalDegree : ℚ) * R.totalDegree := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun P hP => ?_) hsum
    rw [affineDegree, hpure P hP, hdI]
  have hunit (i : Fin F.count) : (1 : ℚ) ≤ affineDegree (F.component i) := by
    obtain ⟨z, hz⟩ := linear_degree_integral _ (dOy hL hrel (F.minimal i))
    have hpos := affineDegree_pos (F.minimal i).isPrime.ne_top
    rw [hz] at hpos ⊢
    exact_mod_cast (Int.add_one_le_of_lt (show 0 < z by exact_mod_cast hpos))
  have hb : (F.count : ℚ) ≤ (L.totalDegree : ℚ) * R.totalDegree := by
    calc
      _ = ∑ _ : Fin F.count, (1 : ℚ) := by simp
      _ ≤ ∑ i, affineDegree (F.component i) := Finset.sum_le_sum fun i _ => hunit i
      _ = ∑ P ∈ Finset.univ.image F.component, affineDegree P :=
        (Finset.sum_image F.distinct.injOn).symm
      _ ≤ ∑ P ∈ (ke L R).minimalPrimesFinset, affineDegree P :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro P hP
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
          exact Ideal.mem_minimalPrimesFinset.mpr (F.minimal i)) (fun P _ _ => affineDegree_nonneg P)
      _ ≤ _ := hs
  exact_mod_cast hb

private def Bt_6978 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T) :
    (BL 2 ⧸ P) →ₐ[nU] nU :=
  Ideal.Quotient.liftₐ P (aeval y) fun q hq => hy.1 q hq

private def amk_6978 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T) :
    VF P T →ₐ[nU] nU :=
  IsLocalization.Away.liftAlgHom (f := Bt_6978 hy)
    (Ideal.Quotient.mk P T.denominator) (isUnit_iff_ne_zero.mpr hy.2)

private theorem aII_6978 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T)
    (q : BL 2) : amk_6978 hy (localize P T q) = eval y q :=
  IsLocalization.Away.lift_eq (g := (Bt_6978 hy).toRingHom)
    (Ideal.Quotient.mk P T.denominator) (isUnit_iff_ne_zero.mpr hy.2)
    (Ideal.Quotient.mk P q)

private theorem bfV_6978 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T)
    (q : jo) : amk_6978 hy (qR P T q) = eval (T.output y) q := by
  have hu := congrArg (amk_6978 hy) (cKm P T)
  rw [map_mul, aII_6978, map_one] at hu
  have hi : amk_6978 hy (aOc P T) = (eval y T.denominator)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hy.2).mpr ((mul_comm _ _).trans hu)
  have h : (amk_6978 hy).comp (qR P T) = aeval (T.output y) := by
    apply MvPolynomial.algHom_ext
    intro i
    change amk_6978 hy (qR P T (MvPolynomial.X i)) = aeval (T.output y) (MvPolynomial.X i)
    rw [qR, aeval_X, map_mul, aII_6978, hi, aeval_X, Chart.output, div_eq_mul_inv]
  exact DFunLike.congr_fun h q

private theorem cMz_6978 {P : Ideal (BL 2)} {T : Chart 2} [P.IsPrime]
    (hD : T.denominator ∉ P) {z : VF P T}
    (hz : ∀ y (hy : y ∈ chartOpen P T), amk_6978 hy z = 0) : z = 0 := by
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj
    (Ideal.Quotient.mk P T.denominator) z
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  change z * localize P T T.denominator ^ m = localize P T q at ha
  have hq : q ∈ P := by
    have hmul : T.denominator * q ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := nU) P]
      intro y hy
      change eval y (T.denominator * q) = 0
      by_cases hyD : eval y T.denominator = 0
      · rw [map_mul, hyD, zero_mul]
      · have hy' : y ∈ chartOpen P T := ⟨hy, hyD⟩
        have he := congrArg (amk_6978 hy') ha
        rw [map_mul, map_pow, aII_6978, aII_6978, hz y hy', zero_mul] at he
        rw [map_mul, ← he, mul_zero]
    exact (‹P.IsPrime›.mem_or_mem hmul).resolve_left hD
  have hq0 : localize P T q = 0 := by
    change algebraMap (BL 2 ⧸ P) (VF P T)
      (Ideal.Quotient.mk P q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
  rw [hq0] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit (S := VF P T)
    (Ideal.Quotient.mk P T.denominator)).pow m).mul_right_cancel
      (ha.trans (zero_mul _).symm)

private def KT_6978 (j : ℕ) : jo :=
  ∑ i : Fin k, C ((i.val.choose j : nU) * center ^ (i.val - j)) * MvPolynomial.X i

private theorem d2w_6978 (y : Fin k → nU) (j : ℕ) :
    eval y (KT_6978 j) = awb y j := by
  simp [KT_6978, awb]

private theorem dH7_6978 {P : Ideal (BL 2)} {T : Chart 2}
    (hT : ∀ y ∈ chartOpen P T, ∀ j : Fin 3, awb (T.output y) j.val = y j) [P.IsPrime]
    (hD : T.denominator ∉ P) :
    (qR P T).comp (aeval fun j : Fin 3 => KT_6978 j.val) = localize P T := by
  apply MvPolynomial.algHom_ext
  intro j
  change qR P T (aeval (fun j : Fin 3 => KT_6978 j.val) (MvPolynomial.X j)) =
    localize P T (MvPolynomial.X j)
  rw [aeval_X, ← sub_eq_zero]
  apply cMz_6978 hD
  intro y hy
  rw [map_sub, bfV_6978 hy, aII_6978 hy, d2w_6978, eval_X, hT y hy j, sub_self]

theorem enK_6978 {L R : BL 2} (F : ProperCharts6978 L R) (i : Fin F.count) :
    (F.ideal i).IsPrime ∧
      (affineHilbertPolynomial (F.ideal i)).natDegree =
        (affineHilbertPolynomial (F.component i)).natDegree := by
  let P := F.component i
  let T := F.bY i
  let : P.IsPrime := (F.minimal i).isPrime
  have hD : T.denominator ∉ P := F.den_reg i
  have hne : Ideal.Quotient.mk P T.denominator ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hD
  let : IsDomain (VF P T) := Localization.Away.isDomain hne
  have hreg := (IsRegular.of_ne_zero hne).1
  change (vanishingIdeal nU (T.output '' chartOpen P T)).IsPrime ∧
    (affineHilbertPolynomial (vanishingIdeal nU (T.output '' chartOpen P T))).natDegree =
      (affineHilbertPolynomial P).natDegree
  rw [bHO hD]
  refine ⟨RingHom.ker_isPrime _, le_antisymm ?_ ?_⟩
  · let E := awayPresentationEquiv P T.denominator
    exact (natDegree_affineHilbertPolynomial_le_of_injective
      (E.symm.toAlgHom.comp (Ideal.kerLiftAlg (qR P T)))
      (E.symm.injective.comp (Ideal.kerLiftAlg_injective (qR P T)))).trans
      (natDegree_affineHilbertPolynomial_awayPresentationIdeal_le P T.denominator)
  · exact natDegree_affineHilbertPolynomial_le_of_away_range P T.denominator hreg
      (qR P T)
      (fun q => ⟨_, DFunLike.congr_fun (dH7_6978 (F.recover i) hD) q⟩) le_rfl

private abbrev kA6978 (m : ℕ) :=
  GS (m * chartCaps.B) (m * chartCaps.J) (m * chartCaps.C)

private theorem band_mul_6978 {m n : ℕ} {p q : BL 2}
    (hp : p ∈ kA6978 m) (hq : q ∈ kA6978 n) : p * q ∈ kA6978 (m + n) := by
  simpa only [kA6978, Nat.add_mul] using bJy hp hq

private theorem one_band_zero_6978 : (1 : BL 2) ∈ kA6978 0 := by
  have hw : weightedTotalDegree Fin.val (1 : BL 2) = 0 := by
    rw [← C_1, weightedTotalDegree_C]
  exact aIz.mpr ⟨totalDegree_one.le, hw.le, (degreeOf_one _).le⟩

private theorem chart_rank_6978 {L R : BL 2} (F : ProperCharts6978 L R)
    (i : Fin F.count) (m : ℕ) :
    affineHilbertFunction (F.ideal i) m ≤
      Module.finrank nU (aEl (F.component i) chartCaps m) := by
  let P := F.component i
  let T := F.bY i
  let : P.IsPrime := (F.minimal i).isPrime
  change affineHilbertFunction (vanishingIdeal nU (T.output '' chartOpen P T)) m ≤ _
  rw [bHO (F.den_reg i)]
  let j := IsScalarTower.toAlgHom nU (BL 2 ⧸ P) (VF P T)
  let δ := localize P T T.denominator
  have hδ : IsUnit δ :=
    IsLocalization.Away.algebraMap_isUnit (S := VF P T)
      (Ideal.Quotient.mk P T.denominator)
  let y (a : Fin k) := localize P T (T.numerator a) * aOc P T
  have hy (a : Fin k) : δ * y a = localize P T (T.numerator a) := by
    change localize P T T.denominator * (localize P T (T.numerator a) * aOc P T) = _
    rw [mul_left_comm _ (localize P T (T.numerator a)), cKm, mul_one]
  let V (n : ℕ) := (aEl P chartCaps n).map j.toLinearMap
  let W (n : ℕ) := (V n).comap (LinearMap.mulLeft nU (δ ^ n))
  have hW (n : ℕ) (z : VF P T) :
      z ∈ W n ↔ ∃ p ∈ kA6978 n, localize P T p = δ ^ n * z := by
    change δ ^ n * z ∈ V n ↔ _
    simp only [V, aEl, ← Submodule.map_comp, ← AlgHom.comp_toLinearMap,
      Submodule.mem_map, AlgHom.toLinearMap_apply, localize, j]
  have hD : T.denominator ∈ kA6978 1 := by
    rw [kA6978, Nat.one_mul, Nat.one_mul, Nat.one_mul]
    exact aIz.mpr (F.bands i).1
  have hN (a : Fin k) : T.numerator a ∈ kA6978 1 := by
    rw [kA6978, Nat.one_mul, Nat.one_mul, Nat.one_mul]
    exact aIz.mpr ((F.bands i).2 a)
  have hpow (n : ℕ) : T.denominator ^ n ∈ kA6978 n := by
    induction n with
    | zero => simpa only [pow_zero] using one_band_zero_6978
    | succ n ih => rw [pow_succ]; exact band_mul_6978 ih hD
  have hmono : Monotone W := by
    intro n l hnl z hz
    obtain ⟨p, hp, he⟩ := (hW _ _).mp hz
    refine (hW _ _).mpr ⟨T.denominator ^ (l - n) * p, ?_, ?_⟩
    · simpa only [Nat.sub_add_cancel hnl] using band_mul_6978 (hpow (l - n)) hp
    · rw [map_mul, map_pow, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hnl]
  have hmul (a : Fin k) (n : ℕ) (z : VF P T) (hz : z ∈ W n) :
      y a * z ∈ W (n + 1) := by
    obtain ⟨p, hp, he⟩ := (hW _ _).mp hz
    refine (hW _ _).mpr ⟨p * T.numerator a, band_mul_6978 hp (hN a), ?_⟩
    rw [map_mul, he, ← hy a, pow_succ]
    ac_rfl
  have h0 : (1 : VF P T) ∈ W 0 :=
    (hW _ _).mpr ⟨1, one_band_zero_6978, by simp⟩
  let Q := RingHom.ker (qR P T).toRingHom
  let ι : (jo ⧸ Q) →ₐ[nU] VF P T := Ideal.kerLiftAlg (qR P T)
  have hmem (x : quotientDegreeLE Q m) : δ ^ m * ι x.val ∈ V m := by
    obtain ⟨p, hp, he⟩ := mem_quotientDegreeLE.mp x.property
    change ι x.val ∈ W m
    rw [← he]
    change aeval y p ∈ W m
    simpa only [Nat.one_mul] using aeval_mem_of_forall_mul_mem y hmono h0 hmul hp
  let f : quotientDegreeLE Q m →ₗ[nU] V m :=
    (((LinearMap.mulLeft nU (δ ^ m)).comp ι.toLinearMap).domRestrict
      (quotientDegreeLE Q m)).codRestrict (V m) hmem
  have hf : Function.Injective f := by
    intro x z hxz
    have h : δ ^ m * ι x.val = δ ^ m * ι z.val := congrArg Subtype.val hxz
    exact Subtype.ext (Ideal.kerLiftAlg_injective (qR P T) ((hδ.pow m).mul_left_cancel h))
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (Submodule.finrank_map_le _ _)

private theorem component_ranks_6978 {L R : BL 2} (F : ProperCharts6978 L R) :
    ∃ shift : ℕ, ∀ m : ℕ,
      (∑ i, Module.finrank nU (aEl (F.component i) chartCaps m)) ≤
        Module.finrank nU (aEl (ke L R) chartCaps (m + shift)) := by
  classical
  obtain ⟨s, hs⟩ := Ideal.exists_separators_of_pairwise_not_le
    (fun i => (F.minimal i).isPrime) (fun i j hij =>
      Ideal.not_le_of_mem_minimalPrimes (F.minimal i) (F.minimal j) (fun h => hij (F.distinct h)))
  let cost (i : Fin F.count) :=
    (s i).totalDegree + (s i).weightedTotalDegree Fin.val + (s i).degreeOf (Fin.last 2)
  let shift := ∑ i, cost i
  obtain ⟨hc, hj, hb⟩ := A9_6978
  have hJ : 0 < chartCaps.J := by omega
  have hB : 0 < chartCaps.B := by omega
  have hsBand (i : Fin F.count) : s i ∈ kA6978 shift := by
    have hcost : cost i ≤ shift :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change (s i).totalDegree + (s i).weightedTotalDegree Fin.val +
      (s i).degreeOf (Fin.last 2) ≤ shift at hcost
    exact aIz.mpr
      ⟨(show (s i).totalDegree ≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hB),
       (show (s i).weightedTotalDegree Fin.val ≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hJ),
       (show (s i).degreeOf (Fin.last 2) ≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hc)⟩
  refine ⟨shift, fun m => ?_⟩
  let U (i : Fin F.count) := aEl (F.component i) chartCaps m
  let V := aEl (ke L R) chartCaps (m + shift)
  let q := LinearMap.pi fun i => (Ideal.Quotient.factorₐ nU (F.minimal i).le).toLinearMap
  let f : ((i : Fin F.count) → U i) →ₗ[nU] ((i : Fin F.count) → BL 2 ⧸ F.component i) :=
    LinearMap.pi fun i =>
      (LinearMap.mulLeft nU (Ideal.Quotient.mk (F.component i) (s i))).comp
        ((U i).subtype.comp (LinearMap.proj i))
  have hf : Function.Injective f := by
    intro x y he
    funext i
    let : (F.component i).IsPrime := (F.minimal i).isPrime
    have hne : Ideal.Quotient.mk (F.component i) (s i) ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp (fun h => (hs i i).mp h rfl)
    exact Subtype.ext (mul_left_cancel₀ hne (congrFun he i))
  have hmem (x : (i : Fin F.count) → U i) : f x ∈ V.map q := by
    have hr (i : Fin F.count) :
        ∃ p ∈ kA6978 m, Ideal.Quotient.mk (F.component i) p = (x i).val :=
      Submodule.mem_map.mp (x i).property
    choose p hp he using hr
    refine Submodule.mem_map.mpr
      ⟨Ideal.Quotient.mk (ke L R) (∑ j, p j * s j),
       Submodule.mem_map.mpr ⟨_, Submodule.sum_mem _ fun j _ => band_mul_6978 (hp j) (hsBand j), rfl⟩, ?_⟩
    funext i
    change Ideal.Quotient.mk (F.component i) (∑ j, p j * s j) =
      Ideal.Quotient.mk (F.component i) (s i) * (x i).val
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_mul, he, mul_comm]
    · intro j _ hji
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((F.component i).mul_mem_left _ ((hs j i).mpr hji))
    · simp
  have (i : Fin F.count) : Module.Free nU (U i) := Module.Free.of_divisionRing nU _
  change (∑ i, Module.finrank nU (U i)) ≤ Module.finrank nU V
  rw [← Module.finrank_pi_fintype]
  exact (LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hmem)
    (fun _ _ he => hf (congrArg Subtype.val he))).trans (Submodule.finrank_map_le q V)

theorem qIWmIFe_6978 {L R : BL 2} (F : ProperCharts6978 L R) :
    ∃ shift : ℕ, ∀ m : ℕ,
      (∑ i, affineHilbertFunction (F.ideal i) m) ≤
        Module.finrank nU (aEl (ke L R) chartCaps (m + shift)) := by
  obtain ⟨shift, hs⟩ := component_ranks_6978 F
  exact ⟨shift, fun m => (Finset.sum_le_sum fun i _ => chart_rank_6978 F i m).trans (hs m)⟩

end
end Koala6978.ProfileList
end ChartGeometry6978
end Z6978KListDefs

end Merged_KListDefs6978

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false
-- Source: ProximityPrize.SubmissionLower.ProfileListCompanion
section Z6978KListCompanion
set_option autoImplicit true
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000

namespace Koala6978.ProfileList
noncomputable section
open i4 PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation caps bo8 donorCaps Gq tariffShape)
open scoped Polynomial BigOperators

def DonorSurplus (w:Node→K) :Prop :=
  Vv A bo8 w+donorMargin≤Fintype.card (apU A bo8)
structure Allocation (a :Jn) :Prop where
  total:a.B≤90
  index :a.J≤28
  top:a.C≤12
  top_total:a.C≤a.B
  top_index :2*a.C≤a.J
  index_total:a.J≤a.B+a.C
  capacity :0<a.B→donorMargin≤(gap A+2)*Gq a
structure Companion (Q:Equation) (w:Node→K) where
  common :Equation
  common_ne :common≠0
  allocation :Allocation (caps common)
  jO:Equation
  leftNative :Equation
  azo:Q=jO*leftNative
  removed_support : ∃ l:ℕ,apQ.initial jO∣apQ.initial common^l
  right:BL 2
  right_ne :right≠0
  coprime :IsRelPrime (apQ.initial leftNative) right
  left_band : let s := (smallCaps.wD (caps common)).repair
              apQ.initial leftNative∈aFz.GS s.B s.J s.C
  right_band : let s := (donorCaps.wD (caps common)).repair
               right∈aFz.GS s.B s.J s.C
  roots : ∀ f∈close A w,differentialSpecialization common f≠0 →
    MvPolynomial.eval (apQ.ahT f) (apQ.initial leftNative)=0 ∧
    MvPolynomial.eval (apQ.ahT f) right=0
def Companion.left {Q:Equation} {w:Node→K} (d:Companion Q w) :=
  apQ.initial d.leftNative

end
end Koala6978.ProfileList

open _root_ renaming Fin.sum_univ_succ → zCS, Int.reduceAdd → z10, Int.reduceDiv → zS8, Int.reduceMod → z6y, Int.reduceSub → zci, MvPolynomial.eval → zY9, Nat.add_le_add_left → z3b, Nat.sub_le_sub_right → zIu, Polynomial → zM1, Polynomial.C → z1z, Polynomial.coeff_C → zFI, RingHom.injective → zyB, Submodule.subset_span → zBO
section
set_option autoImplicit true
namespace Koala6978.ProfileList
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative gR
open aR (ao embed extend af jet Z8 wU)
open i4 (K Node node N gap close)
open P5_8 (bo8 Equation)
open P5_8_3 (rows)
open anj (line bdm bfX)
open bzr (cX8)
open qC8CERb (coeffForm specialize Yw shift_jetDerivative coeff_iterate_zero atJet_eq_const)
def lastCut:ℕ:=bo8.m*A - 1
def step:ℕ:=gap A+2
private def Bounded (F:zM1 (Polynomial ao)) (b:ℕ) :Prop :=
  ∀ j,(F.coeff j).natDegree≤b+step*j
private theorem afg {F G:zM1 (Polynomial ao)} {a b:ℕ}
    (hF:Bounded F a) (hG:Bounded G b) :Bounded (F*G) (a+b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum,Nat.mul_add]
  omega
private theorem aCs (f :(Polynomial ao)) {a :ℕ} (hf :f.natDegree≤a) :
    Bounded (z1z f) a := by
  intro j
  by_cases h:j=0
  · simpa [h] using hf
  · simp [zFI,h]
private theorem bmr {ι:Type*} (s :Finset ι)
    (f :ι→zM1 (Polynomial ao)) (b:ι→ℕ) (hf : ∀ i∈s,Bounded (f i) (b i)) :
    Bounded (∏ i∈s,f i) (∑ i∈s,b i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using aCs (1 :(Polynomial ao)) (a :=0) (by simp)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact afg (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk=>hf k (Finset.mem_insert_of_mem hk))
private theorem aMs {f :zM1 (Polynomial ao)} {b:ℕ} (hf :Bounded f b) (n:ℕ) :
    Bounded (f^n) (b*n) := by
  induction n with
  | zero=>simpa using aCs (1 :(Polynomial ao)) (a :=0) (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact afg ih hf
private abbrev weight (i:Fin 3) :ℕ:=N - i.val
private theorem avr (P:af 3) (S U:(Polynomial ao)) (T:ℕ)
    (hP : ∀ e∈P.support,(P.coeff e).natDegree+e.sum (fun i k=>weight i*k)≤T)
    (hS:S.natDegree≤N) (hU:U.natDegree≤A+2) (j:ℕ) :
    ((line P S U).coeff j).natDegree≤T+step*j:= by
  let F (i:Fin 3) :zM1 (Polynomial ao) :=
    z1z (jet S i)+Polynomial.C (jet U i)*Polynomial.X
  have hF (i:Fin 3) :Bounded (F i) (weight i) := by
    intro k
    have hs : (jet S i).natDegree≤weight i :=
      (natDegree_hasseDeriv_le S i.val).trans (zIu hS _)
    have hu: (jet U i).natDegree≤weight i+step:= by
      refine (natDegree_hasseDeriv_le U i.val).trans ((zIu hU _).trans ?_)
      have hi:=i.isLt
      change 179654 - i.val≤(131071 - i.val)+48583
      omega
    change ((z1z (jet S i)+Polynomial.C (jet U i) *
      Polynomial.X).coeff k).natDegree≤weight i+step*k
    rw [Polynomial.coeff_add,zFI,Polynomial.coeff_C_mul_X]
    by_cases h0:k=0
    · simpa [h0] using hs
    · by_cases h1 :k=1
      · simpa [h1] using hu
      · simp [h0,h1]
  unfold line
  rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hterm :=afg (aCs (P.coeff m) le_rfl)
    (bmr m.support (fun i=>F i^m i) (fun i=>weight i*m i)
      (fun i _=>aMs (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)
set_option maxRecDepth 12000 in
theorem paid_root {w:Node→K} {T:ℕ} {R:Equation} {i:Fin 3} {r :ℕ}
    (hR:R∈rows w T) (hcut:T+r*step≤lastCut) {f :(Polynomial K)}
    (hf :f∈close A w) :differentialSpecialization (jetDerivative R i r) f=0:= by
  classical
  let P:=coeffForm (MvPolynomial.map embed R)
  let S:=extend f
  have hS:S.natDegree≤N := by
    apply Polynomial.natDegree_map_le.trans
    by_cases h:f=0
    · simp [h]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).2 hf.1)
  obtain ⟨s,hsub,hs⟩:=Finset.exists_subset_card_eq hf.2
  let x (k :Node) :ao:=embed (node k)
  let L:=mL x s
  have horder :wU P S (r+1) := by
    apply bfX P S L (S8 x s).ne_zero
    intro V hV j hj
    have hU: (L*V).natDegree≤A+2 :=
      natDegree_mul_le.trans (by
        change (mL x s).natDegree+V.natDegree≤A+2
        rw [ZQ,hs]
        exact z3b hV _)
    have hd: ((line P S (L*V)).coeff j).natDegree<bo8.m*s.card:= by
      have hle :T+step*j≤lastCut:= by
        rw [Nat.mul_comm r step] at hcut
        exact (z3b (Nat.mul_le_mul_left step (Nat.lt_succ_iff.mp hj)) T).trans hcut
      rw [hs]
      exact ((avr P S _ T (Yw hR) hS hU j).trans hle).trans_lt
        (Nat.sub_lt (Nat.mul_pos (by decide :0<bo8.m) (by decide :0<A)) Nat.one_pos)
    have hx :Function.Injective x :=(zyB embed).comp node.injective
    apply cX8 _ s x hx bo8.m _ j hd
    intro k hk c
    have hhit :=(Finset.mem_filter.mp (hsub hk)).2
    have hag: (S+c•(L*V)).eval (x k)=embed (w k) := by
      have hL:L.eval (x k)=0:=arK x s k hk
      rw [eval_add,eval_smul,eval_mul,hL,zero_mul,smul_zero,add_zero]
      change (f.map embed).eval (embed (node k))= _
      rw [eval_map,eval₂_hom,hhit]
    have hr :R ∈ ⨅ k :Node,(localConstraintAt (d:=2) bo8.m (node k) (w k)).ker :=hR.2
    have hc:SatisfiesLocalConstraints bo8.m (node k) (w k) R :=
      ((Submodule.mem_iInf _).mp hr k)
    rw [bdm,specialize]
    exact X_sub_C_pow_dvd_differentialSpecialization_of_contact _ _ _ _ hag
      (hc.map embed _ _ _ _)
  apply (Polynomial.map_injective embed (zyB embed))
  rw [map_differentialSpecialization,Polynomial.map_zero,← specialize,atJet_eq_const,
    shift_jetDerivative]
  apply coeff_iterate_zero i (Z8 P S) (D:=r+1) _ r 0 (by simp)
  intro e he
  by_contra hne
  exact (not_le_of_gt he) (horder e (MvPolynomial.mem_support_iff.mpr hne))
end
end Koala6978.ProfileList
end
section
set_option autoImplicit true
namespace Koala6978.ProfileList
noncomputable section
open i4 PolynomialDifferential MvPolynomial Finset ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark UniqueFactorizationMonoid
open P5_8 (Equation bo8 donorCaps donor_shape Jn caps Gq)
open P5_8_3 (rows nativeBand dM powerCaps layerBound layerCost mem_nativeBand actual_caps initial_caps repair_band c54)
open scoped Polynomial BigOperators
open P5_8_3 (mem_rows derivative_band initial_mul)
open P5_8_3 (cofactor_eq group_cutoffs)
open qmRQvQa (matrix_dimension)
open qmRQvQa (S6 telescope caps_pow)
set_option maxHeartbeats 500000
set_option maxRecDepth 1800
private def necessary (w:Node→K) :Set Equation :=
  {P | ∃ (T:ℕ) (R:Equation) (i:Fin 3) (r :ℕ),
    R∈rows w T∧T+r*step≤lastCut∧P=jetDerivative R i r}
private def necessarySpace (w:Node→K) :Submodule K Equation :=
  Submodule.span K (necessary w)
private def powerAt (T:ℕ) :ℕ:=(lastCut - T)/step+1
private theorem choose_row {w:Node→K} {Q:Equation} (hQ:ato small Q)
    (hnonzero : ∃ P∈necessarySpace w,P≠0) :
    ∃ P∈necessarySpace w,P≠0 ∧
      ∀ F:Equation,Irreducible F→F∣Q→0<jetTotalDegree F→F∣P →
        ∀ R∈necessarySpace w,F∣R:= by
  classical
  let S:=necessarySpace w
  let _:StrongNormalizationMonoid Equation :=UniqueFactorizationMonoid.strongNormalizationMonoid
  let factors :=normalizedFactors Q
  let bad:=factors.toFinset.filter
    (fun F=>0<jetTotalDegree F ∧ ∃ R∈S,¬ F∣R)
  have hprod: (∏ F∈bad,F)∣Q :=
    ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Multiset.toFinset_prod_dvd_prod factors)).trans (prod_normalizedFactors hQ.1).dvd
  have hcard:bad.card≤90:= calc
    bad.card = ∑ _F∈bad,(1 :ℕ) := by simp
    _ ≤ ∑ F∈bad,jetTotalDegree F :=
      Finset.sum_le_sum fun F hF=>(Finset.mem_filter.mp hF).2.1
    _≤jetTotalDegree Q :=
      sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight bad id hQ.1 hprod
    _≤90:=hQ.2.1
  have hfield :90≤Nat.card K:= by
    rw [Nat.card_eq_fintype_card]
    exact (show 90≤Fintype.card Node by rw [IRSProfile.card_index]; decide).trans
      (Fintype.card_le_of_injective node node.injective)
  let blocked (F:Equation) :Submodule K S :=
    ((Ideal.span ({F} : Set Equation)).restrictScalars K).comap S.subtype
  have hmem (F:Equation) (R:S) :R∈blocked F↔F∣(R:Equation) :=
    Ideal.mem_span_singleton
  have hpick : ∃ P:S,(P:Equation)≠0 ∧ ∀ F∈bad,¬ F∣(P:Equation) := by
    rcases bad.eq_empty_or_nonempty with hbad | ⟨F,hF⟩
    · obtain ⟨P,hP,hP0⟩:=hnonzero
      exact ⟨⟨P,hP⟩,hP0,by simp [hbad]⟩
    · have hproper (G:Equation) (hG:G∈bad) :blocked G ≠ ⊤ := by
        obtain ⟨R,hR,hnd⟩:=(Finset.mem_filter.mp hG).2.2
        intro he
        exact hnd ((hmem G ⟨R,hR⟩).mp (he ▸ Submodule.mem_top))
      obtain ⟨P,hP⟩:=Submodule.exists_forall_notMem_of_card_le bad blocked hproper
        (hcard.trans hfield)
      have hav (G:Equation) (hG:G∈bad) : ¬ G∣(P:Equation) :=
        fun hd=>hP G hG ((hmem G P).mpr hd)
      exact ⟨P,fun hz=>hav F hF (hz ▸ dvd_zero F),hav⟩
  obtain ⟨P,hP0,hP⟩:=hpick
  refine ⟨P.val,P.property,hP0,?_⟩
  intro F hF hdQ hdeg hdP R hR
  by_contra hn
  obtain ⟨G,hG,ha⟩:=exists_mem_normalizedFactors_of_dvd hQ.1 hF hdQ
  have hdegG:0<jetTotalDegree G :=
    hdeg.trans_le (weightedTotalDegree_le_of_dvd jetDegreeWeight ha.dvd
      (ne_zero_of_mem_normalizedFactors hG))
  have hbad:G∈bad:=Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr hG,hdegG,R,hR,fun hd=>hn (ha.dvd.trans hd)⟩
  exact hP G hbad (ha.dvd_iff_dvd_left.mp hdP)
private theorem necessary_band (w:Node→K) :necessarySpace w≤nativeBand donorCaps := by
  apply Submodule.span_le.mpr
  rintro P ⟨T,R,i,r,hR,_,rfl⟩
  exact derivative_band ((mem_rows.mp hR).1) i r
private theorem necessary_root {w:Node→K} {P:Equation} (hP:P∈necessarySpace w)
    {f :(Polynomial K)} (hf :f∈close A w) :differentialSpecialization P f=0:= by
  have hle :necessarySpace w≤(differentialSpecializationHom (d:=2) f).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,R,i,r,hR,hp,rfl⟩
    exact paid_root hR hp hf
  exact hle hP
private theorem necessary_nonzero {w:Node→K} (hs :DonorSurplus w) :
    ∃ P∈necessarySpace w,P≠0:= by
  have hp:0<donorMargin:= by decide
  have hr :Vv A bo8 w<Fintype.card (apU A bo8) :=
    (Nat.lt_add_of_pos_right hp).trans_le hs
  obtain ⟨P,hP,hT,hloc⟩:=interpolant donor_shape donor_width w hr
  refine ⟨P,zBO ⟨lastCut,P,0,0,?_,?_,(jetDerivative_zero ..).symm⟩,hP.1⟩
  · exact mem_rows.mpr ⟨mem_nativeBand.mpr hP.2,Nat.le_sub_one_of_lt hT,hloc⟩
  · simp
private theorem bound_cost (a :Jn) (l:ℕ) :layerBound a l≤layerCost a l:= by
  by_cases hf :dM (powerCaps a l) donorCaps
  · simpa only [layerBound,layerCost,ite_eq_left hf] using qfaXGOd.proof (donorCaps.wD (powerCaps a l))
  · simp only [layerBound,layerCost,ite_eq_right hf,le_refl]
private theorem cutoff_cost (a :Jn) (ha :0<a.B) :
    (∑ T∈range (lastCut+1),layerCost a (powerAt T))≤ step*Gq a := by
  rw [cofactor_eq a ha]
  refine group_cutoffs lastCut step (donorCaps.B/a.B) (by decide) (fun i=>layerCost a (i+1)) ?_
  intro i hi
  exact ite_eq_right (fun h=>(Nat.not_succ_le_self i)
    (((Nat.le_div_iff_mul_le ha).mpr h.1).trans hi))
private theorem cutoff_rank (w:Node→K) (G:Equation) (hG:G≠0)
    (hs :DonorSurplus w) (hd : ∀ T≤lastCut,∀ R∈rows w T,G^powerAt T∣R) :
    donorMargin ≤ ∑ T∈range (lastCut+1),layerBound (caps G) (powerAt T) := by
  have h:=matrix_dimension A bo8 donor_shape (by decide) (by decide) w (rows w lastCut)
    (fun _ hc hw hl=>mem_rows.mpr ⟨hc,Nat.le_sub_one_of_lt hw,hl⟩)
  have hdim:=Nat.le_of_add_le_add_left (hs.trans h)
  refine hdim.trans (telescope w lastCut (fun T=>layerBound (caps G) (powerAt T)) ?_)
  intro T hT
  rw [layerBound,← caps_pow G hG]
  exact S6 w T _ (pow_ne_zero _ hG) (hd T hT)
theorem companion_exists (w : Node → K) (Q : Equation) (hQ : ato small Q)
    (hroot : ∀ f ∈ close A w, differentialSpecialization Q f = 0) :
    Nonempty (Companion Q w) := by
  have hs : DonorSurplus w := donor_surplus w
  obtain ⟨P,hP,hPn,havoid⟩:=choose_row hQ (necessary_nonzero hs)
  obtain ⟨d⟩:=qVHZuid.proof Q P hQ.1 hPn
  have hn:d.divisor≠0:= fun hz=>hQ.1 (d.azo.trans (by rw [hz,zero_mul]))
  have hR:d.right≠0:= fun hz=>hPn (d.az7.trans (by rw [hz,mul_zero]))
  have hG:=ne_zero_of_dvd_ne_zero hn d.common_dvd
  have hGQ:d.common∣Q:=d.common_dvd.trans ⟨d.left,d.azo⟩
  have hCaps :dM (caps d.common) smallCaps :=(apQ.eHq hQ hGQ).2
  obtain ⟨hcB,hcJ,hJC⟩:=actual_caps (apQ.initial d.common)
  rw [initial_caps] at hcB hcJ hJC
  have hpower (T:ℕ) (ht:T≤lastCut) (R:Equation) (hR:R∈rows w T) :
      d.common^powerAt T∣R:= by
    apply d.combine
    intro F hF hFQ hFP hpos
    apply c3_6978 F R (powerAt T) hF hpos (apQ.eHq hQ hFQ).2.1 (mem_rows.mp hR).1
    intro i r hr
    have hmul :=(Nat.le_div_iff_mul_le (show 0<step by decide)).mp
      (Nat.le_of_lt_succ (show r<(lastCut - T)/step+1 from hr))
    have hpaid :T+r*step≤lastCut:= by omega
    exact havoid F hF hFQ hpos hFP _ (zBO ⟨T,R,i,r,hR,hpaid,rfl⟩)
  have halloc:Allocation (caps d.common) := by
    refine ⟨hCaps.1,hCaps.2.1,hCaps.2.2,hcB,hcJ,hJC,fun hb => ?_⟩
    exact (cutoff_rank w d.common hG hs hpower).trans
      ((sum_le_sum fun T _=>bound_cost (caps d.common) (powerAt T)).trans (cutoff_cost _ hb))
  have hl:=(congrArg apQ.initial d.azo).trans (initial_mul _ _)
  have hr :=(congrArg apQ.initial d.az7).trans (initial_mul _ _)
  refine ⟨⟨d.common,hG,halloc,d.divisor,d.left,d.azo,d.support,
    apQ.initial d.right,apQ.b6j hR,q0KdFsb.proof _ _ d.coprime,?_,?_,?_⟩⟩
  · apply repair_band
    rw [initial_caps]
    exact c54 hQ.1 d.common_dvd d.azo hQ.2
  · apply repair_band
    rw [initial_caps]
    exact c54 hPn d.common_dvd d.az7 (mem_nativeBand.mp (necessary_band w hP))
  · intro f hf hgf
    have hg:zY9 (apQ.ahT f) (apQ.initial d.common)≠0:= by
      rw [apQ.bHS]
      exact (map_ne_zero_iff _ apQ.bch).mpr hgf
    obtain ⟨l,hd⟩:=d.support
    have hd' := map_dvd (zY9 (apQ.ahT f)) hd
    rw [map_pow] at hd'
    have hdn:=ne_zero_of_dvd_ne_zero (pow_ne_zero l hg) hd'
    have hzL:=congrArg (zY9 (apQ.ahT f)) hl
    have hzR:=congrArg (zY9 (apQ.ahT f)) hr
    rw [apQ.bHS,hroot f hf,map_zero,map_mul] at hzL
    rw [apQ.bHS,necessary_root hP hf,map_zero,map_mul] at hzR
    exact ⟨(mul_eq_zero.mp hzL.symm).resolve_left hdn,(mul_eq_zero.mp hzR.symm).resolve_left hdn⟩
end
end Koala6978.ProfileList
end
end Z6978KListCompanion

end Merged_KListCompanion6978

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z6978KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala6978.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48583 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨28, 0, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 0x6f2af83b8c) (cofactor_zero 28) ?_ (by decide)
  exact emptySum (capRow 28 0)
    +[32,0x2274f35340] +[32,0x1c09f79340] +[32,0x159efbd340] +[32,0xf34001340] +[32,0x8c929c41c] +[32,0x2debb733c] +[31,0x312c3734]
private theorem cutoff_1 : (gap A + 2) * Gq ⟨26, 1, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 0x71857e48d1) (cofactor_index 26 1 (by decide)) ?_ (by decide)
  exact emptySum (capRow 26 1)
    +[32,0x222fbc84b8] +[32,0x1b82e7cdb8] +[32,0x15394466b8] +[32,0xf506e4fb8] +[32,0x9c60188b8] +[32,0x49ee2812f] +[32,0xe168510a] +[16,0x2dae500]
private theorem cutoff_2 : (gap A + 2) * Gq ⟨25, 2, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 0x6f0a00218d) (cofactor_index 25 2 (by decide)) ?_ (by decide)
  exact emptySum (capRow 25 2)
    +[32,0x21cbde7bd0] +[32,0x1a9ec65bd0] +[32,0x14307abbd0] +[32,0xe77fb9bd0] +[32,0x96c48fbd0] +[32,0x5046c0ab1] +[32,0x1757b2fa4] +[26,0x10b4bc28]
private theorem cutoff_3 : (gap A + 2) * Gq ⟨23, 3, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 0x6f7331e56a) (cofactor_index 23 3 (by decide)) ?_ (by decide)
  exact emptySum (capRow 23 3)
    +[32,0x2183ef1248] +[32,0x1a02db5948] +[32,0x138baa7048] +[32,0xe0c385748] +[32,0x972610e48] +[32,0x5ac009548] +[32,0x2a723879a] +[32,0x8d50ca88] +[15,0x1aebc98]
private theorem cutoff_4 : (gap A + 2) * Gq ⟨20, 4, 0⟩ < donorMargin := by
  refine excluded (n := 312) (v := 0x71b865671a) (cofactor_index 20 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 20 4)
    +[32,0x21560b8450] +[32,0x19a3480850] +[32,0x132dbe8c50] +[32,0xdda6f1050] +[32,0x98e599450] +[32,0x62e7e1850] +[32,0x39fdc9c50] +[32,0x1c7752050] +[32,0x8bfcfe58] +[24,0x6bdd642]
private theorem cutoff_5 : (gap A + 2) * Gq ⟨17, 5, 0⟩ < donorMargin := by
  refine excluded (n := 367) (v := 0x70190aaf64) (cofactor_index 17 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 17 5)
    +[32,0x21255bede0] +[32,0x193142d9e0] +[32,0x12a00f35e0] +[32,0xd4fc501e0] +[32,0x91e683de0] +[32,0x5e9fce9e0] +[32,0x3908705e0] +[32,0x1f00a91e0] +[32,0xe68b8de0] +[32,0x520df9e0] +[32,0x1095d5e0] +[15,0x7192c4]
private theorem cutoff_6 : (gap A + 2) * Gq ⟨10, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 0x7209b5c296) (cofactor_index 10 6 (by decide)) ?_ (by decide)
  exact emptySum (capRow 10 6)
    +[32,0x215b88c5b0] +[32,0x19ad1327b0] +[32,0x13350889b0] +[32,0xddbc8ebb0] +[32,0x989b44db0] +[32,0x6272aafb0] +[32,0x39c8c11b0] +[32,0x1d23873b0] +[32,0xb08fd5b0] +[32,0x1ff237b0] +[6,0x22cfb6]
private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 0x6ce2c95f64) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  exact emptySum (capRow 4 7)
    +[32,0x2170641c30] +[32,0x19becd5830] +[32,0x13136f4430] +[32,0xd6bfde030] +[32,0x8c62d2c30] +[32,0x51fb12830] +[32,0x2763dd430] +[32,0xc7873030] +[23,0x10876de4]

private def cutoff : ℕ → ℕ
  | 0 => 28
  | 1 => 26
  | 2 => 25
  | 3 => 23
  | 4 => 20
  | 5 => 17
  | _ => 10

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 6 ∧ b < cutoff j := by
  have hj : j ≤ 6 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 4)
      (show 4 ≤ b by omega) (show 7 ≤ j by omega) cutoff_7
  have hc : (gap A + 2) * Gq ⟨cutoff j, j, 0⟩ < donorMargin := by
    interval_cases j
    all_goals simp only [cutoff]
    · exact cutoff_0
    · exact cutoff_1
    · exact cutoff_2
    · exact cutoff_3
    · exact cutoff_4
    · exact cutoff_5
    · exact cutoff_6
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨23330194, 6946633, 3014577⟩ := by
  have ha : a₀ small = 23330194 := rfl
  have hd : D small = 6946633 := rfl
  have he : e small = 3014577 := by
    have hx : t * (small.C - 1) + k - 2 = 3014577 := rfl
    have hy : D small / 2 = 3473316 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 26888679427092148 := by decide +kernel

private def fee (r n : ℕ) := 82492 * r + 48581 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨23330194, 6946633, 3014577⟩) (componentCap a) + 26888679427092148

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82492 := rfl
  have hgap : gap A = 48581 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3604724627033535098

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3604724627033535098)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 28 0 0 :=
  0x22a13ae117e82de |+| 0x2280e0fa2b60d3a |+| 0x226087133ef1320 |+| 0x22402e4646125a9 |+| 0x221fd5794d62f46 |+| 0x21ff7cac54e2ff7 |+|
  0x21df23df5c927bc |+| 0x21becb126471695 |+| 0x219e72456c7fc82 |+| 0x217e197874bd983 |+| 0x215dc0ab7d2ad98 |+| 0x213d67de85c78c1 |+|
  0x211d0f118e93afe |+| 0x20fcb644978f44f |+| 0x20dc5d77a0ba4b4 |+| 0x20bc04aaaa14c2d |+| 0x209babddb39eaba |+| 0x207b5310bd5805b |+|
  0x205afa43c740d10 |+| 0x203aa176d1590d9 |+| 0x201a48a9dba0bb6 |+| 0x1ff9efdce617da7 |+| 0x1fd9970ff0be6ac |+| 0x1fb93e42fb946c5 |+|
  0x1f98e5760699df2 |+| 0x1f788ca911cec33 |+| 0x1f5833dc1d33188 |+| 0x1f37db0f28c6df1 |+| done
private theorem cost_1_0 : Band 1 26 1 0 :=
  0x21e9344ac332f56 |+| 0x21c8e1a0a355434 |+| 0x21a8901077085b5 |+| 0x21883e804aeae4a |+| 0x2167ecf01efcdf3 |+| 0x21479b5ff33e4b0 |+|
  0x212749cfc7af281 |+| 0x2106f83f9c4f766 |+| 0x20e6a6af711f35f |+| 0x20c6551f461e66c |+| 0x20a6038f1b4d08d |+| 0x2085b1fef0ab1c2 |+|
  0x2065606ec638a0b |+| 0x20450ede9bf5968 |+| 0x2024bd4e71e1fd9 |+| 0x20046bbe47fdd5e |+| 0x1fe41a2e1e491f7 |+| 0x1fc3c89df4c3da4 |+|
  0x1fa3770dcb6e065 |+| 0x1f83257da247a3a |+| 0x1f62d3ed7950b23 |+| 0x1f42825d5089320 |+| 0x1f2230cd27f1231 |+| 0x1f01df3cff88856 |+|
  0x1ee18dacd74f58f |+| done
private theorem cost_2_0 : Band 2 25 2 0 :=
  0x2130b2aae021670 |+| 0x2110697172eef0d |+| 0x20f0203805ebebe |+| 0x20cfd6fe9918583 |+| 0x20af8dc52c7435c |+| 0x208f448bbfff849 |+|
  0x206efb5253ba44a |+| 0x204eb218e7a475f |+| 0x202e68df7bbe188 |+| 0x200e1fa610072c5 |+| 0x1fedd66ca47fb16 |+| 0x1fcd8d333927a7b |+|
  0x1fad43f9cdff0f4 |+| 0x1f8cfac06305e81 |+| 0x1f6cb186f83c322 |+| 0x1f4c684d8da1ed7 |+| 0x1f2c1f1423371a0 |+| 0x1f0bd5dab8fbb7d |+|
  0x1eeb8ca14eefc6e |+| 0x1ecb4367e513473 |+| 0x1eaafa2e7b6638c |+| 0x1e8ab0f511e89b9 |+| 0x1e6a67bba89a6fa |+| done
private theorem cost_2_1 : Band 1 25 2 1 :=
  0x236e1ba2093d730 |+| 0x234dd2689b02b4e |+| 0x26028b4e8598864 |+| 0x28b74434705dc8e |+| 0x2b6bfd1a5b527cc |+| 0x2e20b6004676a1e |+|
  0x30d56ee631ca384 |+| 0x338a27cc1d4d3fe |+| 0x363ee0b208ffb8c |+| 0x38f39997f4e1a2e |+| 0x3ba8527de0f2fe4 |+| 0x3e5d0b63cd33cae |+|
  0x4111c449b9a408c |+| 0x43c67d2fa643b7e |+| 0x467b36159312d84 |+| 0x492feefb801169e |+| 0x4be4a7e16d3f6cc |+| 0x4e9960c75a9ce0e |+|
  0x514e19ad4829c64 |+| 0x5402d29335e61ce |+| 0x56b78b7923d1e4c |+| 0x596c445f11ed1de |+| 0x5c20fd450037c84 |+| 0x5ed5b62aeeb1e3e |+| done
private theorem cost_3_0 : Band 3 23 3 0 :=
  0x2078d4337f4450d |+| 0x205892d7fc09d5e |+| 0x2038517c78fecc3 |+| 0x20181020f62333c |+| 0x1ff7cec573770c9 |+| 0x1fd78d69f0fa56a |+|
  0x1fb74c0e6ead11f |+| 0x1f970ab2ec8f3e8 |+| 0x1f76c9576aa0dc5 |+| 0x1f5687fbe8e1eb6 |+| 0x1f3646a067526bb |+| 0x1f160544e5f25d4 |+|
  0x1ef5c3e964c1c01 |+| 0x1ed5828de3c0942 |+| 0x1eb5413262eed97 |+| 0x1e94ffd6e24c900 |+| 0x1e74be7b61d9b7d |+| 0x1e547d1fe19650e |+|
  0x1e343bc461825b3 |+| 0x1e13fa68e19dd6c |+| done
private theorem cost_3_1 : Band 2 23 3 1 :=
  0x30df463494cbfe4 |+| 0x30bf0437f33ae84 |+| 0x3d34f775b06299e |+| 0x49aaeab36db9bcc |+| 0x5620ddf12b4050e |+| 0x6296d12ee8f6564 |+|
  0x6f0cc46ca6dbcce |+| 0x7b82b7aa64f0b4c |+| 0x87f8aae823350de |+| 0x946e9e25e1a8d84 |+| 0xa0e49163a04c13e |+| 0xad5a84a15f1ec0c |+|
  0xb9d077df1e20dee |+| 0xc6466b1cdd526e4 |+| 0xd2bc5e5a9cb36ee |+| 0xdf3251985c43e0c |+| 0xeba844d61c03c3e |+| 0xf81e3813dbf3184 |+|
  0x104942b519c11dde |+| 0x1110a1e8f5c6014c |+| 0x11d8011cd1cddbce |+| done
private theorem cost_4_0 : Band 4 20 4 0 :=
  0x1fc0ac19ece98f6 |+| 0x1fa073b6462f91f |+| 0x1f803b529fa505c |+| 0x1f6002eef949ead |+| 0x1f3fca8b531e412 |+| 0x1f1f9227ad2208b |+|
  0x1eff59c40755418 |+| 0x1edf216061b7eb9 |+| 0x1ebee8fcbc4a06e |+| 0x1e9eb099170b937 |+| 0x1e7e783571fc914 |+| 0x1e5e3fd1cd1d005 |+|
  0x1e3e076e286ce0a |+| 0x1e1dcf0a83ec323 |+| 0x1dfd96a6df9af50 |+| 0x1ddd5e433b79291 |+| done
private theorem cost_4_1 : Band 3 20 4 1 :=
  0x48b244f53f28a7c |+| 0x48920b4f5cc9bc2 |+| 0x5f19c80d32acee4 |+| 0x75a184cb08bf91a |+| 0x8c294188df01a64 |+| 0xa2b0fe46b5732c2 |+|
  0xb938bb048c14234 |+| 0xcfc077c262e48ba |+| 0xe648348039e4654 |+| 0xfccff13e1113b02 |+| 0x11357adfbe8726c4 |+| 0x129df6ab9c00099a |+|
  0x14067277797be384 |+| 0x156eee4356fab482 |+| 0x16d76a0f347c7c94 |+| 0x183fe5db12013bba |+| 0x19a861a6ef88f1f4 |+| done
private theorem cost_4_2 : Band 2 20 4 2 :=
  0x5b9d01ce7a30d20 |+| 0x5b7cc9428a42b00 |+| 0x5b5c90b69a6c46a |+| 0x7c469cd46913010 |+| 0x9d30a8f238a6f1a |+| 0xbe1ab5100928188 |+|
  0xdf04c12dda9675a |+| 0xffeecd4bacf2090 |+| 0x120d8d969803ad2a |+| 0x141c2e5875470d28 |+| 0x162acf1a5299408a |+| 0x18396fdc2ffa4750 |+|
  0x1a48109e0d6a217a |+| 0x1c56b15feae8cf08 |+| 0x1e655221c8764ffa |+| 0x2073f2e3a612a450 |+| 0x228293a583bdcc0a |+| 0x249134676177c728 |+| done
private theorem cost_5_0 : Band 5 17 5 0 :=
  0x1ef24ab4ac23cc3 |+| 0x1ed21b48e1ea4c4 |+| 0x1eb1ebdd17e03d9 |+| 0x1e91bc714e05a02 |+| 0x1e718d05845a73f |+| 0x1e515d99badeb90 |+|
  0x1e312e2df1926f5 |+| 0x1e10fec2287596e |+| 0x1df0cf565f882fb |+| 0x1dd09fea96ca39c |+| 0x1db0707ece3bb51 |+| 0x1d90411305dca1a |+| done
private theorem cost_5_1 : Band 4 17 5 1 :=
  0x6a97a6c58a86794 |+| 0x6a77745c74d135c |+| 0x8b10f98070e7662 |+| 0xabaa7ea46d2d07c |+| 0xcc4403c869a21aa |+| 0xecdd88ec66469ec |+|
  0x10d770e10631a942 |+| 0x12e109334601dfac |+| 0x14eaa18585d50d2a |+| 0x16f439d7c5ab31bc |+| 0x18fdd22a05844d62 |+| 0x1b076a7c4560601c |+|
  0x1d1102ce853f69ea |+| done
private theorem cost_5_2 : Band 3 17 5 2 :=
  0xa52858e61543442 |+| 0xa5082796f1feca4 |+| 0xa4e7f647ced2090 |+| 0xdeaddce8b0bf59a |+| 0x11873c3899399e08 |+| 0x15239aa2a77619da |+|
  0x18bff90cb5c16910 |+| 0x1c5c5776c41b8baa |+| 0x1ff8b5e0d28481a8 |+| 0x2395144ae0fc4b0a |+| 0x273172b4ef82e7d0 |+| 0x2acdd11efe1857fa |+|
  0x2e6a2f890cbc9b88 |+| 0x32068df31b6fb27a |+| done
private theorem cost_6_0 : Band 6 10 6 0 :=
  0x1e3a64371fd1db0 |+| 0x1e1a3dc33218d89 |+| 0x1dfa174f448f476 |+| 0x1dd9f0db5735277 |+| done
private theorem cost_6_1 : Band 5 10 6 1 :=
  0x968e7f7be0a1a28 |+| 0x966e55698a1e896 |+| 0xc119a40d9ef03a4 |+| 0xebc4f2b1b3f15c6 |+| 0x116704155c921efc |+| done
private theorem cost_6_2 : Band 4 10 6 2 :=
  0x10880b2656379a88 |+| 0x10860896cff67590 |+| 0x1084060749b6cc22 |+| 0x15b32b0c0d6ca494 |+| 0x1ae25010d131506a |+| 0x201175159504cfa4 |+| done
private theorem cost_6_3 : Band 3 10 6 3 :=
  0x125cdd5e7df8c6a3 |+| 0x125adae096deae45 |+| 0x1258d862afc61171 |+| 0x1256d5e4c8aef027 |+| 0x182c20bd1461c3e3 |+| 0x1e016b95603b23a3 |+|
  0x23d6b66dac3b0f67 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3604724627033535098 := by
  have hc' : c ≤ j / 2 := by omega
  interval_cases j
  all_goals interval_cases c
  · exact cost_0_0 b (by omega) hb
  · exact cost_1_0 b (by omega) hb
  · exact cost_2_0 b (by omega) hb
  · exact cost_2_1 b (by omega) hb
  · exact cost_3_0 b (by omega) hb
  · exact cost_3_1 b (by omega) hb
  · exact cost_4_0 b (by omega) hb
  · exact cost_4_1 b (by omega) hb
  · exact cost_4_2 b (by omega) hb
  · exact cost_5_0 b (by omega) hb
  · exact cost_5_1 b (by omega) hb
  · exact cost_5_2 b (by omega) hb
  · exact cost_6_0 b (by omega) hb
  · exact cost_6_1 b (by omega) hb
  · exact cost_6_2 b (by omega) hb
  · exact cost_6_3 b (by omega) hb

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala6978.ProfileList
end Z6978KListTariff

end Merged_KListTariff6978

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false
-- Source: ProximityPrize.SubmissionLower.ProfileListAssembly
section Z6978KListCore
set_option autoImplicit true
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000



open _root_ renaming Fin.last → zym, Finset → zJe, Finset.sum_add_distrib → zfW, Finset.sum_mul → zkq, Fintype.card → zhP, Fintype.equivFinOfCardEq → zFl, MvPolynomial.eval → zY9, Nat.add_le_add → z9f, Nat.add_le_add_left → z3b, Nat.cast_nonneg → zqJ, Nat.le_add_right → z8K, Nat.mul_add → zws, Nat.mul_le_mul_left → zBI
section
set_option autoImplicit true
namespace Koala6978.ProfileList
noncomputable section
open i4 MvPolynomial Finset Filter
open P5_8 (Jn Equation caps donorCaps)
open P5_8_5
open scoped BigOperators Polynomial
open P5_8_5 (cp0)
open P5_8_5 (within mix_mono mix_symm jetCaps_ok repair_ok floor_mix)
open qTS2oyd (addCaps jetCaps_mul)
open i4 (aTZ)
private theorem image_slope {L R:BL 2} (hL:L≠0) (hR:R≠0)
    (hrel :IsRelPrime L R) (F:ProperCharts6978 L R)
    (hd : ∀ i,(affineHilbertPolynomial (F.ideal i)).natDegree=1) :
    (∑ i,affineDegree (F.ideal i))≤ mix (jetCaps L) (jetCaps R) chartCaps := by
  obtain ⟨shift,hshift⟩:=qIWmIFe_6978 F
  obtain ⟨hu₁,hu₂,hu₃⟩:=A9_6978
  have hu:=(tendsto_add_atTop_nat shift).eventually
    (qTS2oyd.proof L R hL hR hrel chartCaps hu₁ hu₂ hu₃)
  have he : ∀ᶠ m:ℕ in atTop,∀ i:Fin F.count,
      (affineHilbertPolynomial (F.ideal i)).eval (m:ℚ) =
        (affineHilbertFunction (F.ideal i) m:ℚ) :=
    eventually_all.mpr fun i=>eventually_eval_affineHilbertPolynomial (F.ideal i)
  let s := ∑ i,affineDegree (F.ideal i)
  let t := ∑ i,(affineHilbertPolynomial (F.ideal i)).coeff 0
  let M:=mix (jetCaps L) (jetCaps R) chartCaps
  let B:=boxDifference chartCaps (jetCaps L) (jetCaps R) 0
  have hle : ∀ᶠ m:ℕ in atTop,s*(m:ℚ)+t≤M*(m:ℚ)+(M*shift+B) := by
    filter_upwards [he,hu] with m hm hq
    have hs :s*(m:ℚ)+t=(∑ i,affineHilbertFunction (F.ideal i) m:ℕ) := by
      rw [Nat.cast_sum,zkq,← zfW]
      exact Finset.sum_congr rfl fun i _=>(linear_eval _ (hd i) _).symm.trans (hm i)
    rw [hs]
    refine ((Nat.cast_le (α:=ℚ)).mpr (hshift m)).trans ?_
    rw [boxDifference_linear,Nat.cast_add,mul_add,add_assoc] at hq
    exact hq
  exact cp0 hle
private def sumCaps {ι:Type*} (s :zJe ι) (a :ι→Jn) :Jn :=
  ⟨∑ i∈s,(a i).B,∑ i∈s,(a i).J,∑ i∈s,(a i).C⟩
private theorem eOT {ι:Type*} (s :zJe ι) (p:ι→BL 2)
    (h: (∏ i∈s,p i)≠0) :jetCaps (∏ i∈s,p i)=sumCaps s (jetCaps ∘ p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [jetCaps,sumCaps]
    rw [← MvPolynomial.C_1,weightedTotalDegree_C]
  | insert i s hi ih =>
    rw [prod_insert hi] at h ⊢
    rw [jetCaps_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),ih (right_ne_zero_of_mul h)]
    simp [sumCaps,addCaps,hi]
private theorem sum_mix {ι:Type*} (s :zJe ι) (a :ι→Jn) (b u:Jn) :
    (∑ i∈s,mix (a i) b u)=mix (sumCaps s a) b u:= by
  simp only [mix,sumCaps,Nat.cast_sum,zkq,zfW]
private theorem caps_mono {L R:BL 2} (h:L∣R) (hR:R≠0) :
    within (jetCaps L) (jetCaps R) := by
  obtain ⟨V,rfl⟩:=h
  rw [jetCaps_mul (left_ne_zero_of_mul hR) (right_ne_zero_of_mul hR)]
  exact ⟨z8K ..,z8K ..,z8K ..⟩
private theorem left_ne {Q:Equation} {w:Node→K} (hQ:Q≠0) (d:Companion Q w) :
    d.left≠0:= by
  apply apQ.b6j
  rw [d.azo] at hQ
  exact right_ne_zero_of_mul hQ
theorem ePy {Q:Equation} {w:Node→K} (hQ:Q≠0) (d:Companion Q w)
    {F:FactorCharts6978 d.left d.right} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w)
    (hcover : ∀ f∈T,∃ i j,Gp f∈(F.charts i).image j) :
    gap A*T.card≤ offCommonFee (caps d.common) := by
  classical
  let p (i:Fin F.count) :=apQ.initial (F.factor i)
  have hL:=left_ne hQ d
  have hdvd (i:Fin F.count) :p i∣d.left :=
    (dvd_prod_of_mem p (mem_univ i)).trans F.bKQ
  have hn (i:Fin F.count) :p i≠0:=ne_zero_of_dvd_ne_zero hL (hdvd i)
  have hrel (i:Fin F.count) :IsRelPrime (p i) d.right:=d.coprime.of_dvd_left (hdvd i)
  let I:=Σ i:Fin F.count,Fin (F.charts i).count
  let C (i:I) :=(F.charts i.1).ideal i.2
  have dim (i:I) : (affineHilbertPolynomial (C i)).natDegree=1 :=
    (enK_6978 (F.charts i.1) i.2).2.trans
      (dOy (hn i.1) (hrel i.1) ((F.charts i.1).minimal i.2))
  let a :=(smallCaps.wD (caps d.common)).repair
  let b:=(donorCaps.wD (caps d.common)).repair
  have hs :jetCaps (∏ i,p i)=sumCaps univ (jetCaps ∘ p) :=
    eOT _ _ (ne_zero_of_dvd_ne_zero hL F.bKQ)
  have ha :within (sumCaps univ (jetCaps ∘ p)) a := by
    rw [← hs]
    exact ⟨(caps_mono F.bKQ hL).1.trans (aFz.aIz.mp d.left_band).1,
      (caps_mono F.bKQ hL).2.1.trans (aFz.aIz.mp d.left_band).2.1,
      (caps_mono F.bKQ hL).2.2.trans (aFz.aIz.mp d.left_band).2.2⟩
  have hb:within (jetCaps d.right) b:=aFz.aIz.mp d.right_band
  have hcount:zhP I≤ componentCap (caps d.common) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ i,(p i).totalDegree*d.right.totalDegree :=
        sum_le_sum fun i _=>component_count_6978 (hn i) (hrel i) (F.charts i)
      _=(sumCaps univ (jetCaps ∘ p)).B*(jetCaps d.right).B :=
        (zkq ..).symm
      _≤_:=Nat.mul_le_mul (ha.1.trans (by rfl)) (hb.1.trans (by rfl))
  have hdeg: (∑ i,affineDegree (C i))≤(properDegree (caps d.common) :ℚ) := by
    have hsum: (∑ i,affineDegree (C i))≤ mix a b chartCaps := by
      obtain ⟨_,hc,hj⟩:=A9_6978
      have h₁:=mix_mono ha (jetCaps_ok d.right) hc.le hj.le
      have h₂:mix (jetCaps d.right) a chartCaps≤ mix b a chartCaps :=
        mix_mono hb (repair_ok (smallCaps.wD (caps d.common))) hc.le hj.le
      rw [mix_symm (jetCaps d.right) a,mix_symm b a] at h₂
      calc
        _ = ∑ i,∑ j,affineDegree (C ⟨i,j⟩) :=Fintype.sum_sigma _
        _ ≤ ∑ i,mix (jetCaps (p i)) (jetCaps d.right) chartCaps :=
          sum_le_sum fun i _=>image_slope (hn i) d.right_ne (hrel i) (F.charts i) (fun j=>dim ⟨i,j⟩)
        _=mix (sumCaps univ (jetCaps ∘ p)) (jetCaps d.right) chartCaps :=
          sum_mix _ (jetCaps ∘ p) _ _
        _≤_:=h₁.trans h₂
    choose z hz using fun i:I=>linear_degree_integral (C i) (dim i)
    have hint : (∑ i,affineDegree (C i))=((∑ i,z i:ℤ) :ℚ) := by simp [hz,Int.cast_sum]
    have hfloor :=(Int.floor_mono hsum).trans_eq (floor_mix a b chartCaps (repair_ok _) (repair_ok _) bct_6978)
    rw [hint,Int.floor_intCast] at hfloor
    rw [hint]
    exact_mod_cast hfloor
  let part (i:I) :=T.filter fun f=>Gp f∈(F.charts i.1).image i.2
  have hc:T.card ≤ ∑ i,(part i).card:= by
    apply (card_le_card (t:=univ.biUnion part) ?_).trans card_biUnion_le
    intro f hf
    obtain ⟨i,j,hij⟩:=hcover f hf
    exact mem_biUnion.mpr ⟨⟨i,j⟩,mem_univ _,mem_filter.mpr ⟨hf,hij⟩⟩
  have hp (i:I) : (gap A:ℚ)*(part i).card≤(errors A:ℚ)*affineDegree (C i)+gap A :=
    (aTZ (T:=part i) (fun _ hf=>ht (mem_filter.mp hf).1) agreement_ok
      (enK_6978 (F.charts i.1) i.2).1 (dim i)
      (fun _ hf=>zeroLocus_vanishingIdeal_le _ (mem_filter.mp hf).2)).1
  have hq: (T.card:ℚ) ≤ ∑ i,((part i).card:ℚ) := by exact_mod_cast hc
  have hbill: (gap A:ℚ)*T.card≤(errors A:ℚ)*properDegree (caps d.common) +
      gap A*componentCap (caps d.common) := calc
    _≤(gap A:ℚ) * ∑ i,((part i).card:ℚ) :=mul_le_mul_of_nonneg_left hq (zqJ _)
    _ = ∑ i,(gap A:ℚ)*(part i).card:=mul_sum ..
    _≤_:=sum_le_sum fun i _=>hp i
    _=(errors A:ℚ)*(∑ i,affineDegree (C i))+gap A*zhP I:= by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_comm (zhP I:ℚ)]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_left hdeg (zqJ _))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (zqJ _))
  unfold offCommonFee
  exact_mod_cast hbill
end
end Koala6978.ProfileList
end
section
set_option autoImplicit true
set_option maxRecDepth 4000
namespace Koala6978.ProfileList
noncomputable section
open i4 apQ MvPolynomial PolynomialDifferential UniqueFactorizationMonoid
open P5_8 (chartOpen ke)
open scoped Polynomial BigOperators
open cxa (cVd cfE)
local instance :StrongNormalizationMonoid Equation :=
  UniqueFactorizationMonoid.strongNormalizationMonoid
private theorem charts (G:Equation) (R:BL 2) (hG:ato small G) :
    ∃ F:ProperCharts6978 (initial G) R,∀ f :(Polynomial K),f.degree<k →
      differentialSpecialization G f=0 →
      differentialSpecialization (separant G (zym 2)) f≠0 →
      zY9 (ahT f) R=0 → ∃ j,Gp f∈F.image j:= by
  classical
  let S:=(ke (initial G) R).minimalPrimesFinset.filter fun J=>T4 G∉J
  let e :Fin S.card ≃ ↥S:=(zFl (Fintype.card_coe S)).symm
  have he (i:Fin S.card) :=Finset.mem_filter.mp (e i).property
  have hm (i:Fin S.card) : (e i).val∈(ke (initial G) R).minimalPrimes :=
    Ideal.mem_minimalPrimesFinset.mp (he i).1
  let F:ProperCharts6978 (initial G) R := {
    count:=S.card
    component:= fun i=>(e i).val
    distinct :=Subtype.val_injective.comp e.injective
    minimal:=hm
    bY:= fun _=>bY G (initial G)
    den_reg:= fun i h=>(he i).2 ((hm i).isPrime.mem_of_pow_mem t h)
    bands := fun _=> by
      simp only [bY]
      exact ⟨b0p hG,fun j =>
        eFC (G:=G) small_shape hG (cxb.proof small small_shape G hG) j⟩
    recover := fun _ x hx j=>a2o G (initial G) x (fun hz=>hx.2 (by
      change zY9 x (T4 G^t)=0
      rw [map_pow,hz,zero_pow (by decide :t≠0)])) j }
  refine ⟨F,?_⟩
  intro f hf hroot hsep hR
  let ev :=zY9 (ahT f)
  have hL:ev (initial G)=0:= by rw [bHS,hroot,map_zero]
  have hS:ev (T4 G)≠0:= by
    rw [eom]
    exact (map_ne_zero_iff RG bch).mpr hsep
  have hcut:ke (initial G) R≤RingHom.ker ev := by
    simp only [ke,Ideal.span_insert,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hL,hR⟩
  let: (RingHom.ker ev).IsPrime :=RingHom.ker_isPrime ev
  obtain ⟨J,hJ,hpoint⟩:=Ideal.exists_minimalPrimes_le hcut
  let v : ↥S:=⟨J,Finset.mem_filter.mpr
    ⟨Ideal.mem_minimalPrimesFinset.mpr hJ,fun h=>hS (hpoint h)⟩⟩
  let i:=e.symm v
  refine ⟨i,ahT f,?_,dIj G (initial G) f hf hroot hS⟩
  change ahT f∈chartOpen (e i).val (bY G (initial G))
  rw [e.apply_symm_apply v]
  exact ⟨fun _ h=>hpoint h,by
    change ev (T4 G^t)≠0
    rw [map_pow]
    exact pow_ne_zero _ hS⟩
theorem factor_charts {w:Node→K} {Q:Equation} (hQ:ato small Q)
    (d:Companion Q w) :
    ∃ F:FactorCharts6978 d.left d.right,
      ∀ f∈close A w,ae8 Q f→differentialSpecialization d.common f≠0 →
        ∃ i j,Gp f∈(F.charts i).image j:= by
  classical
  have hLn:d.leftNative≠0:= fun h =>
    hQ.1 (d.azo.trans (by rw [h,mul_zero]))
  have hLQ:d.leftNative∣Q:=⟨d.jO,d.azo.trans (mul_comm _ _)⟩
  let S:=(normalizedFactors d.leftNative).toFinset
  let e :Fin S.card ≃ ↥S:=(zFl (Fintype.card_coe S)).symm
  let G (i:Fin S.card) :=(e i).val
  have hG (i:Fin S.card) :ato small (G i) :=
    eHq hQ ((dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (e i).property)).trans hLQ)
  choose C hC using fun i=>charts (G i) d.right (hG i)
  have hprod: (∏ i,initial (G i))∣d.left:= by
    have hs : (∏ g∈S,g)∣d.leftNative :=
      (Multiset.toFinset_prod_dvd_prod _).trans (prod_normalizedFactors hLn).dvd
    have hm:=map_dvd cVd hs
    rw [map_prod] at hm
    change (∏ g∈S,initial g)∣d.left at hm
    have he : (∏ i,initial (G i)) = ∏ g∈S,initial g :=
      (e.prod_comp (fun g : ↥S=>initial g.val)).trans (Finset.prod_coe_sort S initial)
    rwa [he]
  refine ⟨⟨S.card,G,hprod,C⟩,?_⟩
  intro f hf hr ho
  obtain ⟨g,hgi,hgd,hgr,hgs⟩:=hr
  have hgL:g∣d.leftNative := by
    rw [d.azo] at hgd
    rcases hgi.prime.dvd_mul.mp hgd with h | h
    · obtain ⟨l,hl⟩:=d.removed_support
      have hz :=map_dvd (zY9 (ahT f)) ((map_dvd cVd h).trans hl)
      change zY9 (ahT f) (initial g) ∣
        zY9 (ahT f) (initial d.common^l) at hz
      rw [bHS,hgr,map_zero,zero_dvd_iff,map_pow,bHS] at hz
      exact (pow_ne_zero l ((map_ne_zero_iff RG bch).mpr ho) hz).elim
    · exact h
  obtain ⟨g',hmem,hassoc⟩:=exists_mem_normalizedFactors_of_dvd hLn hgi hgL
  obtain ⟨hroot,hsep⟩:=cfE hassoc hgr hgs
  let v : ↥S:=⟨g',Multiset.mem_toFinset.mpr hmem⟩
  let i:=e.symm v
  have hi:G i=g' := congrArg Subtype.val (e.apply_symm_apply v)
  obtain ⟨j,hj⟩:=hC i f hf.1 (by rwa [hi]) (by rwa [hi]) (d.roots f hf ho).2
  exact ⟨i,j,hj⟩
end
end Koala6978.ProfileList
end
section
set_option autoImplicit true
namespace Koala6978.ProfileList
noncomputable section
open i4 Finset PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation caps tariffShape)
open scoped Polynomial BigOperators
private theorem add_tail (h:ℕ) :h+h*(h-1)=h^2 := by
  cases h with
  | zero=>rfl
  | succ h=>rw [Nat.succ_sub_one]; ring
private theorem first_order {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:DifferentialPolynomial K 1}
    (hq:bRZ s Q) (hroot : ∀ f∈T,differentialSpecialization Q f=0) :
    gap A*T.card≤lowFee s := by
  classical
  let U:=T.filter (ae8 Q)
  let V:=T.filter fun f => ¬ ae8 Q f
  obtain ⟨F,hF,hcov⟩:=byX.proof s hs Q hq
  have hcap:=cOg (T:=U) (fun _ hf=>ht (mem_filter.mp hf).1) ha (Or.inl rfl)
    F (cxe.proof s hs F hF) (fun f hf =>
      hcov f (ht (mem_filter.mp hf).1).1 (mem_filter.mp hf).2)
  have hU:gap A*U.card≤errors A*R₁ s+gap A*F.count:= by
    have hcast:gap A*U.card≤errors A*(1*R₁ s)+gap A*F.count:= by
      exact_mod_cast hcap
    simpa only [one_mul] using hcast
  obtain ⟨G,hG,hd,htail⟩:=cxf.proof s hs Q hq
  have hV:V.card≤H s*(H s-1) := by
    apply (Polynomial.card_le_degree_of_subset_roots (p:=G) ?_).trans hd
    intro f hf
    obtain ⟨hfT,hsing⟩:=mem_filter.mp (show f∈V from hf)
    exact (Polynomial.mem_roots hG).mpr (htail f (ht hfT).1 (hroot f hfT) hsing)
  have hsizes :U.card+V.card=T.card:=card_filter_add_card_filter_not ..
  calc
    gap A*T.card=gap A*U.card+gap A*V.card:= by rw [← zws,hsizes]
    _≤(errors A*R₁ s+gap A*H s)+gap A*(H s*(H s-1)) :=
      z9f (hU.trans (z3b (zBI _ hF.count) _))
        (zBI _ hV)
    _=lowFee s := by rw [lowFee,add_assoc,← zws,add_tail]
theorem nonregular_count {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:Equation}
    (hq:ato s Q)
    (hroot : ∀ f∈T,differentialSpecialization Q f=0 ∧ ¬ ae8 Q f) :
    gap A*T.card≤lowFee s := by
  obtain ⟨Q₁,hQ₁,hᵣ⟩:=a9N.proof s hs Q hq
  exact first_order hs ht ha hQ₁ (fun f hf=>hᵣ f (ht hf).1 (hroot f hf).1 (hroot f hf).2)
private theorem ceY {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:Equation}
    (hq:ato s Q) (hreg : ∀ f∈T,ae8 Q f) :
    gap A*T.card≤ regularFee s := by
  obtain ⟨F,hF,hcov⟩:=apQ.of_children cxa.proof cxb.proof s hs Q hq
  have hcap:=cOg ht ha (Or.inr rfl) F
    (aFz.of_children cxc.proof cxd.proof s hs F hF)
    (fun f hf=>hcov f (ht hf).1 (hreg f hf))
  have hcast:gap A*T.card≤errors A*(2*R₂ s)+gap A*F.count:= by
    exact_mod_cast hcap
  exact hcast.trans (z3b (zBI _ hF.count) _)
private theorem tariff_shape {a :Jn} (ha :Allocation a) :Rz (tariffShape a) := by
  obtain ⟨hB,hJ,_,_,hc,_,_⟩:=ha
  have hbound:max 2 (max a.B a.J)≤90:= by omega
  have hchar :max N (90*(90-1))<p:= by decide
  refine ⟨Nat.zero_lt_one,?_,?_,?_,?_,?_,?_⟩
  · change 0< max 1 a.C
    omega
  · change 2*max 1 a.C≤ max 2 a.J
    omega
  · change max 2 a.J≤ max 2 (max a.B a.J)
    omega
  · exact (max_le_max le_rfl (Nat.mul_le_mul hbound (Nat.sub_le_sub_right hbound 1))).trans_lt hchar
  · intro j hj
    simp [tariffShape] at hj
  · intro j hj _
    simp [tariffShape] at hj
private theorem no_regular_of_zero_top {Q:Equation} (hQ:Q≠0) (hz : (caps Q).C=0)
    (f :(Polynomial K)) : ¬ ae8 Q f := by
  rintro ⟨G,_,hd,_,hs⟩
  have htop:=weightedTotalDegree_le_of_dvd (Pi.single (some (zym 2)) 1) hd hQ
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle] at htop
  change Q.degreeOf (some (zym 2))=0 at hz
  rw [hz] at htop
  change differentialSpecialization (pderiv (some (zym 2)) G) f≠0 at hs
  rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero htop)] at hs
  exact hs (map_zero (differentialSpecializationHom f))
theorem common_count {w:Node→K} {T:zJe (Polynomial K)} (ht: (T:Set (Polynomial K))⊆close A w)
    (ha :aRk A) {Q:Equation} (hq:Q≠0) (halloc:Allocation (caps Q))
    (hroot : ∀ f∈T,differentialSpecialization Q f=0) :
    gap A*T.card≤ commonFee (caps Q) := by
  classical
  let a :=caps Q
  let s :=tariffShape a
  have hshape :Rz s :=tariff_shape halloc
  have horder :ato s Q:= by
    refine ⟨hq,?_,?_,?_⟩
    · change a.B≤ max 2 (max a.B a.J)
      omega
    · exact le_max_right 2 a.J
    · exact le_max_right 1 a.C
  by_cases hz :a.C=0
  · rw [commonFee,ite_eq_left hz,add_zero]
    exact nonregular_count hshape ht ha horder
      (fun f hf=>⟨hroot f hf,no_regular_of_zero_top hq hz f⟩)
  · let U:=T.filter (ae8 Q)
    let V:=T.filter fun f => ¬ ae8 Q f
    have hU:=ceY (T:=U) hshape (fun _ hf=>ht (mem_filter.mp hf).1) ha horder
      (fun _ hf=>(mem_filter.mp hf).2)
    have hV:=nonregular_count (T:=V) hshape (fun _ hf=>ht (mem_filter.mp hf).1) ha horder
      (fun f hf=>⟨hroot f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩)
    have hsizes :U.card+V.card=T.card:=card_filter_add_card_filter_not ..
    rw [← hsizes,zws,commonFee,ite_eq_right hz,add_comm (lowFee s)]
    exact z9f hU hV
end
end Koala6978.ProfileList
end
section
set_option autoImplicit true
namespace Koala6978.ProfileList
noncomputable section
open i4 PolynomialDifferential Finset
open P5_8 (Equation)
open scoped Polynomial
theorem scalar_list_of_interpolation
    (small_equation : ∀ w : i4.Node → i4.K, ∃ Q : Equation, i4.ato small Q ∧
      ∀ f ∈ i4.close A w, PolynomialDifferential.differentialSpecialization Q f = 0) :
    i4.axW A Profile.listCap := by
  change i4.axW A Profile.listCap
  classical
  intro w
  have hfin: (close A w).Finite :=
    ReedSolomon.closePolynomialSet_finite node w (show k≤A from agreement_ok.gt_degree)
  obtain ⟨Q,hQ,hroot⟩:=small_equation w
  obtain ⟨d⟩ := companion_exists w Q hQ hroot
  obtain ⟨F,hF⟩:=factor_charts hQ d
  let T:=hfin.toFinset
  let commonMarks :=T.filter fun f=>differentialSpecialization d.common f=0
  let offCommon :=T.filter fun f=>differentialSpecialization d.common f≠0
  let U:=offCommon.filter (ae8 Q)
  let V:=offCommon.filter fun f => ¬ ae8 Q f
  have ht (f :(Polynomial K)) (hf :f∈T) :f∈close A w:=hfin.mem_toFinset.mp hf
  have hs (f :(Polynomial K)) (hf :f∈offCommon) :f∈close A w:=ht f (mem_filter.mp hf).1
  have hz :=common_count (T:=commonMarks) (fun f hf=>ht f (mem_filter.mp hf).1) agreement_ok
    d.common_ne d.allocation (fun _ hf=>(mem_filter.mp hf).2)
  have hu:=ePy hQ.1 d (F:=F) (T:=U) (fun f hf=>hs f (mem_filter.mp hf).1)
    (fun f hf=>hF f (hs f (mem_filter.mp hf).1) (mem_filter.mp hf).2
      (mem_filter.mp (mem_filter.mp hf).1).2)
  have hv :=nonregular_count (T:=V) small_shape (fun f hf=>hs f (mem_filter.mp hf).1)
    agreement_ok hQ (fun f hf=>⟨hroot f (hs f (mem_filter.mp hf).1),(mem_filter.mp hf).2⟩)
  have hzs :commonMarks.card+offCommon.card=T.card:=card_filter_add_card_filter_not ..
  have huv :U.card+V.card=offCommon.card:=card_filter_add_card_filter_not ..
  have hcard:gap A*T.card<gap A*(Profile.listCap+1):= by
    rw [← hzs,← huv,← add_assoc,zws,zws]
    exact (z9f (z9f hz hu) hv).trans_lt (list_tariff _ d.allocation.capacity d.allocation.top_index
      d.allocation.top_total d.allocation.index_total)
  exact ⟨hfin,by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (gap A) (Nat.succ_le_of_lt h))) hcard⟩
end
end Koala6978.ProfileList
end

end Z6978KListCore

#print axioms Koala6978.ProfileList.scalar_list_of_interpolation

end Merged_KListCore6978


set_option Elab.async false
namespace Koala6978.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala6978.ScalarSource.small_equation w)

#print axioms scalar_list
end Koala6978.ProfileList
