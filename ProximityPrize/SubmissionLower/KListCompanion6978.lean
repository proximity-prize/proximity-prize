import ProximityPrize.SubmissionLower.DdZZ6ou4c
import ProximityPrize.SubmissionLower.ScalarSource6978

section MergedKListDefs6978

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

/-! Scalar list definitions and chart-geometry helpers at agreement 179,497
using the Hall-cut order-two source `small6978 = (84, 115, 36, 17)`. -/

namespace Koala6978.Profile
abbrev agreement : ℕ := 179497
abbrev listCap : ℕ := 134496367891840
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
abbrev donorMargin : ℕ := 20185457041653340
abbrev small : Source := Koala6978.ScalarSource.small6978
abbrev small_shape : Rz small := Koala6978.ScalarSource.small6978_shape
def smallCaps : Jn := ⟨115, 36, 17⟩
def chartCaps : Jn := ⟨a₀ small, D small, e small⟩
def properDegree (a : Jn) : ℕ :=
  tW (smallCaps.wD a).repair (donorCaps.wD a).repair chartCaps
def componentCap (a : Jn) : ℕ := (115 - a.B) * (6251 - a.B)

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
  have hB : small.B = 115 := rfl
  have hJ : small.J = 36 := rfl
  have hC : small.C = 17 := rfl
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

end MergedKListDefs6978

section MergedKListCompanion6978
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
  total:a.B≤115
  index :a.J≤36
  top:a.C≤17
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
      change 179499 - i.val≤(131071 - i.val)+48428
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
  have hcard:bad.card≤115:= calc
    bad.card = ∑ _F∈bad,(1 :ℕ) := by simp
    _ ≤ ∑ F∈bad,jetTotalDegree F :=
      Finset.sum_le_sum fun F hF=>(Finset.mem_filter.mp hF).2.1
    _≤jetTotalDegree Q :=
      sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight bad id hQ.1 hprod
    _≤115:=hQ.2.1
  have hfield :115≤Nat.card K:= by
    rw [Nat.card_eq_fintype_card]
    exact (show 115≤Fintype.card Node by rw [IRSProfile.card_index]; decide).trans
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

end MergedKListCompanion6978
