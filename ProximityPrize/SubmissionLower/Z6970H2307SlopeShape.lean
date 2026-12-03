import ProximityPrize.SubmissionLower.Z6970ExpandedRankBudget
import ProximityPrize.SubmissionLower.Wide50EulerPrimaryFamily
import ProximityPrize.SubmissionLower.Z6969Pack0832
set_option Elab.async false

-- merge9 module Z6970ExpandedCappedArithmetic
section Merged_Z6970ExpandedCappedArithmetic
set_option Elab.async false

-- merged module Z6970ExpandedColumns
section Merged_Z6970ExpandedColumns

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace ExpandedColumns6970

noncomputable section

open K1_13 (Geom)
open K1_13_2 (SourceExponent SourcePolynomial topWeight cumulative)
open K1_13_2_2 (JetExp oldWeight gradeWeight cumulativeColumns CumulativeCount)
open ExpandedTaper6970 (cap)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)

open PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial Finset
open scoped BigOperators

def gradeCap (q : ℕ) : ℕ := min q (cap q)

private theorem memBand {d u t : ℤ} {e : JetExp} :
    e ∈ cappedColumns d u t ↔
      (e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u ∧ (e 3 : ℤ) ≤ t := by
  rw [mem_cappedColumns, K1_13_2_2.mem_cumulativeColumns]
  change (((e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u) ∧
    (e 3 : ℤ) ≤ t) ↔ _
  exact and_assoc

def Eligible (A D : ℕ) (e : SourceExponent) : Prop :=
  ExpandedTaper6970.Eligible cap e ∧ e.weight (differentialWeight D) ≤ 3000 * A - 1

def exponents (A D : ℕ) : Set SourceExponent := {e | Eligible A D e}

theorem finite_exponents (A D : ℕ) (hD : 3 < D) : (exponents A D).Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) D) ?_
    (3000 * A - 1)).subset (fun e he => he.2)
  intro v
  cases v with
  | none => change 1 ≠ (0 : ℕ); decide
  | some j => exact (differentialWeight_some_pos_of_order_lt_degree hD j).ne'

noncomputable def columns (A D : ℕ) (hD : 3 < D) : Finset SourceExponent :=
  (finite_exponents A D hD).toFinset

noncomputable def Source (A D : ℕ) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (exponents A D)

instance (A D : ℕ) [Fact (3 < D)] : Module.Finite Geom (Source A D) :=
  restrictSupport_finite (finite_exponents A D Fact.out)

theorem finrank_source (A D : ℕ) (hD : 3 < D) :
    Module.finrank Geom (Source A D) = (columns A D hD).card := by
  have h : (↑(columns A D hD) : Set SourceExponent) = exponents A D :=
    Set.Finite.coe_toFinset (finite_exponents A D hD)
  rw [Source, ← h]
  exact MvPolynomial.finrank_restrictSupport_finset (K := Geom) (columns A D hD)

abbrev vectors := Σ _ : ℕ, Σ _ : JetExp, ℕ

def width (A D q : ℕ) (m : JetExp) : ℕ :=
  3000*A + m.weight oldWeight - D*q

noncomputable def tuples (A D : ℕ) : Finset vectors :=
  (range 4025).sigma fun q =>
    (cappedColumns (gradeCap q) 1679 500).sigma fun m => range (width A D q m)

private def jetOf (e : SourceExponent) : JetExp := e.some

private def jetCount (e : SourceExponent) : ℕ := e.weight jetDegreeWeight

private def fill (q : ℕ) (m : JetExp) : JetExp := m + Finsupp.single 0 (q-gradeCap q)

private def trim (q : ℕ) (m : JetExp) : JetExp :=
  Finsupp.equivFunOnFinite.symm ![m 0 - (q-gradeCap q),m 1,m 2,m 3]

private def encode (u : vectors) : SourceExponent :=
  (fill u.1 u.2.1).optionElim u.2.2

private def decode (e : SourceExponent) : vectors :=
  ⟨jetCount e, trim (jetCount e) (jetOf e), e none⟩

theorem sumCount (e : SourceExponent) :
    e.weight jetDegreeWeight = e (some 0) + e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]

theorem sumIndex (e : SourceExponent) :
    e.weight jetDerivativeWeight = e (some 1) + 2 * e (some 2) + 3 * e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
    smul_eq_mul, Nat.mul_comm]

theorem sumDifferentiated (e : SourceExponent) :
    e.weight ExpandedTaper6970.differentiated = e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, ExpandedTaper6970.differentiated]

theorem sumTop (e : SourceExponent) : e.weight topWeight = e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight,
    Pi.single_apply, smul_eq_mul]

theorem sumOld (m : JetExp) : m.weight oldWeight = m 1 + 2*m 2 + 3*m 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]

theorem sumGrade (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]

private theorem weight_add (D : ℕ) (hD : 3 < D) (e : SourceExponent) :
    e.weight (differentialWeight D) + e.weight jetDerivativeWeight =
      e none + D * (e.weight jetDegreeWeight) := by
  rw [sumIndex, sumCount]
  have hs (j a : ℕ) (hj : j ≤ D) : (D-j)*a + j*a = D*a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, differentialWeight, smul_eq_mul, Nat.mul_one]
  rw [Fin.sum_univ_four]
  change e none + (e (some 0) * D + e (some 1) * (D-1) + e (some 2) * (D-2) +
    e (some 3) * (D-3)) + (e (some 1) + 2 * e (some 2) + 3 * e (some 3)) =
      e none + D * (e (some 0) + e (some 1) + e (some 2) + e (some 3))
  rw [Nat.mul_comm (e (some 0)) D, Nat.mul_comm (e (some 1)) (D-1), Nat.mul_comm (e (some 2)) (D-2),
    Nat.mul_comm (e (some 3)) (D-3)]
  simp only [Nat.mul_add]
  have h₁ := hs 1 (e (some 1)) (by omega)
  have h₂ := hs 2 (e (some 2)) (by omega)
  have h₃ := hs 3 (e (some 3)) (by omega)
  omega

private theorem eligible_iff (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (e : SourceExponent) :
    Eligible A D e ↔
      e.weight jetDegreeWeight ≤ 4024 ∧ e.weight jetDerivativeWeight ≤ 1679 ∧
      e (some 3) ≤ 500 ∧ e.weight ExpandedTaper6970.differentiated ≤ cap (e.weight jetDegreeWeight) ∧
      e none < 3000*A + e.weight jetDerivativeWeight - D*(e.weight jetDegreeWeight) := by
  unfold Eligible ExpandedTaper6970.Eligible
  have hw := weight_add D hD e
  have hj := sumIndex e
  have ht := sumTop e
  omega

private theorem fill_succ (q : ℕ) (m : JetExp) (i : Fin 4) (hi : i ≠ 0) : fill q m i = m i := by
  simp [fill, Finsupp.single_eq_of_ne hi]

private theorem fill_zero (q : ℕ) (m : JetExp) : fill q m 0 = m 0 + (q-gradeCap q) := by
  simp [fill]

private theorem trim_succ (q : ℕ) (m : JetExp) (i : Fin 4) (hi : i ≠ 0) : trim q m i = m i := by
  fin_cases i <;> simp_all [trim]

private theorem trim_zero (q : ℕ) (m : JetExp) : trim q m 0 = m 0 - (q-gradeCap q) := by
  simp [trim]

private theorem jetOf_some (e : SourceExponent) (i : Fin 4) : jetOf e i = e (some i) := by
  rfl

private theorem encode_some (u : vectors) (i : Fin 4) : encode u (some i) = fill u.1 u.2.1 i := by
  simp [encode]

private theorem encode_none (u : vectors) : encode u none = u.2.2 := by simp [encode]

private theorem encode_grade (q : ℕ) (m : JetExp) (x : ℕ)
    (hm : m.weight gradeWeight = gradeCap q) :
    (encode ⟨q,m,x⟩).weight jetDegreeWeight = q := by
  rw [sumGrade] at hm
  rw [sumCount, encode_some, encode_some, encode_some, encode_some,
    fill_zero, fill_succ _ _ 1 (by decide), fill_succ _ _ 2 (by decide), fill_succ _ _ 3 (by decide)]
  change (m 0+(q-gradeCap q))+m 1+m 2+m 3 = q
  have hq : gradeCap q ≤ q := min_le_left _ _
  omega

private theorem encode_index (q : ℕ) (m : JetExp) (x : ℕ) :
    (encode ⟨q,m,x⟩).weight jetDerivativeWeight = m.weight oldWeight := by
  rw [sumIndex, sumOld, encode_some, encode_some, encode_some,
    fill_succ _ _ 1 (by decide), fill_succ _ _ 2 (by decide), fill_succ _ _ 3 (by decide)]

private theorem decode_mem (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (e : SourceExponent)
    (he : e ∈ columns A D hD) : decode e ∈ tuples A D := by
  have he' : Eligible A D e := by
    change e ∈ exponents A D
    simpa only [columns, Set.Finite.mem_toFinset] using he
  obtain ⟨hq, hj, ht, hd, hx⟩ := (eligible_iff A D hA hD e).mp he'
  let q := jetCount e
  let m := trim q (jetOf e)
  change ⟨q,m,e none⟩ ∈ tuples A D
  have hv : e (some 1) + e (some 2) + e (some 3) ≤ gradeCap q := by
    rw [sumDifferentiated] at hd
    have h := sumCount e
    exact le_min (by unfold q jetCount; omega) hd
  have hdeg : m.weight gradeWeight = gradeCap q := by
    rw [sumGrade, show m = trim q (jetOf e) by rfl, trim_zero,
      trim_succ _ _ 1 (by decide), trim_succ _ _ 2 (by decide), trim_succ _ _ 3 (by decide)]
    simp only [jetOf_some]
    have h := sumCount e
    change q = _ at h
    have hcap : gradeCap q ≤ q := min_le_left _ _
    omega
  have hidx : m.weight oldWeight = e.weight jetDerivativeWeight := by
    rw [sumOld, sumIndex, show m = trim q (jetOf e) by rfl,
      trim_succ _ _ 1 (by decide), trim_succ _ _ 2 (by decide), trim_succ _ _ 3 (by decide)]
    simp only [jetOf_some]
  have hq' : q ∈ range 4025 := mem_range.mpr (Nat.lt_succ_of_le hq)
  refine mem_sigma.mpr ⟨hq', mem_sigma.mpr ⟨?_,?_⟩⟩
  · exact memBand.mpr ⟨by exact_mod_cast hdeg, by exact_mod_cast hidx.trans_le hj, by
      have htop : m 3 = e (some 3) := by simp [m, trim_succ _ _ 3 (by decide), jetOf_some]
      rw [htop]
      exact_mod_cast ht⟩
  · exact mem_range.mpr (by rwa [width, hidx])

private theorem encode_mem (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (u : vectors)
    (hu : u ∈ tuples A D) : encode u ∈ columns A D hD := by
  obtain ⟨q,m,x⟩ := u
  obtain ⟨hq, hm, hx⟩ := by simpa only [tuples, mem_sigma, mem_range] using hu
  have hme := memBand.mp hm
  have hgrade : m.weight gradeWeight = gradeCap q := by exact_mod_cast hme.1
  have hidx : m.weight oldWeight ≤ 1679 := by exact_mod_cast hme.2.1
  rw [columns, Set.Finite.mem_toFinset]
  change Eligible A D (encode ⟨q,m,x⟩)
  apply (eligible_iff A D hA hD _).mpr
  rw [encode_grade _ _ _ hgrade, encode_index, encode_none]
  refine ⟨by omega, hidx, ?_, ?_, hx⟩
  · rw [encode_some, fill_succ _ _ 3 (by decide)]
    exact_mod_cast hme.2.2
  · rw [sumDifferentiated, encode_some, encode_some, encode_some,
      fill_succ _ _ 1 (by decide), fill_succ _ _ 2 (by decide), fill_succ _ _ 3 (by decide)]
    rw [sumGrade] at hgrade
    have := min_le_right q (cap q)
    unfold gradeCap at hgrade
    change m 1+m 2+m 3 ≤ cap q
    omega

private theorem encode_decode (A D : ℕ) (hA : 0 < A) (hD : 3 < D)
    (e : SourceExponent) (he : e ∈ columns A D hD) : encode (decode e) = e := by
  have he' : Eligible A D e := by
    change e ∈ exponents A D
    simpa only [columns, Set.Finite.mem_toFinset] using he
  obtain ⟨_, _, _, hd, _⟩ := (eligible_iff A D hA hD e).mp he'
  have hv : e (some 1) + e (some 2) + e (some 3) ≤ gradeCap (jetCount e) := by
    rw [sumDifferentiated] at hd
    have h := sumCount e
    exact le_min (by unfold jetCount; omega) hd
  ext v
  cases v with
  | none => rw [encode_none]; rfl
  | some i =>
    rw [encode_some]
    change fill (jetCount e) (trim (jetCount e) (jetOf e)) i = _
    by_cases hi : i = 0
    · subst i
      rw [fill_zero, trim_zero, jetOf_some, Nat.sub_add_cancel]
      have h := sumCount e
      change jetCount e = _ at h
      omega
    · rw [fill_succ _ _ _ hi, trim_succ _ _ _ hi, jetOf_some]

private theorem decode_encode (A D : ℕ) (u : vectors) (hu : u ∈ tuples A D) :
    decode (encode u) = u := by
  obtain ⟨q,m,x⟩ := u
  obtain ⟨_, hm, _⟩ := by simpa only [tuples, mem_sigma, mem_range] using hu
  have hgrade : m.weight gradeWeight = gradeCap q :=
    by exact_mod_cast (memBand.mp hm).1
  have hq : jetCount (encode ⟨q,m,x⟩) = q := encode_grade _ _ _ hgrade
  have hm' : trim q (jetOf (encode ⟨q,m,x⟩)) = m := by
    ext i
    by_cases hi : i = 0
    · subst i
      rw [trim_zero, jetOf_some, encode_some, fill_zero, Nat.add_sub_cancel]
    · rw [trim_succ _ _ _ hi, jetOf_some, encode_some, fill_succ _ _ _ hi]
  simp [decode, hq, hm', encode_none]

theorem card_columns (A D : ℕ) (hA : 0 < A) (hD : 3 < D) :
    (columns A D hD).card = (tuples A D).card := by
  exact Finset.card_bij' (fun e _ => decode e) (fun u _ => encode u)
    (decode_mem A D hA hD) (encode_mem A D hA hD) (encode_decode A D hA hD) (decode_encode A D)



def jetExponents : Set JetExp :=
  {m | m.weight gradeWeight ≤ 4024 ∧ m.weight oldWeight ≤ 1679 ∧
    m 3 ≤ 500 ∧ m 1 + m 2 + m 3 ≤ cap (m.weight gradeWeight)}

theorem jetExponents_finite : jetExponents.Finite :=
  (Finsupp.finite_of_nat_weight_le gradeWeight (fun j => by simp [gradeWeight]) 4024).subset
    (fun _ h => h.1)

noncomputable def jetColumns : Finset JetExp := jetExponents_finite.toFinset

private noncomputable def jetTuples : Finset (Σ _ : ℕ, JetExp) :=
  (range 4025).sigma fun q => cappedColumns (gradeCap q) 1679 500

private theorem jet_mem_source_zero (m : JetExp) :
    (m.optionElim 0) ∈ columns 1000000 4 (by decide) ↔ m ∈ jetExponents := by
  rw [columns, Set.Finite.mem_toFinset]
  change Eligible 1000000 4 (m.optionElim 0) ↔ _
  rw [eligible_iff _ _ (by decide) (by decide), sumCount, sumIndex, sumDifferentiated]
  simp only [Finsupp.optionElim_apply_some, Finsupp.optionElim_apply_none]
  change m 0 + m 1 + m 2 + m 3 ≤ 4024 ∧ m 1 + 2*m 2 + 3*m 3 ≤ 1679 ∧
      m 3 ≤ 500 ∧ m 1 + m 2 + m 3 ≤ cap (m 0 + m 1 + m 2 + m 3) ∧
      0 < 3000*1000000 + (m 1+2*m 2+3*m 3) - 4*(m 0+m 1+m 2+m 3) ↔
    m.weight gradeWeight ≤ 4024 ∧ m.weight oldWeight ≤ 1679 ∧
      m 3 ≤ 500 ∧ m 1+m 2+m 3 ≤ cap (m.weight gradeWeight)
  rw [sumGrade, sumOld]
  omega


theorem jet_card_eq : (jetColumns.card : ℤ) = ∑ q ∈ range 4025, K1_13_2.cappedCount (gradeCap q) 1679 500 := by
  have h : jetColumns.card = jetTuples.card := by
    refine card_bij' (fun m _ => ⟨m.weight gradeWeight, trim (m.weight gradeWeight) m⟩)
      (fun u _ => fill u.1 u.2) ?_ ?_ ?_ ?_
    · intro m hm
      have hmem : m ∈ jetExponents := by simpa only [jetColumns, Set.Finite.mem_toFinset] using hm
      have he := (jet_mem_source_zero m).mpr hmem
      have ht := decode_mem 1000000 4 (by decide) (by decide) (m.optionElim 0) he
      have hg : jetCount (m.optionElim 0) = m.weight gradeWeight := by
        rw [jetCount, sumCount, sumGrade]
        simp only [Finsupp.optionElim_apply_some]
      have hj : jetOf (m.optionElim 0) = m := by ext i; rw [jetOf_some, Finsupp.optionElim_apply_some]
      change decode (m.optionElim 0) ∈ tuples 1000000 4 at ht
      simp only [decode, hg, hj, tuples, mem_sigma] at ht
      exact mem_sigma.mpr ⟨ht.1, ht.2.1⟩
    · rintro ⟨q,m⟩ hm
      have hq : q ∈ range 4025 := (mem_sigma.mp hm).1
      have hJ : m ∈ cappedColumns (gradeCap q) 1679 500 := (mem_sigma.mp hm).2
      have hwidth : 0 < width 1000000 4 q m := by
        have := mem_range.mp hq
        unfold width
        omega
      have h := encode_mem 1000000 4 (by decide) (by decide) ⟨q,m,0⟩
        (mem_sigma.mpr ⟨hq, mem_sigma.mpr ⟨hJ, mem_range.mpr hwidth⟩⟩)
      simpa only [jetColumns, Set.Finite.mem_toFinset] using (jet_mem_source_zero (fill q m)).mp h
    · intro m hm
      have h := encode_decode 1000000 4 (by decide) (by decide) (m.optionElim 0)
        ((jet_mem_source_zero m).mpr (by simpa only [jetColumns, Set.Finite.mem_toFinset] using hm))
      have hg : jetCount (m.optionElim 0) = m.weight gradeWeight := by
        rw [jetCount, sumCount, sumGrade]
        simp only [Finsupp.optionElim_apply_some]
      have hj : jetOf (m.optionElim 0) = m := by ext i; rw [jetOf_some, Finsupp.optionElim_apply_some]
      ext i
      have hi := congrArg (fun e : SourceExponent => e (some i)) h
      simpa only [decode, encode_some, hg, hj, Finsupp.optionElim_apply_some] using hi
    · rintro ⟨q,m⟩ hm
      have hq : q ∈ range 4025 := (mem_sigma.mp hm).1
      have hJ : m ∈ cappedColumns (gradeCap q) 1679 500 := (mem_sigma.mp hm).2
      have hwidth : 0 < width 1000000 4 q m := by
        have := mem_range.mp hq
        unfold width
        omega
      have h := decode_encode 1000000 4 ⟨q,m,0⟩
        (mem_sigma.mpr ⟨hq, mem_sigma.mpr ⟨hJ, mem_range.mpr hwidth⟩⟩)
      have hg : jetCount (encode ⟨q,m,0⟩) = (fill q m).weight gradeWeight := by
        rw [jetCount, sumCount, sumGrade]
        simp only [encode_some]
      have hj : jetOf (encode ⟨q,m,0⟩) = fill q m := by ext i; rw [jetOf_some, encode_some]
      simpa only [decode, hg, hj] using congrArg (fun u : vectors => (⟨u.1, u.2.1⟩ : Σ _ : ℕ, JetExp)) h
  rw [h, jetTuples, card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro q _
  exact capped_card K1_13_2_2_2.proof _ _ _

end
end ExpandedColumns6970

end Merged_Z6970ExpandedColumns

-- merged module Z6970ExpandedCappedArithmetic
section Merged_Z6970ExpandedCappedArithmetic

set_option Elab.async false
set_option maxRecDepth 25000

namespace Low6969GateCell
open scoped BigOperators
/-! PERF (69.62): the `Low6969GateAmb.compute` lower bound evaluated in Nat. `cumulative` over ℤ is
slow in the kernel (Int.div/mod, 8 `denominator` calls per count); `denN`/`dg` are the same
quantities with guarded Nat subtraction. -/
def denN (u : ℕ) : ℕ :=
  1 + (u % 6) * (u % 6 + 1) / 2 + (u / 6) * (22 + 7 * (u % 6) + (u % 6) * (u % 6 - 1) / 2) +
    (57 + 6 * (u % 6)) * ((u / 6) * (u / 6 - 1) / 2) + 6 * (u / 6) * (u / 6 - 1) * (u / 6 - 2)

def dg (v c : ℕ) : ℕ := bif Nat.ble c v then denN (v - c) else 0

def cumPV (V d : ℕ) : ℕ := dg V 0 + dg V (2 * d + 3) + dg V (2 * d + 4) + dg V (2 * d + 5)

def cumQV (V d : ℕ) : ℕ := dg V (d + 1) + dg V (d + 2) + dg V (d + 3) + dg V (3 * d + 6)

def cumP (d u : ℕ) : ℕ := cumPV (min u (3 * d)) d

def cumQ (d u : ℕ) : ℕ := cumQV (min u (3 * d)) d

def cappedN (d u c : ℕ) : ℤ :=
  ((cumP d u : ℤ) - cumQ d u) -
    (bif Nat.ble (c + 1) d && Nat.ble (3 * (c + 1)) u then
      (cumP (d - c - 1) (u - 3 * (c + 1)) : ℤ) - cumQ (d - c - 1) (u - 3 * (c + 1)) else 0)

theorem denN_eq (n : ℕ) : K1_13_2.denominator (n : ℤ) = (denN n : ℤ) := by
  unfold K1_13_2.denominator denN
  rw [if_neg (by omega)]
  have hq : ((n : ℤ) / 6) = ((n / 6 : ℕ) : ℤ) := by omega
  have hr : ((n : ℤ) % 6) = ((n % 6 : ℕ) : ℤ) := by omega
  simp only [hq, hr]
  have hr6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize n % 6 = r at *
  generalize n / 6 = q at *
  rcases q with _ | _ | q <;> interval_cases r <;> push_cast <;> simp <;> ring_nf <;> simp

theorem den_eq (v c : ℕ) : K1_13_2.denominator ((v : ℤ) - (c : ℤ)) = (dg v c : ℤ) := by
  unfold dg
  by_cases h : c ≤ v
  · have : Nat.ble c v = true := Nat.ble_eq_true_of_le h
    rw [this, show (v : ℤ) - c = ((v - c : ℕ) : ℤ) by omega]
    exact denN_eq _
  · have : Nat.ble c v = false := by
      cases e : Nat.ble c v
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    rw [this]
    unfold K1_13_2.denominator
    rw [if_pos (by omega)]
    rfl

theorem cum_eq (d u : ℕ) : K1_13_2.cumulative (d : ℤ) (u : ℤ) = (cumP d u : ℤ) - cumQ d u := by
  unfold K1_13_2.cumulative
  have h0 : (decide ((d : ℤ) < 0) || decide ((u : ℤ) < 0)) = false := by simp
  rw [h0]
  simp only [Bool.false_eq_true, if_false]
  have hv : min (u : ℤ) (3 * (d : ℤ)) = ((min u (3 * d) : ℕ) : ℤ) := by push_cast; rfl
  rw [hv]
  unfold cumP cumQ cumPV cumQV
  generalize min u (3 * d) = V
  have e0 := den_eq V 0
  have e1 := den_eq V (d + 1)
  have e2 := den_eq V (d + 2)
  have e3 := den_eq V (d + 3)
  have e4 := den_eq V (2 * d + 3)
  have e5 := den_eq V (2 * d + 4)
  have e6 := den_eq V (2 * d + 5)
  have e7 := den_eq V (3 * d + 6)
  push_cast at e0 e1 e2 e3 e4 e5 e6 e7
  rw [sub_zero] at e0
  have r1 : (V : ℤ) - d - 1 = V - (d + 1) := by ring
  have r2 : (V : ℤ) - d - 2 = V - (d + 2) := by ring
  have r3 : (V : ℤ) - d - 3 = V - (d + 3) := by ring
  have r4 : (V : ℤ) - 2 * d - 3 = V - (2 * d + 3) := by ring
  have r5 : (V : ℤ) - 2 * d - 4 = V - (2 * d + 4) := by ring
  have r6 : (V : ℤ) - 2 * d - 5 = V - (2 * d + 5) := by ring
  have r7 : (V : ℤ) - 3 * d - 6 = V - (3 * d + 6) := by ring
  rw [r1, r2, r3, r4, r5, r6, r7, e0, e1, e2, e3, e4, e5, e6, e7]
  push_cast
  ring


theorem capped_eq (d u c : ℕ) : K1_13_2.cappedCount (d : ℤ) (u : ℤ) (c : ℤ) = cappedN d u c := by
  unfold K1_13_2.cappedCount cappedN
  rw [if_neg (by omega), cum_eq]
  by_cases h : c + 1 ≤ d ∧ 3 * (c + 1) ≤ u
  · have e1 : (d : ℤ) - c - 1 = ((d - c - 1 : ℕ) : ℤ) := by omega
    have e2 : (u : ℤ) - 3 * ((c : ℤ) + 1) = ((u - 3 * (c + 1) : ℕ) : ℤ) := by omega
    rw [e1, e2, cum_eq]
    have : (Nat.ble (c + 1) d && Nat.ble (3 * (c + 1)) u) = true := by
      simp [Nat.ble_eq, h.1, h.2]
    rw [this]; rfl
  · have : (Nat.ble (c + 1) d && Nat.ble (3 * (c + 1)) u) = false := by
      by_cases h1 : c + 1 ≤ d
      · have h2 : ¬ 3 * (c + 1) ≤ u := fun x => h ⟨h1, x⟩
        have e : Nat.ble (3 * (c + 1)) u = false :=
          Bool.eq_false_iff.mpr (fun e => h2 (Nat.le_of_ble_eq_true e))
        simp [e]
      · have e : Nat.ble (c + 1) d = false :=
          Bool.eq_false_iff.mpr (fun e => h1 (Nat.le_of_ble_eq_true e))
        simp [e]
    rw [this]
    have h2 : K1_13_2.cumulative ((d : ℤ) - c - 1) ((u : ℤ) - 3 * ((c : ℤ) + 1)) = 0 := by
      unfold K1_13_2.cumulative
      rw [if_pos]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    rw [h2]; rfl

def sumUpTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

theorem sumUpTo_eq (f : ℕ → ℤ) (n : ℕ) : sumUpTo f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

end Low6969GateCell

end Merged_Z6970ExpandedCappedArithmetic

end Merged_Z6970ExpandedCappedArithmetic

-- merge9 module Z6970H2307SlopeShape
section Merged_Z6970H2307SlopeShape

section ZMerged_Z6970ExpandedMomentCompute
set_option Elab.async false

-- merged module Z6970ExpandedPrimarySupport
section Merged_Z6970ExpandedPrimarySupport

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

namespace ExpandedPrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (SourcePolynomial SourceExponent Local topWeight toRow)
open P3 (I K node)
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open MvPolynomial (mem_support_iff monomial)
open ExpandedColumns6970
open ExpandedTaper6970 (cap)
open scoped BigOperators

open P0_9_2 (weight_eq_sum map_independent_family pointContact high_monomial_vanishes)
open ExpandedColumns6970 (sumCount sumIndex sumDifferentiated sumGrade sumOld)

def primaryBox : Shape := ⟨4024, 1679, 500⟩

def TrueWeightLE {n : ℕ} (D : ℕ) (P : Row n) (T : ℕ) : Prop :=
  ∀ m ∈ P.support, (P.coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ T

def JetsBounded (P : Row 4) : Prop := ∀ m ∈ P.support, m ∈ jetExponents

theorem row_bounds {A D : ℕ} (Q : Source A D) :
    InBox (shape (toRow Q.1)) primaryBox ∧
    TrueWeightLE D (toRow Q.1) (3000*A-1) ∧ JetsBounded (toRow Q.1) := by
  classical
  have h (m : Fin 4 →₀ ℕ) (hm : m ∈ (toRow Q.1).support) :
      m.sum (fun _ a => a) ≤ 4024 ∧
      m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
      ((toRow Q.1).coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ 3000*A-1 ∧
      m ∈ jetExponents := by
    let n := ((toRow Q.1).coeff m).natDegree
    have hc : (Q.1).coeff (m.optionElim n) ≠ 0 := by
      rw [← MvPolynomial.optionEquivRight_coeff_coeff]
      change ((toRow Q.1).coeff m).coeff n ≠ 0
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact mem_support_iff.mp hm
    have supportBound : ∀ e ∈ Q.1.support, Eligible A D e := Q.2
    obtain ⟨⟨hb, hj, ht, hcap⟩, hw⟩ := supportBound _ (mem_support_iff.mpr hc)
    have hmem : m ∈ jetExponents := by
      change m.weight K1_13_2_2.gradeWeight ≤ 4024 ∧ m.weight K1_13_2_2.oldWeight ≤ 1679 ∧
        m 3 ≤ 500 ∧ m 1+m 2+m 3 ≤ cap (m.weight K1_13_2_2.gradeWeight)
      rw [sumGrade, sumOld]
      rw [sumCount] at hb
      rw [sumIndex] at hj
      rw [sumDifferentiated, sumCount] at hcap
      have htop : m 3 ≤ 500 := by
        simpa only [sumTop, Finsupp.optionElim_apply_some] using ht
      simpa only [Finsupp.optionElim_apply_some] using And.intro hb (And.intro hj (And.intro htop hcap))
    have jb : jetDegreeWeight (d := 3) = (fun v => v.elim 0 (fun _ => 1)) := by
      funext v; cases v <;> rfl
    have ji : jetDerivativeWeight (d := 3) = (fun v => v.elim 0 (fun i => i.val)) := by
      funext v; cases v <;> rfl
    have jw : differentialWeight (d := 3) D =
        (fun v => v.elim 1 (fun i => D - i.val)) := by
      funext v; cases v <;> rfl
    rw [jb] at hb
    rw [ji] at hj
    rw [jw] at hw
    change (m.optionElim n).weight (fun v => v.elim 0 (Pi.single (3 : Fin 4) (1 : ℕ))) ≤ 500 at ht
    simp only [Finsupp.weight_optionElim, zero_mul, zero_add, one_mul] at hb hj ht hw
    rw [Finsupp.weight_single_one_apply] at ht
    rw [weight_eq_sum m (fun _ => 1)] at hb
    rw [weight_eq_sum m (fun i => i.val)] at hj
    rw [weight_eq_sum m (fun i => D - i.val)] at hw
    exact ⟨by simpa only [one_mul] using hb, hj, ht, hw, hmem⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Finset.sup_le fun m hm => (h m hm).1
  · exact Finset.sup_le fun m hm => (h m hm).2.1
  · exact MvPolynomial.degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.1
  · exact fun m hm => (h m hm).2.2.2.1
  · exact fun m hm => (h m hm).2.2.2.2

def nodeMap {A D : ℕ} (x y : Geom) : Source A D →ₗ[Geom] Local :=
  (localConstraintAt 3000 x y).domRestrict (Source A D)

def wordMap (A D : ℕ) (w : I → K) : Source A D →ₗ[Geom] (I → Local) :=
  LinearMap.pi fun i => nodeMap (embed (node i)) (embed (w i))

theorem contact_of_word_kernel {A D : ℕ} (w : I → K) (Q : Source A D) (hQ : wordMap A D w Q = 0) :
    Contact w (toRow Q.1) := by
  intro i S hS
  rw [K1_13_2.atJet_toRow]
  have hi : SatisfiesLocalConstraints (d := 3) 3000 (embed (node i)) (embed (w i)) Q.1 := congrFun hQ i
  have hd := pointContact (embed (node i)) (embed (w i)) Q.1 S hS hi
  with_reducible exact hd

theorem local_range_finite (x y : Geom) :
    Module.Finite Geom (LinearMap.range ((localConstraintAt 3000 x y).domRestrict
      (ExpandedTaper6970.space cap))) := by
  have hsub :
      LinearMap.range ((localConstraintAt 3000 x y).domRestrict (ExpandedTaper6970.space cap)) ≤
        LinearMap.range ((localConstraintAt 3000 0 0).domRestrict ExpandedTaper6970.SourceSpace) := by
    rintro _ ⟨Q, rfl⟩
    let R := globalPointTranslation x y Q.1
    have hR : R ∈ ExpandedTaper6970.space cap := ExpandedTaper6970.translate ExpandedTaper6970.cap_antitone x y Q
    change localConstraintAt 3000 x y Q.1 ∈ _
    rw [localConstraintAt_eq_zero_globalPointTranslation]
    change localConstraintAt 3000 0 0 R ∈ _
    rw [congrArg (localConstraintAt 3000 0 0) R.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hx : e none < 3000
    · obtain ⟨hg, hj, ht, _⟩ := hR he
      have hw := weight_le_add_mul_totalJetDegree 133671 e
      change e.weight (differentialWeight 133671) ≤ e none + 133671 * e.weight jetDegreeWeight at hw
      have hOld : ExpandedTaper6970.SourceEligible e := ⟨hg,hj,ht,by omega⟩
      have hMono : monomial e (R.coeff e) ∈ ExpandedTaper6970.SourceSpace :=
        (MvPolynomial.monomial_mem_restrictSupport Geom).mpr (Or.inl hOld)
      exact ⟨⟨_, hMono⟩, rfl⟩
    · rw [high_monomial_vanishes _ _ (Nat.le_of_not_gt hx)]
      exact Submodule.zero_mem _
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)









end
end ExpandedPrimary6970


end Merged_Z6970ExpandedPrimarySupport

-- merged module Z6970ExpandedRankCharge
section Merged_Z6970ExpandedRankCharge

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

namespace ExpandedWidePrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (Local toRow)
open P3 (I K node)
open ExpandedPrimary6970 (nodeMap wordMap row_bounds primaryBox TrueWeightLE JetsBounded contact_of_word_kernel)
open ExpandedColumns6970
open ExpandedTaper6970 (BlockIndex debit)
open scoped BigOperators
open ExpandedPrimary6970 (local_range_finite)
open P0_9_2 (map_independent_family)

open PolynomialDifferential ReedSolomon.HiddenDerivative

@[irreducible] noncomputable def rankCharge : ℕ := ∑ i : BlockIndex, debit i

theorem rankCharge_eq : rankCharge = ∑ i : BlockIndex, debit i := by
  unfold rankCharge
  rfl

end
end ExpandedWidePrimary6970

end Merged_Z6970ExpandedRankCharge

-- merged module Z6970ExpandedNodeRank
section Merged_Z6970ExpandedNodeRank

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

namespace ExpandedWidePrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (Local toRow)
open P3 (I K node)
open ExpandedPrimary6970 (nodeMap wordMap row_bounds primaryBox TrueWeightLE JetsBounded contact_of_word_kernel)
open ExpandedColumns6970
open ExpandedTaper6970 (BlockIndex debit)
open scoped BigOperators
open ExpandedPrimary6970 (local_range_finite)
open P0_9_2 (map_independent_family)

open PolynomialDifferential ReedSolomon.HiddenDerivative

theorem rank_at_position {A D : ℕ} (x y : Geom) :
    Module.finrank Geom (LinearMap.range (nodeMap (A:=A) (D:=D) x y)) ≤ rankCharge := by
  letI := local_range_finite x y
  have hr := ExpandedTaper6970.local_rank x y
  rw [← rankCharge_eq] at hr
  apply (Submodule.finrank_mono ?_).trans hr
  rintro _ ⟨Q, rfl⟩
  exact ⟨⟨Q.1, fun e he => (Q.2 he).1⟩, rfl⟩

end
end ExpandedWidePrimary6970

end Merged_Z6970ExpandedNodeRank

-- merged module Z6970ExpandedWordRank
section Merged_Z6970ExpandedWordRank

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

namespace ExpandedWidePrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (Local toRow)
open P3 (I K node)
open ExpandedPrimary6970 (nodeMap wordMap row_bounds primaryBox TrueWeightLE JetsBounded contact_of_word_kernel)
open ExpandedColumns6970
open ExpandedTaper6970 (BlockIndex debit)
open scoped BigOperators
open ExpandedPrimary6970 (local_range_finite)
open P0_9_2 (map_independent_family)

open PolynomialDifferential ReedSolomon.HiddenDerivative

private theorem sumConstant {ι : Type*} [Fintype ι] (n : ℕ) :
    (∑ _ : ι, n) = Fintype.card ι * n := by
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

theorem word_rank (A D : ℕ) (hD : 3<D) (w : I → K) :
    Module.finrank Geom (LinearMap.range (wordMap A D w)) ≤ 262144 * rankCharge := by
  letI : Fact (3<D) := ⟨hD⟩
  let nmap (i : I) := nodeMap (A:=A) (D:=D) (embed (node i)) (embed (w i))
  let B (i : I) := LinearMap.range (nmap i)
  let f : Source A D →ₗ[Geom] (∀ i, B i) := LinearMap.pi fun i => (nmap i).rangeRestrict
  let g : (∀ i, B i) →ₗ[Geom] (I → Local) :=
    LinearMap.pi fun i => (B i).subtype.comp (LinearMap.proj i)
  have hw : wordMap A D w = g.comp f := rfl
  rw [hw]
  calc
    _ ≤ Module.finrank Geom (LinearMap.range g) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range f g)
    _ ≤ Module.finrank Geom (∀ i, B i) := g.finrank_range_le
    _ = ∑ i, Module.finrank Geom (B i) := Module.finrank_pi_fintype Geom
    _ ≤ ∑ _ : I, rankCharge := Finset.sum_le_sum fun i _ => rank_at_position _ _
    _ = _ := by
      have hc : Fintype.card I = 262144 := Fintype.card_fin _
      exact (sumConstant (ι := I) rankCharge).trans
        (congrArg (fun n : ℕ => n*rankCharge) hc)

end
end ExpandedWidePrimary6970

end Merged_Z6970ExpandedWordRank

-- merged module Z6970ExpandedMoments
section Merged_Z6970ExpandedMoments

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ExpandedColumns6970
open Finset
open K1_13_2 (cappedCount cumulative)
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open scoped BigOperators

private theorem mem_band {d u t : ℤ} {e : JetExp} :
    e ∈ cappedColumns d u t ↔
      (e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u ∧ (e 3 : ℤ) ≤ t := by
  rw [mem_cappedColumns, K1_13_2_2.mem_cumulativeColumns]
  change (((e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u) ∧
    (e 3 : ℤ) ≤ t) ↔ _
  exact and_assoc

def indexMoment (d : ℕ) : ℤ :=
  24 * (1679 * cappedCount (d : ℤ) 1679 500 -
    ∑ u ∈ Finset.range 1679, cappedCount (d : ℤ) (u : ℤ) 500)

def sourceCount : ℤ := ∑ q ∈ range 4025, cappedCount (gradeCap q) 1679 500

def sourceDegree : ℤ := ∑ q ∈ range 4025, (q : ℤ) * cappedCount (gradeCap q) 1679 500

def sourceIndex24 : ℤ := ∑ q ∈ range 4025, indexMoment (gradeCap q)

private theorem count_range_ge (v j : ℕ) :
    (∑ u ∈ range j, if v ≤ u then (1 : ℕ) else 0) = j-v := by
  have hset : (range j).filter (fun u => v ≤ u) = Ico v j := by
    ext x
    simp [and_comm]
  rw [← sum_filter, ← card_eq_sum_ones, hset, Nat.card_Ico]

theorem indexMoment_eq (d : ℕ) :
    indexMoment d = 24 * ∑ e ∈ cappedColumns d 1679 500, (e.weight oldWeight : ℤ) := by
  let F := cappedColumns d 1679 500
  have hfilter (u : ℕ) (hu : u < 1679) :
      cappedColumns d u 500 = F.filter (fun m => m.weight oldWeight ≤ u) := by
    ext m
    simp only [F, mem_filter, mem_band]
    change ((m.weight K1_13_2_2.gradeWeight : ℤ) = d ∧ (m.weight oldWeight : ℤ) ≤ u ∧ (m 3 : ℤ) ≤ 500) ↔
      (((m.weight K1_13_2_2.gradeWeight : ℤ) = d ∧ (m.weight oldWeight : ℤ) ≤ 1679 ∧ (m 3 : ℤ) ≤ 500) ∧
        m.weight oldWeight ≤ u)
    constructor
    · rintro ⟨ha,hb,hc⟩; exact ⟨⟨ha, by omega, hc⟩, by omega⟩
    · rintro ⟨⟨ha,hb,hc⟩,hd⟩; exact ⟨ha, by omega, hc⟩
  have hswap : (∑ u ∈ range 1679, (cappedColumns d u 500).card) =
      ∑ e ∈ F, (1679 - e.weight oldWeight) := by
    calc
      _ = ∑ u ∈ range 1679, ∑ e ∈ F, if e.weight oldWeight ≤ u then 1 else 0 := by
        apply sum_congr rfl
        intro u hu
        rw [hfilter u (mem_range.mp hu), card_eq_sum_ones, sum_filter]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun e _ => count_range_ge _ _
  have hcast : (∑ u ∈ range 1679, cappedCount d (u : ℤ) 500) =
      ∑ e ∈ F, (1679 - (e.weight oldWeight : ℤ)) := by
    have hu (u : ℕ) := capped_card K1_13_2_2_2.proof (d : ℤ) (u : ℤ) 500
    simp_rw [← hu]
    rw [← Nat.cast_sum, hswap, Nat.cast_sum]
    apply sum_congr rfl
    intro e he
    have h := (mem_band.mp he).2.1
    rw [Nat.cast_sub (by exact_mod_cast h), Nat.cast_ofNat]
  unfold indexMoment
  rw [hcast, ← capped_card K1_13_2_2_2.proof d 1679 500]
  have hF : (cappedColumns d 1679 500).card = F.card := rfl
  rw [hF, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  ring

private theorem scaled_grade_columns (A D q : ℕ)
    (hb : D*q ≤ 3000*A) :
    24 * (∑ e ∈ cappedColumns (gradeCap q) 1679 500, (width A D q e : ℤ)) =
      (24 * (3000*(A : ℤ) - (D : ℤ)*q)) * cappedCount (gradeCap q) 1679 500 +
        indexMoment (gradeCap q) := by
  let d := gradeCap q
  have hwidth (e : JetExp) :
      (width A D q e : ℤ) = ((3000 : ℤ)*A - D*q) + e.weight oldWeight := by
    have hsub : D*q ≤ 3000*A + e.weight oldWeight := by omega
    simp only [width, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp_rw [hwidth]
  rw [Finset.sum_add_distrib, mul_add]
  rw [indexMoment_eq, ← capped_card K1_13_2_2_2.proof (gradeCap q : ℤ) 1679 500]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem scaled_columns (A D : ℕ) (hA : 0<A) (hD : 3<D) (hb : D*4024 ≤ 3000*A) :
    24 * ((columns A D hD).card : ℤ) =
      24*(3000*(A : ℤ))*sourceCount - (24*(D : ℤ))*sourceDegree + sourceIndex24 := by
  rw [card_columns A D hA hD]
  simp only [tuples, card_sigma, card_range, Nat.cast_sum]
  rw [mul_sum]
  have hsum : (∑ q ∈ range 4025,
      24 * (∑ e ∈ cappedColumns (gradeCap q) 1679 500, (width A D q e : ℤ))) =
      ∑ q ∈ range 4025,
        (24*(3000*(A : ℤ))*cappedCount (gradeCap q) 1679 500 -
          (24*(D : ℤ))*((q : ℤ)*cappedCount (gradeCap q) 1679 500) + indexMoment (gradeCap q)) := by
    apply sum_congr rfl
    intro q hq
    have hq' : q ≤ 4024 := by have := mem_range.mp hq; omega
    rw [scaled_grade_columns A D q
      ((Nat.mul_le_mul_left D hq').trans hb)]
    ring
  rw [hsum, sum_add_distrib, sum_sub_distrib]
  simp only [sourceCount, sourceDegree, sourceIndex24, mul_sum]

end ExpandedColumns6970

end Merged_Z6970ExpandedMoments

-- merged module Z6970ExpandedMomentCompute
section Merged_Z6970ExpandedMomentCompute

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

namespace ExpandedColumns6970
open Finset
open K1_13_2 (cappedCount cumulative)
open TaperMoments (cumPrefix cumulative_prefix)
open scoped BigOperators

def signedPrefix (d : ℤ) (n : ℕ) : ℤ := if d < 0 then 0 else cumPrefix d.toNat n

private theorem signedPrefix_eq (d : ℤ) (n : ℕ) :
    signedPrefix d n = 24 * ∑ u ∈ range n, cumulative d (u : ℤ) := by
  by_cases hd : d < 0
  · simp [signedPrefix, cumulative, hd]
  · have hc : (d.toNat : ℤ) = d := by omega
    simpa only [signedPrefix, if_neg hd, hc] using (cumulative_prefix d.toNat n).symm

private theorem shift_prefix (d : ℤ) :
    (∑ u ∈ range 1679, cumulative d ((u : ℤ)-1503)) =
      ∑ u ∈ range 176, cumulative d (u : ℤ) := by
  calc
    _ = ∑ u ∈ range (1503+176), cumulative d ((u : ℤ)-1503) := rfl
    _ = _ := by
      rw [sum_range_add]
      have hzero : (∑ u ∈ range 1503, cumulative d ((u : ℤ)-1503)) = 0 := by
        apply sum_eq_zero
        intro u hu
        have hu' := mem_range.mp hu
        have h : (u : ℤ)-1503 < 0 := by omega
        simp [cumulative,h]
      rw [hzero, zero_add]
      apply sum_congr rfl
      intro u _
      have hu : (((1503+u : ℕ) : ℤ)-1503) = u := by push_cast; ring
      exact congrArg (cumulative d) hu

theorem indexMomentFast (d : ℕ) :
    indexMoment d = 24*1679*cappedCount (d : ℤ) 1679 500 -
      signedPrefix d 1679 + signedPrefix ((d : ℤ)-501) 176 := by
  unfold indexMoment
  have hsum : (∑ u ∈ range 1679, cappedCount (d : ℤ) (u : ℤ) 500) =
      (∑ u ∈ range 1679, cumulative (d : ℤ) (u : ℤ)) -
      ∑ u ∈ range 176, cumulative ((d : ℤ)-501) (u : ℤ) := by
    simp only [cappedCount, show ¬ (500 : ℤ) < 0 by decide, if_false]
    rw [sum_sub_distrib]
    have hx : (d : ℤ)-500-1 = (d : ℤ)-501 := by ring
    simp only [hx, show (3 : ℤ)*(500+1)=1503 by decide]
    exact congrArg (fun z : ℤ => (∑ u ∈ range 1679, cumulative (d : ℤ) (u : ℤ))-z)
      (shift_prefix ((d : ℤ)-501))
  rw [hsum, signedPrefix_eq, signedPrefix_eq]
  ring

abbrev TripleMoment := ℤ × ℤ × ℤ

def addMoment (a b : TripleMoment) : TripleMoment :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

def computeRow (q : ℕ) : TripleMoment :=
  let d := gradeCap q
  let c := cappedCount (d : ℤ) 1679 500
  (c, q*c, 24*1679*c - signedPrefix d 1679 + signedPrefix ((d : ℤ)-501) 176)

def compute (lo : ℕ) : ℕ → TripleMoment
  | 0 => (0,0,0)
  | n+1 => addMoment (compute lo n) (computeRow (lo+n))

theorem compute_eq (lo n : ℕ) :
    compute lo n =
      (∑ i ∈ range n, cappedCount (gradeCap (lo+i)) 1679 500,
       ∑ i ∈ range n, ((lo+i : ℕ) : ℤ)*cappedCount (gradeCap (lo+i)) 1679 500,
       ∑ i ∈ range n, indexMoment (gradeCap (lo+i))) := by
  induction n with
  | zero => simp [compute]
  | succ n ih => simp only [compute, ih, addMoment, computeRow, sum_range_succ, indexMomentFast]

theorem compute_add (lo a b : ℕ) : compute lo (a+b) =
    addMoment (compute lo a) (compute (lo+a) b) := by
  induction b with
  | zero => simp [compute, addMoment]
  | succ b ih =>
      rw [show a+(b+1) = a+b+1 by omega, compute, compute, ih,
        Nat.add_assoc lo a b]
      rcases compute lo a with ⟨a0,a1,a2⟩
      rcases compute (lo+a) b with ⟨b0,b1,b2⟩
      rcases computeRow (lo+a+b) with ⟨c0,c1,c2⟩
      simp [addMoment,Int.add_assoc,Nat.add_assoc]

end ExpandedColumns6970

end Merged_Z6970ExpandedMomentCompute

end ZMerged_Z6970ExpandedMomentCompute

section ZMerged_Z6970ExpandedMomentData
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace ExpandedColumns6970

private theorem m0_31 : compute 0 31 = (46376, 1113024, 40068864) := by decide +kernel
private theorem m31_62 : compute 31 31 = (630664, 31926528, 1149355008) := by decide +kernel
private theorem m0_62 : compute 0 62 = (677040, 33039552, 1189423872) := by
  rw [show 62 = 31+31 by decide, compute_add, m0_31]
  change addMoment _ (compute 31 31) = _
  rw [m31_62]
  rfl
private theorem m62_93 : compute 62 31 = (2644920, 211456704, 7612441344) := by decide +kernel
private theorem m93_125 : compute 93 32 = (7346040, 813769344, 29295696384) := by decide +kernel
private theorem m62_125 : compute 62 63 = (9990960, 1025226048, 36908137728) := by
  rw [show 63 = 31+32 by decide, compute_add, m62_93]
  change addMoment _ (compute 93 32) = _
  rw [m93_125]
  rfl
private theorem m0_125 : compute 0 125 = (10668000, 1058265600, 38097561600) := by
  rw [show 125 = 62+63 by decide, compute_add, m0_62]
  change addMoment _ (compute 62 63) = _
  rw [m62_125]
  rfl
private theorem m125_156 : compute 125 31 = (14969001, 2120722524, 76346010864) := by decide +kernel
private theorem m156_188 : compute 156 32 = (28090344, 4858622688, 174910416768) := by decide +kernel
private theorem m125_188 : compute 125 63 = (43059345, 6979345212, 251256427632) := by
  rw [show 63 = 31+32 by decide, compute_add, m125_156]
  change addMoment _ (compute 156 32) = _
  rw [m156_188]
  rfl
private theorem m188_219 : compute 188 31 = (44764620, 9139387884, 329017963824) := by decide +kernel
private theorem m219_251 : compute 219 32 = (70870536, 16695501504, 601038054144) := by decide +kernel
private theorem m188_251 : compute 188 63 = (115635156, 25834889388, 930056017968) := by
  rw [show 63 = 31+32 by decide, compute_add, m188_219]
  change addMoment _ (compute 219 32) = _
  rw [m219_251]
  rfl
private theorem m125_251 : compute 125 126 = (158694501, 32814234600, 1181312445600) := by
  rw [show 126 = 63+63 by decide, compute_add, m125_188]
  change addMoment _ (compute 188 63) = _
  rw [m188_251]
  rfl
private theorem m0_251 : compute 0 251 = (169362501, 33872500200, 1219410007200) := by
  rw [show 251 = 125+126 by decide, compute_add, m0_125]
  change addMoment _ (compute 125 126) = _
  rw [m125_251]
  rfl
private theorem m251_282 : compute 251 31 = (99783234, 26631461028, 958732597008) := by decide +kernel
private theorem m282_314 : compute 282 32 = (143688120, 42869636064, 1543306898304) := by decide +kernel
private theorem m251_314 : compute 251 63 = (243471354, 69501097092, 2502039495312) := by
  rw [show 63 = 31+32 by decide, compute_add, m251_282]
  change addMoment _ (compute 282 32) = _
  rw [m282_314]
  rfl
private theorem m314_345 : compute 314 31 = (187776300, 61914317364, 2228915425104) := by decide +kernel
private theorem m345_377 : compute 345 32 = (254544600, 91942635648, 3309934883328) := by decide +kernel
private theorem m314_377 : compute 314 63 = (442320900, 153856953012, 5538850308432) := by
  rw [show 63 = 31+32 by decide, compute_add, m314_345]
  change addMoment _ (compute 345 32) = _
  rw [m345_377]
  rfl
private theorem m251_377 : compute 251 126 = (685792254, 223358050104, 8040889803744) := by
  rw [show 126 = 63+63 by decide, compute_add, m251_314]
  change addMoment _ (compute 314 63) = _
  rw [m314_377]
  rfl
private theorem m377_408 : compute 377 31 = (316495275, 124258699464, 4473313180704) := by decide +kernel
private theorem m408_440 : compute 408 32 = (411441480, 174492488544, 6281729587584) := by decide +kernel
private theorem m377_440 : compute 377 63 = (727936755, 298751188008, 10755042768288) := by
  rw [show 63 = 31+32 by decide, compute_add, m377_408]
  change addMoment _ (compute 408 32) = _
  rw [m408_440]
  rfl
private theorem m440_471 : compute 440 31 = (493691616, 224888717064, 8095993814304) := by decide +kernel
private theorem m471_503 : compute 471 32 = (622380259, 303113559539, 10912088053224) := by decide +kernel
private theorem m440_503 : compute 440 63 = (1116071875, 528002276603, 19008081867528) := by
  rw [show 63 = 31+32 by decide, compute_add, m440_471]
  change addMoment _ (compute 471 32) = _
  rw [m471_503]
  rfl
private theorem m377_503 : compute 377 126 = (1844008630, 826753464611, 29763124635816) := by
  rw [show 126 = 63+63 by decide, compute_add, m377_440]
  change addMoment _ (compute 440 63) = _
  rw [m440_503]
  rfl
private theorem m251_503 : compute 251 252 = (2529800884, 1050111514715, 37804014439560) := by
  rw [show 252 = 126+126 by decide, compute_add, m251_377]
  change addMoment _ (compute 377 126) = _
  rw [m377_503]
  rfl
private theorem m0_503 : compute 0 503 = (2699163385, 1083984014915, 39023424446760) := by
  rw [show 503 = 251+252 by decide, compute_add, m0_251]
  change addMoment _ (compute 251 252) = _
  rw [m251_503]
  rfl
private theorem m503_534 : compute 503 31 = (727057880, 376950830200, 13569167566800) := by decide +kernel
private theorem m534_565 : compute 534 31 = (864274265, 474859936725, 17082195899400) := by decide +kernel
private theorem m503_565 : compute 503 62 = (1591332145, 851810766925, 30651363466200) := by
  rw [show 62 = 31+31 by decide, compute_add, m503_534]
  change addMoment _ (compute 534 31) = _
  rw [m534_565]
  rfl
private theorem m565_596 : compute 565 31 = (1016415605, 589932928274, 21186252190608) := by decide +kernel
private theorem m596_628 : compute 596 32 = (1224234560, 749112453968, 26821440580416) := by decide +kernel
private theorem m565_628 : compute 565 63 = (2240650165, 1339045382242, 48007692771024) := by
  rw [show 63 = 31+32 by decide, compute_add, m565_596]
  change addMoment _ (compute 596 32) = _
  rw [m596_628]
  rfl
private theorem m503_628 : compute 503 125 = (3831982310, 2190856149167, 78659056237224) := by
  rw [show 125 = 62+63 by decide, compute_add, m503_565]
  change addMoment _ (compute 565 63) = _
  rw [m565_628]
  rfl
private theorem m628_659 : compute 628 31 = (1368026125, 880116122119, 31339523384688) := by decide +kernel
private theorem m659_691 : compute 659 32 = (1609143140, 1085908883553, 38332059300072) := by decide +kernel
private theorem m628_691 : compute 628 63 = (2977169265, 1966025005672, 69671582684760) := by
  rw [show 63 = 31+32 by decide, compute_add, m628_659]
  change addMoment _ (compute 659 32) = _
  rw [m659_691]
  rfl
private theorem m691_722 : compute 691 31 = (1754592872, 1239243075528, 43231872096456) := by decide +kernel
private theorem m722_754 : compute 722 32 = (2014705784, 1486395253736, 51106585586112) := by decide +kernel
private theorem m691_754 : compute 691 63 = (3769298656, 2725638329264, 94338457682568) := by
  rw [show 63 = 31+32 by decide, compute_add, m691_722]
  change addMoment _ (compute 722 32) = _
  rw [m722_754]
  rfl
private theorem m628_754 : compute 628 126 = (6746467921, 4691663334936, 164010040367328) := by
  rw [show 126 = 63+63 by decide, compute_add, m628_691]
  change addMoment _ (compute 691 63) = _
  rw [m691_754]
  rfl
private theorem m503_754 : compute 503 251 = (10578450231, 6882519484103, 242669096604552) := by
  rw [show 251 = 125+126 by decide, compute_add, m503_628]
  change addMoment _ (compute 628 126) = _
  rw [m628_754]
  rfl
private theorem m754_785 : compute 754 31 = (2146926078, 1651476584398, 55839750976344) := by decide +kernel
private theorem m785_817 : compute 785 32 = (2412079712, 1931389514256, 64093923786816) := by decide +kernel
private theorem m754_817 : compute 754 63 = (4559005790, 3582866098654, 119933674763160) := by
  rw [show 63 = 31+32 by decide, compute_add, m754_785]
  change addMoment _ (compute 785 32) = _
  rw [m785_817]
  rfl
private theorem m817_848 : compute 817 31 = (2517758975, 2095221379674, 68127842296032) := by decide +kernel
private theorem m848_880 : compute 848 32 = (2773692664, 2395538877304, 76203264166656) := by decide +kernel
private theorem m817_880 : compute 817 63 = (5291451639, 4490760256978, 144331106462688) := by
  rw [show 63 = 31+32 by decide, compute_add, m817_848]
  change addMoment _ (compute 848 32) = _
  rw [m848_880]
  rfl
private theorem m754_880 : compute 754 126 = (9850457429, 8073626355632, 264264781225848) := by
  rw [show 126 = 63+63 by decide, compute_add, m754_817]
  change addMoment _ (compute 817 63) = _
  rw [m817_880]
  rfl
private theorem m880_911 : compute 880 31 = (2843816215, 2545598088137, 79136546639712) := by decide +kernel
private theorem m911_943 : compute 911 32 = (3084875200, 2858524635152, 86788305825792) := by decide +kernel
private theorem m880_943 : compute 880 63 = (5928691415, 5404122723289, 165924852465504) := by
  rw [show 63 = 31+32 by decide, compute_add, m880_911]
  change addMoment _ (compute 911 32) = _
  rw [m911_943]
  rfl
private theorem m943_974 : compute 943 31 = (3121594416, 2990811123760, 88655254801992) := by decide +kernel
private theorem m974_1006 : compute 974 32 = (3348175720, 3313345551424, 95877124406592) := by decide +kernel
private theorem m943_1006 : compute 943 63 = (6469770136, 6304156675184, 184532379208584) := by
  rw [show 63 = 31+32 by decide, compute_add, m943_974]
  change addMoment _ (compute 974 32) = _
  rw [m974_1006]
  rfl
private theorem m880_1006 : compute 880 126 = (12398461551, 11708279398473, 350457231674088) := by
  rw [show 126 = 63+63 by decide, compute_add, m880_943]
  change addMoment _ (compute 943 63) = _
  rw [m943_1006]
  rfl
private theorem m754_1006 : compute 754 252 = (22248918980, 19781905754105, 614722012899936) := by
  rw [show 252 = 126+126 by decide, compute_add, m754_880]
  change addMoment _ (compute 880 126) = _
  rw [m880_1006]
  rfl
private theorem m503_1006 : compute 503 503 = (32827369211, 26664425238208, 857391109504488) := by
  rw [show 503 = 251+252 by decide, compute_add, m503_754]
  change addMoment _ (compute 754 252) = _
  rw [m754_1006]
  rfl
private theorem m0_1006 : compute 0 1006 = (35526532596, 27748409253123, 896414533951248) := by
  rw [show 1006 = 503+503 by decide, compute_add, m0_503]
  change addMoment _ (compute 503 503) = _
  rw [m503_1006]
  rfl
private theorem m1006_1037 : compute 1006 31 = (3354924778, 3425647890650, 96768269324736) := by decide +kernel
private theorem m1037_1068 : compute 1037 31 = (3454603422, 3634487736896, 100272176266968) := by decide +kernel
private theorem m1006_1068 : compute 1006 62 = (6809528200, 7060135627546, 197040445591704) := by
  rw [show 62 = 31+31 by decide, compute_add, m1006_1037]
  change addMoment _ (compute 1037 31) = _
  rw [m1037_1068]
  rfl
private theorem m1068_1099 : compute 1068 31 = (3544920244, 3839369997484, 103469376602016) := by decide +kernel
private theorem m1099_1131 : compute 1099 32 = (3744574720, 4173547042672, 109848133454592) := by decide +kernel
private theorem m1068_1131 : compute 1068 63 = (7289494964, 8012917040156, 213317510056608) := by
  rw [show 63 = 31+32 by decide, compute_add, m1068_1099]
  change addMoment _ (compute 1099 32) = _
  rw [m1099_1131]
  rfl
private theorem m1006_1131 : compute 1006 125 = (14099023164, 15073052667702, 410357955648312) := by
  rw [show 125 = 62+63 by decide, compute_add, m1006_1068]
  change addMoment _ (compute 1068 63) = _
  rw [m1068_1131]
  rfl
private theorem m1131_1162 : compute 1131 31 = (3701534325, 4242135493762, 109071213725712) := by decide +kernel
private theorem m1162_1194 : compute 1162 32 = (3888771976, 4579201588320, 115042057372992) := by decide +kernel
private theorem m1131_1194 : compute 1131 63 = (7590306301, 8821337082082, 224113271098704) := by
  rw [show 63 = 31+32 by decide, compute_add, m1131_1162]
  change addMoment _ (compute 1162 32) = _
  rw [m1162_1194]
  rfl
private theorem m1194_1225 : compute 1194 31 = (3825266233, 4624884738649, 113559089569056) := by decide +kernel
private theorem m1225_1257 : compute 1225 32 = (4001026720, 4963405715800, 119141816261952) := by decide +kernel
private theorem m1194_1257 : compute 1194 63 = (7826292953, 9588290454449, 232700905831008) := by
  rw [show 63 = 31+32 by decide, compute_add, m1194_1225]
  change addMoment _ (compute 1225 32) = _
  rw [m1225_1257]
  rfl
private theorem m1131_1257 : compute 1131 126 = (15416599254, 18409627536531, 456814176929712) := by
  rw [show 126 = 63+63 by decide, compute_add, m1131_1194]
  change addMoment _ (compute 1194 63) = _
  rw [m1194_1257]
  rfl
private theorem m1006_1257 : compute 1006 251 = (29515622418, 33482680204233, 867172132578024) := by
  rw [show 251 = 125+126 by decide, compute_add, m1006_1131]
  change addMoment _ (compute 1131 126) = _
  rw [m1131_1257]
  rfl
private theorem m1257_1288 : compute 1257 31 = (3919991697, 4986332928736, 117042439222128) := by decide +kernel
private theorem m1288_1320 : compute 1288 32 = (4085339704, 5325337270584, 122263399923456) := by decide +kernel
private theorem m1257_1320 : compute 1257 63 = (8005331401, 10311670199320, 239305839145584) := by
  rw [show 63 = 31+32 by decide, compute_add, m1257_1288]
  change addMoment _ (compute 1288 32) = _
  rw [m1288_1320]
  rfl
private theorem m1320_1351 : compute 1320 31 = (3989586445, 5326171942987, 119636557836192) := by decide +kernel
private theorem m1351_1383 : compute 1351 32 = (4145711680, 5665182287632, 124528847296512) := by decide +kernel
private theorem m1320_1383 : compute 1320 63 = (8135298125, 10991354230619, 244165405132704) := by
  rw [show 63 = 31+32 by decide, compute_add, m1320_1351]
  change addMoment _ (compute 1351 32) = _
  rw [m1351_1383]
  rfl
private theorem m1257_1383 : compute 1257 126 = (16140629526, 21303024429939, 483471244278288) := by
  rw [show 126 = 63+63 by decide, compute_add, m1257_1320]
  change addMoment _ (compute 1320 63) = _
  rw [m1320_1383]
  rfl
private theorem m1383_1414 : compute 1383 31 = (4037926206, 5645070345220, 121462600704312) := by decide +kernel
private theorem m1414_1446 : compute 1414 32 = (4186143400, 5984134991424, 126066246457152) := by decide +kernel
private theorem m1383_1446 : compute 1383 63 = (8224069606, 11629205336644, 247528847161464) := by
  rw [show 63 = 31+32 by decide, compute_add, m1383_1414]
  change addMoment _ (compute 1414 32) = _
  rw [m1414_1446]
  rfl
private theorem m1446_1477 : compute 1446 31 = (4068886708, 5944673381500, 122647583180736) := by decide +kernel
private theorem m1477_1509 : compute 1477 32 = (4210635616, 6284397795928, 127009734618432) := by decide +kernel
private theorem m1446_1509 : compute 1446 63 = (8279522324, 12229071177428, 249657317799168) := by
  rw [show 63 = 31+32 by decide, compute_add, m1446_1477]
  change addMoment _ (compute 1477 32) = _
  rw [m1477_1509]
  rfl
private theorem m1383_1509 : compute 1383 126 = (16503591930, 23858276514072, 497186164960632) := by
  rw [show 126 = 63+63 by decide, compute_add, m1383_1446]
  change addMoment _ (compute 1446 63) = _
  rw [m1446_1509]
  rfl
private theorem m1257_1509 : compute 1257 252 = (32644221456, 45161300944011, 980657409238920) := by
  rw [show 252 = 126+126 by decide, compute_add, m1257_1383]
  change addMoment _ (compute 1383 126) = _
  rw [m1383_1509]
  rfl
private theorem m1006_1509 : compute 1006 503 = (62159843874, 78643981148244, 1847829541816944) := by
  rw [show 503 = 251+252 by decide, compute_add, m1006_1257]
  change addMoment _ (compute 1257 252) = _
  rw [m1257_1509]
  rfl
private theorem m1509_1540 : compute 1509 31 = (4086343680, 6227602982872, 123324380761512) := by decide +kernel
private theorem m1540_1571 : compute 1540 31 = (4091158410, 6361761122062, 123512935297632) := by decide +kernel
private theorem m1509_1571 : compute 1509 62 = (8177502090, 12589364104934, 246837316059144) := by
  rw [show 62 = 31+31 by decide, compute_add, m1509_1540]
  change addMoment _ (compute 1540 31) = _
  rw [m1540_1571]
  rfl
private theorem m1571_1602 : compute 1571 31 = (4094103755, 6493254121542, 123628996811712) := by decide +kernel
private theorem m1602_1634 : compute 1602 32 = (4227772616, 6838424947680, 127680502170432) := by decide +kernel
private theorem m1571_1634 : compute 1571 63 = (8321876371, 13331679069222, 251309498982144) := by
  rw [show 63 = 31+32 by decide, compute_add, m1571_1602]
  change addMoment _ (compute 1602 32) = _
  rw [m1602_1634]
  rfl
private theorem m1509_1634 : compute 1509 125 = (16499378461, 25921043174156, 498146815041288) := by
  rw [show 125 = 62+63 by decide, compute_add, m1509_1571]
  change addMoment _ (compute 1571 63) = _
  rw [m1571_1634]
  rfl
private theorem m1634_1665 : compute 1634 31 = (4096241883, 6754703509619, 123713900869536) := by decide +kernel
private theorem m1665_1697 : compute 1665 32 = (4228480736, 7105961894068, 127708760597664) := by decide +kernel
private theorem m1634_1697 : compute 1634 63 = (8324722619, 13860665403687, 251422661467200) := by
  rw [show 63 = 31+32 by decide, compute_add, m1634_1665]
  change addMoment _ (compute 1665 32) = _
  rw [m1665_1697]
  rfl
private theorem m1697_1728 : compute 1697 31 = (4096342015, 7012937529680, 123717914210400) := by decide +kernel
private theorem m1728_1760 : compute 1728 32 = (4228482080, 7372358506480, 127708814668800) := by decide +kernel
private theorem m1697_1760 : compute 1697 63 = (8324824095, 14385296036160, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m1697_1728]
  change addMoment _ (compute 1728 32) = _
  rw [m1728_1760]
  rfl
private theorem m1634_1760 : compute 1634 126 = (16649546714, 28245961439847, 502849390346400) := by
  rw [show 126 = 63+63 by decide, compute_add, m1634_1697]
  change addMoment _ (compute 1697 63) = _
  rw [m1697_1760]
  rfl
private theorem m1509_1760 : compute 1509 251 = (33148925175, 54167004614003, 1000996205387688) := by
  rw [show 251 = 125+126 by decide, compute_add, m1509_1634]
  change addMoment _ (compute 1634 126) = _
  rw [m1634_1760]
  rfl
private theorem m1760_1791 : compute 1760 31 = (4096342015, 7271007076625, 123717914210400) := by decide +kernel
private theorem m1791_1823 : compute 1791 32 = (4228482080, 7638752877520, 127708814668800) := by decide +kernel
private theorem m1760_1823 : compute 1760 63 = (8324824095, 14909759954145, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m1760_1791]
  change addMoment _ (compute 1791 32) = _
  rw [m1791_1823]
  rfl
private theorem m1823_1854 : compute 1823 31 = (4096342015, 7529076623570, 123717914210400) := by decide +kernel
private theorem m1854_1886 : compute 1854 32 = (4228482080, 7905147248560, 127708814668800) := by decide +kernel
private theorem m1823_1886 : compute 1823 63 = (8324824095, 15434223872130, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m1823_1854]
  change addMoment _ (compute 1854 32) = _
  rw [m1854_1886]
  rfl
private theorem m1760_1886 : compute 1760 126 = (16649648190, 30343983826275, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m1760_1823]
  change addMoment _ (compute 1823 63) = _
  rw [m1823_1886]
  rfl
private theorem m1886_1917 : compute 1886 31 = (4096342015, 7787146170515, 123717914210400) := by decide +kernel
private theorem m1917_1949 : compute 1917 32 = (4228482080, 8171541619600, 127708814668800) := by decide +kernel
private theorem m1886_1949 : compute 1886 63 = (8324824095, 15958687790115, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m1886_1917]
  change addMoment _ (compute 1917 32) = _
  rw [m1917_1949]
  rfl
private theorem m1949_1980 : compute 1949 31 = (4096342015, 8045215717460, 123717914210400) := by decide +kernel
private theorem m1980_2012 : compute 1980 32 = (4228482080, 8437935990640, 127708814668800) := by decide +kernel
private theorem m1949_2012 : compute 1949 63 = (8324824095, 16483151708100, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m1949_1980]
  change addMoment _ (compute 1980 32) = _
  rw [m1980_2012]
  rfl
private theorem m1886_2012 : compute 1886 126 = (16649648190, 32441839498215, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m1886_1949]
  change addMoment _ (compute 1949 63) = _
  rw [m1949_2012]
  rfl
private theorem m1760_2012 : compute 1760 252 = (33299296380, 62785823324490, 1005706915516800) := by
  rw [show 252 = 126+126 by decide, compute_add, m1760_1886]
  change addMoment _ (compute 1886 126) = _
  rw [m1886_2012]
  rfl
private theorem m1509_2012 : compute 1509 503 = (66448221555, 116952827938493, 2006703120904488) := by
  rw [show 503 = 251+252 by decide, compute_add, m1509_1760]
  change addMoment _ (compute 1760 252) = _
  rw [m1760_2012]
  rfl
private theorem m1006_2012 : compute 1006 1006 = (128608065429, 195596809086737, 3854532662721432) := by
  rw [show 1006 = 503+503 by decide, compute_add, m1006_1509]
  change addMoment _ (compute 1509 503) = _
  rw [m1509_2012]
  rfl
private theorem m0_2012 : compute 0 2012 = (164134598025, 223345218339860, 4750947196672680) := by
  rw [show 2012 = 1006+1006 by decide, compute_add, m0_1006]
  change addMoment _ (compute 1006 1006) = _
  rw [m1006_2012]
  rfl
private theorem m2012_2043 : compute 2012 31 = (4096342015, 8303285264405, 123717914210400) := by decide +kernel
private theorem m2043_2074 : compute 2043 31 = (4096342015, 8430271866870, 123717914210400) := by decide +kernel
private theorem m2012_2074 : compute 2012 62 = (8192684030, 16733557131275, 247435828420800) := by
  rw [show 62 = 31+31 by decide, compute_add, m2012_2043]
  change addMoment _ (compute 2043 31) = _
  rw [m2043_2074]
  rfl
private theorem m2074_2105 : compute 2074 31 = (4096342015, 8557258469335, 123717914210400) := by decide +kernel
private theorem m2105_2137 : compute 2105 32 = (4228482080, 8966496250640, 127708814668800) := by decide +kernel
private theorem m2074_2137 : compute 2074 63 = (8324824095, 17523754719975, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2074_2105]
  change addMoment _ (compute 2105 32) = _
  rw [m2105_2137]
  rfl
private theorem m2012_2137 : compute 2012 125 = (16517508125, 34257311851250, 498862557300000) := by
  rw [show 125 = 62+63 by decide, compute_add, m2012_2074]
  change addMoment _ (compute 2074 63) = _
  rw [m2074_2137]
  rfl
private theorem m2137_2168 : compute 2137 31 = (4096342015, 8815328016280, 123717914210400) := by decide +kernel
private theorem m2168_2200 : compute 2168 32 = (4228482080, 9232890621680, 127708814668800) := by decide +kernel
private theorem m2137_2200 : compute 2137 63 = (8324824095, 18048218637960, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2137_2168]
  change addMoment _ (compute 2168 32) = _
  rw [m2168_2200]
  rfl
private theorem m2200_2231 : compute 2200 31 = (4096342015, 9073397563225, 123717914210400) := by decide +kernel
private theorem m2231_2263 : compute 2231 32 = (4228482080, 9499284992720, 127708814668800) := by decide +kernel
private theorem m2200_2263 : compute 2200 63 = (8324824095, 18572682555945, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2200_2231]
  change addMoment _ (compute 2231 32) = _
  rw [m2231_2263]
  rfl
private theorem m2137_2263 : compute 2137 126 = (16649648190, 36620901193905, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m2137_2200]
  change addMoment _ (compute 2200 63) = _
  rw [m2200_2263]
  rfl
private theorem m2012_2263 : compute 2012 251 = (33167156315, 70878213045155, 1001716015058400) := by
  rw [show 251 = 125+126 by decide, compute_add, m2012_2137]
  change addMoment _ (compute 2137 126) = _
  rw [m2137_2263]
  rfl
private theorem m2263_2294 : compute 2263 31 = (4096342015, 9331467110170, 123717914210400) := by decide +kernel
private theorem m2294_2326 : compute 2294 32 = (4228482080, 9765679363760, 127708814668800) := by decide +kernel
private theorem m2263_2326 : compute 2263 63 = (8324824095, 19097146473930, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2263_2294]
  change addMoment _ (compute 2294 32) = _
  rw [m2294_2326]
  rfl
private theorem m2326_2357 : compute 2326 31 = (4096342015, 9589536657115, 123717914210400) := by decide +kernel
private theorem m2357_2389 : compute 2357 32 = (4228482080, 10032073734800, 127708814668800) := by decide +kernel
private theorem m2326_2389 : compute 2326 63 = (8324824095, 19621610391915, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2326_2357]
  change addMoment _ (compute 2357 32) = _
  rw [m2357_2389]
  rfl
private theorem m2263_2389 : compute 2263 126 = (16649648190, 38718756865845, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m2263_2326]
  change addMoment _ (compute 2326 63) = _
  rw [m2326_2389]
  rfl
private theorem m2389_2420 : compute 2389 31 = (4096342015, 9847606204060, 123717914210400) := by decide +kernel
private theorem m2420_2452 : compute 2420 32 = (4228482080, 10298468105840, 127708814668800) := by decide +kernel
private theorem m2389_2452 : compute 2389 63 = (8324824095, 20146074309900, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2389_2420]
  change addMoment _ (compute 2420 32) = _
  rw [m2420_2452]
  rfl
private theorem m2452_2483 : compute 2452 31 = (4096342015, 10105675751005, 123717914210400) := by decide +kernel
private theorem m2483_2515 : compute 2483 32 = (4228482080, 10564862476880, 127708814668800) := by decide +kernel
private theorem m2452_2515 : compute 2452 63 = (8324824095, 20670538227885, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2452_2483]
  change addMoment _ (compute 2483 32) = _
  rw [m2483_2515]
  rfl
private theorem m2389_2515 : compute 2389 126 = (16649648190, 40816612537785, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m2389_2452]
  change addMoment _ (compute 2452 63) = _
  rw [m2452_2515]
  rfl
private theorem m2263_2515 : compute 2263 252 = (33299296380, 79535369403630, 1005706915516800) := by
  rw [show 252 = 126+126 by decide, compute_add, m2263_2389]
  change addMoment _ (compute 2389 126) = _
  rw [m2389_2515]
  rfl
private theorem m2012_2515 : compute 2012 503 = (66466452695, 150413582448785, 2007422930575200) := by
  rw [show 503 = 251+252 by decide, compute_add, m2012_2263]
  change addMoment _ (compute 2263 252) = _
  rw [m2263_2515]
  rfl
private theorem m2515_2546 : compute 2515 31 = (4096342015, 10363745297950, 123717914210400) := by decide +kernel
private theorem m2546_2577 : compute 2546 31 = (4096342015, 10490731900415, 123717914210400) := by decide +kernel
private theorem m2515_2577 : compute 2515 62 = (8192684030, 20854477198365, 247435828420800) := by
  rw [show 62 = 31+31 by decide, compute_add, m2515_2546]
  change addMoment _ (compute 2546 31) = _
  rw [m2546_2577]
  rfl
private theorem m2577_2608 : compute 2577 31 = (4096342015, 10617718502880, 123717914210400) := by decide +kernel
private theorem m2608_2640 : compute 2608 32 = (4228482080, 11093422736880, 127708814668800) := by decide +kernel
private theorem m2577_2640 : compute 2577 63 = (8324824095, 21711141239760, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2577_2608]
  change addMoment _ (compute 2608 32) = _
  rw [m2608_2640]
  rfl
private theorem m2515_2640 : compute 2515 125 = (16517508125, 42565618438125, 498862557300000) := by
  rw [show 125 = 62+63 by decide, compute_add, m2515_2577]
  change addMoment _ (compute 2577 63) = _
  rw [m2577_2640]
  rfl
private theorem m2640_2671 : compute 2640 31 = (4096342015, 10875788049825, 123717914210400) := by decide +kernel
private theorem m2671_2703 : compute 2671 32 = (4228482080, 11359817107920, 127708814668800) := by decide +kernel
private theorem m2640_2703 : compute 2640 63 = (8324824095, 22235605157745, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2640_2671]
  change addMoment _ (compute 2671 32) = _
  rw [m2671_2703]
  rfl
private theorem m2703_2734 : compute 2703 31 = (4096342015, 11133857596770, 123717914210400) := by decide +kernel
private theorem m2734_2766 : compute 2734 32 = (4228482080, 11626211478960, 127708814668800) := by decide +kernel
private theorem m2703_2766 : compute 2703 63 = (8324824095, 22760069075730, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2703_2734]
  change addMoment _ (compute 2734 32) = _
  rw [m2734_2766]
  rfl
private theorem m2640_2766 : compute 2640 126 = (16649648190, 44995674233475, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m2640_2703]
  change addMoment _ (compute 2703 63) = _
  rw [m2703_2766]
  rfl
private theorem m2515_2766 : compute 2515 251 = (33167156315, 87561292671600, 1001716015058400) := by
  rw [show 251 = 125+126 by decide, compute_add, m2515_2640]
  change addMoment _ (compute 2640 126) = _
  rw [m2640_2766]
  rfl
private theorem m2766_2797 : compute 2766 31 = (4096342015, 11391927143715, 123717914210400) := by decide +kernel
private theorem m2797_2829 : compute 2797 32 = (4228482080, 11892605850000, 127708814668800) := by decide +kernel
private theorem m2766_2829 : compute 2766 63 = (8324824095, 23284532993715, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2766_2797]
  change addMoment _ (compute 2797 32) = _
  rw [m2797_2829]
  rfl
private theorem m2829_2860 : compute 2829 31 = (4096342015, 11649996690660, 123717914210400) := by decide +kernel
private theorem m2860_2892 : compute 2860 32 = (4228482080, 12159000221040, 127708814668800) := by decide +kernel
private theorem m2829_2892 : compute 2829 63 = (8324824095, 23808996911700, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2829_2860]
  change addMoment _ (compute 2860 32) = _
  rw [m2860_2892]
  rfl
private theorem m2766_2892 : compute 2766 126 = (16649648190, 47093529905415, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m2766_2829]
  change addMoment _ (compute 2829 63) = _
  rw [m2829_2892]
  rfl
private theorem m2892_2923 : compute 2892 31 = (4096342015, 11908066237605, 123717914210400) := by decide +kernel
private theorem m2923_2955 : compute 2923 32 = (4228482080, 12425394592080, 127708814668800) := by decide +kernel
private theorem m2892_2955 : compute 2892 63 = (8324824095, 24333460829685, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2892_2923]
  change addMoment _ (compute 2923 32) = _
  rw [m2923_2955]
  rfl
private theorem m2955_2986 : compute 2955 31 = (4096342015, 12166135784550, 123717914210400) := by decide +kernel
private theorem m2986_3018 : compute 2986 32 = (4228482080, 12691788963120, 127708814668800) := by decide +kernel
private theorem m2955_3018 : compute 2955 63 = (8324824095, 24857924747670, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m2955_2986]
  change addMoment _ (compute 2986 32) = _
  rw [m2986_3018]
  rfl
private theorem m2892_3018 : compute 2892 126 = (16649648190, 49191385577355, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m2892_2955]
  change addMoment _ (compute 2955 63) = _
  rw [m2955_3018]
  rfl
private theorem m2766_3018 : compute 2766 252 = (33299296380, 96284915482770, 1005706915516800) := by
  rw [show 252 = 126+126 by decide, compute_add, m2766_2892]
  change addMoment _ (compute 2892 126) = _
  rw [m2892_3018]
  rfl
private theorem m2515_3018 : compute 2515 503 = (66466452695, 183846208154370, 2007422930575200) := by
  rw [show 503 = 251+252 by decide, compute_add, m2515_2766]
  change addMoment _ (compute 2766 252) = _
  rw [m2766_3018]
  rfl
private theorem m2012_3018 : compute 2012 1006 = (132932905390, 334259790603155, 4014845861150400) := by
  rw [show 1006 = 503+503 by decide, compute_add, m2012_2515]
  change addMoment _ (compute 2515 503) = _
  rw [m2515_3018]
  rfl
private theorem m3018_3049 : compute 3018 31 = (4096342015, 12424205331495, 123717914210400) := by decide +kernel
private theorem m3049_3080 : compute 3049 31 = (4096342015, 12551191933960, 123717914210400) := by decide +kernel
private theorem m3018_3080 : compute 3018 62 = (8192684030, 24975397265455, 247435828420800) := by
  rw [show 62 = 31+31 by decide, compute_add, m3018_3049]
  change addMoment _ (compute 3049 31) = _
  rw [m3049_3080]
  rfl
private theorem m3080_3111 : compute 3080 31 = (4096342015, 12678178536425, 123717914210400) := by decide +kernel
private theorem m3111_3143 : compute 3111 32 = (4228482080, 13220349223120, 127708814668800) := by decide +kernel
private theorem m3080_3143 : compute 3080 63 = (8324824095, 25898527759545, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m3080_3111]
  change addMoment _ (compute 3111 32) = _
  rw [m3111_3143]
  rfl
private theorem m3018_3143 : compute 3018 125 = (16517508125, 50873925025000, 498862557300000) := by
  rw [show 125 = 62+63 by decide, compute_add, m3018_3080]
  change addMoment _ (compute 3080 63) = _
  rw [m3080_3143]
  rfl
private theorem m3143_3174 : compute 3143 31 = (4096342015, 12936248083370, 123717914210400) := by decide +kernel
private theorem m3174_3206 : compute 3174 32 = (4228482080, 13486743594160, 127708814668800) := by decide +kernel
private theorem m3143_3206 : compute 3143 63 = (8324824095, 26422991677530, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m3143_3174]
  change addMoment _ (compute 3174 32) = _
  rw [m3174_3206]
  rfl
private theorem m3206_3237 : compute 3206 31 = (4096342015, 13194317630315, 123717914210400) := by decide +kernel
private theorem m3237_3269 : compute 3237 32 = (4228482080, 13753137965200, 127708814668800) := by decide +kernel
private theorem m3206_3269 : compute 3206 63 = (8324824095, 26947455595515, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m3206_3237]
  change addMoment _ (compute 3237 32) = _
  rw [m3237_3269]
  rfl
private theorem m3143_3269 : compute 3143 126 = (16649648190, 53370447273045, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m3143_3206]
  change addMoment _ (compute 3206 63) = _
  rw [m3206_3269]
  rfl
private theorem m3018_3269 : compute 3018 251 = (33167156315, 104244372298045, 1001716015058400) := by
  rw [show 251 = 125+126 by decide, compute_add, m3018_3143]
  change addMoment _ (compute 3143 126) = _
  rw [m3143_3269]
  rfl
private theorem m3269_3300 : compute 3269 31 = (4096342015, 13452387177260, 123717914210400) := by decide +kernel
private theorem m3300_3332 : compute 3300 32 = (4228482080, 14019532336240, 127708814668800) := by decide +kernel
private theorem m3269_3332 : compute 3269 63 = (8324824095, 27471919513500, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m3269_3300]
  change addMoment _ (compute 3300 32) = _
  rw [m3300_3332]
  rfl
private theorem m3332_3363 : compute 3332 31 = (4096342015, 13710456724205, 123717914210400) := by decide +kernel
private theorem m3363_3395 : compute 3363 32 = (4228482080, 14285926707280, 127708814668800) := by decide +kernel
private theorem m3332_3395 : compute 3332 63 = (8324824095, 27996383431485, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m3332_3363]
  change addMoment _ (compute 3363 32) = _
  rw [m3363_3395]
  rfl
private theorem m3269_3395 : compute 3269 126 = (16649648190, 55468302944985, 502853457758400) := by
  rw [show 126 = 63+63 by decide, compute_add, m3269_3332]
  change addMoment _ (compute 3332 63) = _
  rw [m3332_3395]
  rfl
private theorem m3395_3426 : compute 3395 31 = (4096342015, 13968526271150, 123717914210400) := by decide +kernel
private theorem m3426_3458 : compute 3426 32 = (4228482080, 14552321078320, 127708814668800) := by decide +kernel
private theorem m3395_3458 : compute 3395 63 = (8324824095, 28520847349470, 251426728879200) := by
  rw [show 63 = 31+32 by decide, compute_add, m3395_3426]
  change addMoment _ (compute 3426 32) = _
  rw [m3426_3458]
  rfl
private theorem m3458_3489 : compute 3458 31 = (4096342015, 14226595818095, 123717914210400) := by decide +kernel
private theorem m3489_3521 : compute 3489 32 = (4228104021, 14817385763469, 127693772373960) := by decide +kernel
private theorem m3458_3521 : compute 3458 63 = (8324446036, 29043981581564, 251411686584360) := by
  rw [show 63 = 31+32 by decide, compute_add, m3458_3489]
  change addMoment _ (compute 3489 32) = _
  rw [m3489_3521]
  rfl
private theorem m3395_3521 : compute 3395 126 = (16649270131, 57564828931034, 502838415463560) := by
  rw [show 126 = 63+63 by decide, compute_add, m3395_3458]
  change addMoment _ (compute 3458 63) = _
  rw [m3458_3521]
  rfl
private theorem m3269_3521 : compute 3269 252 = (33298918321, 113033131876019, 1005691873221960) := by
  rw [show 252 = 126+126 by decide, compute_add, m3269_3395]
  change addMoment _ (compute 3395 126) = _
  rw [m3395_3521]
  rfl
private theorem m3018_3521 : compute 3018 503 = (66466074636, 217277504174064, 2007407888280360) := by
  rw [show 503 = 251+252 by decide, compute_add, m3018_3269]
  change addMoment _ (compute 3269 252) = _
  rw [m3269_3521]
  rfl
private theorem m3521_3552 : compute 3521 31 = (4093197684, 14473539676990, 123593217432192) := by decide +kernel
private theorem m3552_3584 : compute 3552 32 = (4221271362, 15059371906250, 127424249201160) := by decide +kernel
private theorem m3521_3584 : compute 3521 63 = (8314469046, 29532911583240, 251017466633352) := by
  rw [show 63 = 31+32 by decide, compute_add, m3521_3552]
  change addMoment _ (compute 3552 32) = _
  rw [m3552_3584]
  rfl
private theorem m3584_3615 : compute 3584 31 = (4083213024, 14695464821707, 123202332138816) := by decide +kernel
private theorem m3615_3647 : compute 3615 32 = (4205599810, 15268400479788, 126814706991672) := by decide +kernel
private theorem m3584_3647 : compute 3584 63 = (8288812834, 29963865301495, 250017039130488) := by
  rw [show 63 = 31+32 by decide, compute_add, m3584_3615]
  change addMoment _ (compute 3615 32) = _
  rw [m3615_3647]
  rfl
private theorem m3521_3647 : compute 3521 126 = (16603281880, 59496776884735, 501034505763840) := by
  rw [show 126 = 63+63 by decide, compute_add, m3521_3584]
  change addMoment _ (compute 3584 63) = _
  rw [m3584_3647]
  rfl
private theorem m3647_3678 : compute 3647 31 = (4061799018, 14874271460968, 122374901276256) := by decide +kernel
private theorem m3678_3710 : compute 3678 32 = (4175978275, 15423924179310, 125677770166272) := by decide +kernel
private theorem m3647_3710 : compute 3647 63 = (8237777293, 30298195640278, 248052671442528) := by
  rw [show 63 = 31+32 by decide, compute_add, m3647_3678]
  change addMoment _ (compute 3678 32) = _
  rw [m3678_3710]
  rfl
private theorem m3710_3741 : compute 3710 31 = (4024634352, 14991704271889, 120958034572800) := by decide +kernel
private theorem m3741_3773 : compute 3741 32 = (4127700665, 15505627659963, 123849774964992) := by decide +kernel
private theorem m3710_3773 : compute 3710 63 = (8152335017, 30497331931852, 244807809537792) := by
  rw [show 63 = 31+32 by decide, compute_add, m3710_3741]
  change addMoment _ (compute 3741 32) = _
  rw [m3741_3773]
  rfl
private theorem m3647_3773 : compute 3647 126 = (16390112310, 60795527572130, 492860480980320) := by
  rw [show 126 = 63+63 by decide, compute_add, m3647_3710]
  change addMoment _ (compute 3710 63) = _
  rw [m3710_3773]
  rfl
private theorem m3521_3773 : compute 3521 252 = (32993394190, 120292304456865, 993894986744160) := by
  rw [show 252 = 126+126 by decide, compute_add, m3521_3647]
  change addMoment _ (compute 3647 126) = _
  rw [m3647_3773]
  rfl
private theorem m3773_3804 : compute 3773 31 = (3967332715, 15028168265724, 118803225074592) := by decide +kernel
private theorem m3804_3836 : compute 3804 32 = (4056601086, 15494074243334, 121194597034560) := by decide +kernel
private theorem m3773_3836 : compute 3773 63 = (8023933801, 30522242509058, 239997822109152) := by
  rw [show 63 = 31+32 by decide, compute_add, m3773_3804]
  change addMoment _ (compute 3804 32) = _
  rw [m3804_3836]
  rfl
private theorem m3836_3867 : compute 3836 31 = (3885513089, 14962990390324, 115769015602176) := by decide +kernel
private theorem m3867_3899 : compute 3867 32 = (3957688189, 15365569662550, 117552318881496) := by decide +kernel
private theorem m3836_3899 : compute 3836 63 = (7843201278, 30328560052874, 233321334483672) := by
  rw [show 63 = 31+32 by decide, compute_add, m3836_3867]
  change addMoment _ (compute 3867 32) = _
  rw [m3867_3899]
  rfl
private theorem m3773_3899 : compute 3773 126 = (15867135079, 60850802561932, 473319156592824) := by
  rw [show 126 = 63+63 by decide, compute_add, m3773_3836]
  change addMoment _ (compute 3836 63) = _
  rw [m3836_3899]
  rfl
private theorem m3899_3930 : compute 3899 31 = (3774927819, 14774905661819, 111725773473312) := by decide +kernel
private theorem m3930_3962 : compute 3930 32 = (3827144794, 15099800261588, 112813414483776) := by decide +kernel
private theorem m3899_3962 : compute 3899 63 = (7602072613, 29874705923407, 224539187957088) := by
  rw [show 63 = 31+32 by decide, compute_add, m3899_3930]
  change addMoment _ (compute 3930 32) = _
  rw [m3930_3962]
  rfl
private theorem m3962_3993 : compute 3962 31 = (3630952733, 14440094858398, 106536899289576) := by decide +kernel
private theorem m3993_4025 : compute 3993 32 = (3659567381, 14669121625893, 106817723133312) := by decide +kernel
private theorem m3962_4025 : compute 3962 63 = (7290520114, 29109216484291, 213354622422888) := by
  rw [show 63 = 31+32 by decide, compute_add, m3962_3993]
  change addMoment _ (compute 3993 32) = _
  rw [m3993_4025]
  rfl
private theorem m3899_4025 : compute 3899 126 = (14892592727, 58983922407698, 437893810379976) := by
  rw [show 126 = 63+63 by decide, compute_add, m3899_3962]
  change addMoment _ (compute 3962 63) = _
  rw [m3962_4025]
  rfl
private theorem m3773_4025 : compute 3773 252 = (30759727806, 119834724969630, 911212966972800) := by
  rw [show 252 = 126+126 by decide, compute_add, m3773_3899]
  change addMoment _ (compute 3899 126) = _
  rw [m3899_4025]
  rfl
private theorem m3521_4025 : compute 3521 504 = (63753121996, 240127029426495, 1905107953716960) := by
  rw [show 504 = 252+252 by decide, compute_add, m3521_3773]
  change addMoment _ (compute 3773 252) = _
  rw [m3773_4025]
  rfl
private theorem m3018_4025 : compute 3018 1007 = (130219196632, 457404533600559, 3912515841997320) := by
  rw [show 1007 = 503+504 by decide, compute_add, m3018_3521]
  change addMoment _ (compute 3521 504) = _
  rw [m3521_4025]
  rfl
private theorem m2012_4025 : compute 2012 2013 = (263152102022, 791664324203714, 7927361703147720) := by
  rw [show 2013 = 1006+1007 by decide, compute_add, m2012_3018]
  change addMoment _ (compute 3018 1007) = _
  rw [m3018_4025]
  rfl
private theorem m0_4025 : compute 0 4025 = (427286700047, 1015009542543574, 12678308899820400) := by
  rw [show 4025 = 2012+2013 by decide, compute_add, m0_2012]
  change addMoment _ (compute 2012 2013) = _
  rw [m2012_4025]
  rfl

theorem exact_moments :
    (sourceCount,sourceDegree,sourceIndex24) = (427286700047,1015009542543574,12678308899820400) := by
  have h := (compute_eq 0 4025).symm.trans m0_4025
  simpa [sourceCount,sourceDegree,sourceIndex24] using h

end ExpandedColumns6970

end ZMerged_Z6970ExpandedMomentData

section ZMerged_Z6970ExpandedColumnsExact
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace ExpandedColumns6970
open K1_13 (Geom)

private theorem evaluateExact (A D C : ℕ) (x y z : ℤ)
    (hm : (x,y,z) = (427286700047,1015009542543574,12678308899820400))
    (h : 24*(C : ℤ) = 24*(3000*(A : ℤ))*x - (24*(D : ℤ))*y + z) :
    C = 3000*A*427286700047 + 528262870825850 - D*1015009542543574 := by
  obtain ⟨hx,hyz⟩ := Prod.mk.inj hm
  obtain ⟨hy,hz⟩ := Prod.mk.inj hyz
  rw [hx,hy,hz] at h
  omega

theorem exact_finrank (A D : ℕ) (hA : 0<A) (hD : 3<D) (hBudget : D*4024 ≤ 3000*A) :
    Module.finrank Geom (Source A D) =
      3000*A*427286700047 + 528262870825850 - D*1015009542543574 := by
  rw [finrank_source A D hD]
  exact evaluateExact A D (columns A D hD).card sourceCount sourceDegree sourceIndex24
    exact_moments (scaled_columns A D hA hD hBudget)

end ExpandedColumns6970

end ZMerged_Z6970ExpandedColumnsExact

section ZMerged_Z6970ExpandedFamily
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

namespace ExpandedWidePrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (Local toRow)
open P3 (I K node)
open ExpandedPrimary6970 (nodeMap wordMap row_bounds primaryBox TrueWeightLE JetsBounded contact_of_word_kernel)
open ExpandedColumns6970
open ExpandedTaper6970 (BlockIndex debit)
open scoped BigOperators
open ExpandedPrimary6970 (local_range_finite)
open P0_9_2 (map_independent_family)

open PolynomialDifferential ReedSolomon.HiddenDerivative

noncomputable def sourceRank (A D : ℕ) : ℕ := (3000*A*427286700047 + 528262870825850 - D*1015009542543574) - 262144 * rankCharge

noncomputable def layerNeed (A D : ℕ) : ℕ := sourceRank A D / (A-D+3) + 1

private theorem primary_kernel_from_rank (n base cut ker upper : ℕ)
    (hs : cut+ker=base) (hc : cut ≤ upper) (hn : n ≤ base-upper) : n ≤ ker := by omega

theorem primary_family (A D : ℕ) (hA : 0<A) (hD : 3<D) (hBudget : D*4024 ≤ 3000*A)
    (w : I → K) {n : ℕ} (hn : n ≤ sourceRank A D) :
    ∃ e : Fin n → Row 4, LinearIndependent Geom e ∧
      ∀ i, InBox (shape (e i)) primaryBox ∧ TrueWeightLE D (e i) (3000*A-1) ∧
        JetsBounded (e i) ∧ Contact w (e i) := by
  letI : Fact (3<D) := ⟨hD⟩
  let lift : LinearMap.ker (wordMap A D w) →ₗ[Geom] Row 4 :=
    toRow.toLinearMap.comp ((Source A D).subtype.comp (LinearMap.ker (wordMap A D w)).subtype)
  have hinj : Function.Injective lift := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact toRow.injective hab
  have hdim := (wordMap A D w).finrank_range_add_finrank_ker
  have hcols := ExpandedColumns6970.exact_finrank A D hA hD hBudget
  have hr := word_rank A D hD w
  have hker : n ≤ Module.finrank Geom (LinearMap.ker (wordMap A D w)) := by
    apply primary_kernel_from_rank n (Module.finrank Geom (Source A D))
      (Module.finrank Geom (LinearMap.range (wordMap A D w))) _ (262144 * rankCharge) hdim hr
    rw [hcols]
    exact hn
  let admissible (P : Row 4) :=
    InBox (shape P) primaryBox ∧ TrueWeightLE D P (3000*A-1) ∧ JetsBounded P ∧ Contact w P
  refine map_independent_family (V := LinearMap.ker (wordMap A D w)) (W := Row 4)
    (n := n) lift hinj admissible ?_ hker
  intro Q
  obtain ⟨hbox,hweight,hJets⟩ := row_bounds Q.1
  exact ⟨hbox,hweight,hJets,contact_of_word_kernel w Q.1 (LinearMap.mem_ker.mp Q.2)⟩




end
end ExpandedWidePrimary6970

end ZMerged_Z6970ExpandedFamily

section ZMerged_Z6970H2307SlopeShape
set_option Elab.async false

-- merged module Z6970ExpandedOrderH2307
section Merged_Z6970ExpandedOrderH2307

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

namespace ExpandedOrderH2307
noncomputable section
open K1_13 (Geom Row shape InBox Contact)
open P3 (I K)
abbrev physicalDegree : ℕ := 133378
abbrev agreement : ℕ := 179730
abbrev TrueWeightLE {n : ℕ} (P : Row n) (T : ℕ) :=
  ExpandedPrimary6970.TrueWeightLE physicalDegree P T
abbrev primaryBox := ExpandedPrimary6970.primaryBox
abbrev primaryCutoff : ℕ := 3000 * agreement - 1
abbrev sourceRank : ℕ := ExpandedWidePrimary6970.sourceRank agreement physicalDegree
abbrev layerWidth : ℕ := agreement - physicalDegree + 3
abbrev layerNeed := sourceRank / layerWidth + 1
structure Messages (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree
  hits : ∀ γ ∈ Γ, ∃ T : Finset I, agreement ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (P3.node i) = w i
def PrimaryRank (w : I → K) : Prop :=
  ∃ e : Fin sourceRank → Row 4, LinearIndependent Geom e ∧
    ∀ i, InBox (shape (e i)) primaryBox ∧ TrueWeightLE (e i) primaryCutoff ∧
      ExpandedPrimary6970.JetsBounded (e i) ∧ Contact w (e i)
theorem primary_rank (w : I → K) : PrimaryRank w :=
  ExpandedWidePrimary6970.primary_family agreement physicalDegree (by decide) (by decide) (by decide) w le_rfl
end
end ExpandedOrderH2307
section
namespace ExpandedOrderH2307Proof
noncomputable section
open P3 (I K)
open ExpandedOrderH2307 (TrueWeightLE primaryBox primaryCutoff layerWidth)
open K1_13 (Row InBox shape Contact)
def requiredOrder (T : ℕ) : ℕ :=
  (primaryCutoff - T) / layerWidth + 1
def BankRow (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox ∧ TrueWeightLE P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P
end
end ExpandedOrderH2307Proof
end
section
namespace ExpandedOrderH2307Proof
noncomputable section
open Polynomial
open P3 (I K node)
open ExpandedOrderH2307 (agreement)
open ExpandedOrderH2307 (Messages TrueWeightLE physicalDegree primaryBox PrimaryRank primaryCutoff layerWidth layerNeed sourceRank)

open K1_13 (Geom embed extend Row shape InBox OrderAt indexDegree)
open K1_13_3 (symbolAt symbolIndex cofactor_rank)
open scoped BigOperators
open P0_9_3 (exists_fresh specialization_bounds sum_by_layer)














def c3 : Prop :=
  ∀ (w : I → K) (x : Geom), PrimaryRank w →
    (∀ i : I, x ≠ embed (node i)) →
    ∃ r : ℕ → ℕ, sourceRank ≤ ∑ T ∈ Finset.range (primaryCutoff + 1), r T ∧
      ∀ T ≤ primaryCutoff, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow w T (e i)) ∧
        LinearIndependent Geom (fun i => symbolAt x (e i))




































































































end
end ExpandedOrderH2307Proof
end
section
set_option maxRecDepth 12000
namespace ExpandedOrderH2307Proof_1
noncomputable section
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open P3 (I K node)
open ExpandedOrderH2307 (agreement)
open ExpandedOrderH2307 (TrueWeightLE physicalDegree primaryCutoff layerWidth)
open ExpandedOrderH2307Proof (BankRow requiredOrder)
open K1_13 (Geom embed Row jet Contact)
open K1_13_3_1 (line)
open scoped BigOperators
open K1_13_3_1 (eval_line line_contacts_zero)
open K1_13_3_1 (order_of_locator_lines)
private def Bounded (Q : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (Q.coeff j).natDegree ≤ b + layerWidth * j
private theorem bounded_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded F a) (hG : Bounded G b) : Bounded (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega
private theorem bounded_C (f : (Polynomial Geom)) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]
private theorem bounded_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded (f i) (b i)) :
    Bounded (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded_C (1 : (Polynomial Geom)) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
private theorem bounded_pow {f : Polynomial (Polynomial Geom)} {b : ℕ} (hf : Bounded f b) (n : ℕ) :
    Bounded (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded_C (1 : (Polynomial Geom)) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded_mul ih hf
private theorem line_degree (P : Row 4) (S U : (Polynomial Geom)) (T : ℕ)
    (hP : TrueWeightLE P T) (hS : S.natDegree ≤ physicalDegree)
    (hU : U.natDegree ≤ agreement + 3) (j : ℕ) :
    ((line P S U).coeff j).natDegree ≤ T + layerWidth * j := by
  let b (i : Fin 4) : ℕ := physicalDegree - i.val
  let F (i : Fin 4) : Polynomial (Polynomial Geom) :=
    Polynomial.C (jet S i) + Polynomial.C (jet U i) * Polynomial.X
  have hF (i : Fin 4) : Bounded (F i) (b i) := by
    intro k
    have hs : (jet S i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
    have hu : (jet U i).natDegree ≤ b i + layerWidth := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi : i.val ≤ physicalDegree := (Nat.le_of_lt_succ i.isLt).trans (by decide)
      have hwidth : agreement + 3 = layerWidth + physicalDegree := by decide
      change agreement + 3 - i.val ≤ (physicalDegree - i.val) + layerWidth
      rw [hwidth, Nat.add_sub_assoc hi, Nat.add_comm layerWidth]
    change ((Polynomial.C (jet S i) + Polynomial.C (jet U i) *
      Polynomial.X).coeff k).natDegree ≤ b i + layerWidth * k
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using hs
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hterm := bounded_mul (bounded_C (P.coeff m) le_rfl)
    (bounded_prod m.support (fun i => F i ^ m i) (fun i => b i * m i)
      (fun i _ => bounded_pow (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)
private theorem line_coeff_zero (w : I → K) (T : ℕ) (P : Row 4) (S : (Polynomial Geom))
    (hw : TrueWeightLE P T) (hc : Contact w P) (hS : S.natDegree ≤ physicalDegree)
    (A : Finset I) (hA : A.card = agreement)
    (hhit : ∀ i ∈ A, S.eval (embed (node i)) = embed (w i))
    (V : (Polynomial Geom)) (hV : V.natDegree ≤ 3) (j : ℕ)
    (hj : T + layerWidth * j ≤ primaryCutoff) :
    (line P S (locator (fun i => embed (node i)) A * V)).coeff j = 0 := by
  classical
  let x (i : I) : Geom := embed (node i)
  let L := locator x A
  let U := L * V
  have hU : U.natDegree ≤ agreement + 3 := by
    exact natDegree_mul_le.trans (by rw [locator_natDegree, hA]; exact Nat.add_le_add_left hV _)
  let Q := line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - C (x i)) ^ 3000 ∣ Q.eval (C c) := by
    rw [show Q = line P S U from rfl, eval_line]
    apply hc
    have hL : L.eval (x i) = 0 := locator_eval_zero x A i hi
    have hU0 : U.eval (x i) = 0 := by simp [U, hL]
    simpa [x, eval_smul, hU0] using hhit i hi
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp IRSProfile.domain.injective
  have hb := (line_degree P S U T hw hS hU j).trans hj
  have hdegree : (Q.coeff j).natDegree < 3000 * A.card := by
    rw [hA]
    exact hb.trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact line_contacts_zero Q A x hx 3000 hcontact j hdegree
theorem order_of_contact (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff)
    (hw : TrueWeightLE P T) (hc : Contact w P) {S : (Polynomial Geom)} (hS : S.natDegree ≤ physicalDegree)
    {H : Finset I} (hH : agreement ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    K1_13.OrderAt P S (requiredOrder T) := by
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  apply order_of_locator_lines P S (locator x A) (locator_monic x A).ne_zero
  intro V hV j hj
  apply line_coeff_zero w T P S hw hc hS A hA (fun i hi => hits i (hAH hi)) V hV j
  have hj' : j ≤ (primaryCutoff - T) / layerWidth := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (primaryCutoff - T) layerWidth
  rw [Nat.mul_comm _ layerWidth] at hq
  calc
    T + layerWidth * j ≤ T + layerWidth * ((primaryCutoff - T) / layerWidth) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth hj') T
    _ ≤ T + (primaryCutoff - T) := Nat.add_le_add_left hq T
    _ = primaryCutoff := Nat.add_sub_of_le hT




end
end ExpandedOrderH2307Proof_1
end
section
namespace ExpandedOrderH2307Proof_2
noncomputable section
open Polynomial
open ExpandedOrderH2307 (TrueWeightLE physicalDegree primaryBox primaryCutoff)
open K1_13 (Geom embed extend Row Shape shape InBox indexDegree)
open P0_9_3_2 (translateTop topHasse topHasse_coeff source_support sum_add_top total_add_top apply_add_top erase_top_add topHasse_order topHasse_zero exact_hasse_not_dvd)























































































end
end ExpandedOrderH2307Proof_2
end
section
namespace ExpandedOrderH2307Proof_3
noncomputable section
open Polynomial
open P3 (I K node)
open ExpandedOrderH2307 (TrueWeightLE physicalDegree primaryCutoff)
open ExpandedOrderH2307Proof (BankRow)
open K1_13 (Geom embed Row InBox shape indexDegree Contact atJet)
open K1_13_3 (Symbol symbolAt)
open P0_9_3 (jetEval jetEval_apply dvd_smul_poly coefficientArray symbolLinear linearFactor linearFactor_ne linearFactor_degree divide_specialization support_linear_mul)
open scoped BigOperators
set_option maxRecDepth 1024
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
private abbrev Exponent := Fin 4 →₀ ℕ
private def jetWeight (m : Exponent) : ℕ :=
  m.sum (fun i a => (physicalDegree - i.val) * a)
private theorem bankRow_iff {w : I → K} {T : ℕ} {P : Row 4} :
    BankRow w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4024 ∧
        m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
        (P.coeff m).natDegree + jetWeight m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents) ∧ Contact w P := by
  simp only [BankRow, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, TrueWeightLE, ExpandedPrimary6970.JetsBounded]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩
private def bank (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | BankRow w T P}
  zero_mem' := by
    apply bankRow_iff.mpr
    simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow_iff.mp hQ
    apply bankRow_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4024 ∧ m.sum (fun i a => i.val * a) ≤ 1679 ∧
            m 3 ≤ 500 ∧ jetWeight m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hQ m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
      obtain ⟨hb, hj, ht, hw, hjets⟩ := bounds
      refine ⟨hb, hj, ht, ?_, hjets⟩
      have hsum : ((P + Q).coeff m).natDegree ≤
          max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _
        exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight m := by
        by_cases h : m ∈ R.support
        · have := hR h
          omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz
            exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]
          exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2.1)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2.1)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval_apply, map_add, jetEval_apply, jetEval_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow_iff.mp hP
    apply bankRow_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_, hjets⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval S (c • P) = c • jetEval S P := (jetEval S).map_smul c P
      rw [jetEval_apply, jetEval_apply] at h
      rw [h]
      exact dvd_smul_poly _ _ c (hp i S hS)
private def wideCoefficientArray (T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[(Polynomial Geom)] (Polynomial Geom)).restrictScalars Geom)
private instance finiteBank (w : I → K) (T : ℕ) : Module.Finite Geom (bank w T) := by
  classical
  let f : bank w T →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
    (wideCoefficientArray T).comp (bank w T).subtype
  have hzero (Q : bank w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change BankRow w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 4025 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz
private def bankEval (w : I → K) (x : Geom) (T : ℕ) : bank w T →ₗ[Geom] Symbol :=
  (symbolLinear x).comp (bank w T).subtype
private theorem mul_cutoff_iff (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) (P : Row 4) :
    BankRow w (T + 1) (MvPolynomial.C (linearFactor x) * P) ↔ BankRow w T P := by
  rw [bankRow_iff, bankRow_iff, support_linear_mul]
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x)
      (MvPolynomial.mem_support_iff.mp hm), linearFactor_degree]
    constructor <;> rintro ⟨hb, hj, ht, hw, hJets⟩ <;>
      exact ⟨hb, hj, ht, by omega, hJets⟩
  · simp only [Contact, atJet, map_mul, MvPolynomial.eval_C]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro S
    apply forall_congr'
    intro hS
    generalize (3000 : ℕ) = m
    have hc : IsCoprime (linearFactor (embed (node i))) (linearFactor x) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx i).symm).isUnit
    have hd : IsCoprime (linearFactor (embed (node i)) ^ m) (linearFactor x) := hc.pow_left
    exact hd.dvd_mul_left_iff
private theorem zero_cutoff_kernel (w : I → K) (x : Geom) :
    LinearMap.ker (bankEval w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization P.val x hP
  have hp : TrueWeightLE P.val 0 := P.property.2.1
  apply Subtype.ext
  change P.val = 0
  rw [← hQ]
  suffices Q = 0 by simp [this]
  apply MvPolynomial.ext
  intro m
  change _ = 0
  by_contra hnz
  have hm : m ∈ P.val.support := by
    rw [← hQ, support_linear_mul]
    exact MvPolynomial.mem_support_iff.mpr hnz
  have h := hp m hm
  rw [← hQ, MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x) hnz,
    linearFactor_degree] at h
  omega
private theorem kernel_finrank (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval w x (T + 1))) =
      Module.finrank Geom (bank w T) := by
  let L : bank w T →ₗ[Geom] (LinearMap.ker (bankEval w x (T + 1))) :=
    LinearMap.codRestrict _ (LinearMap.codRestrict (bank w (T + 1))
      ((LinearMap.mulLeft Geom (MvPolynomial.C (linearFactor x))).comp (bank w T).subtype)
      (fun P => (mul_cutoff_iff w x hx T P.val).mpr P.property)) (fun P => by
        rw [LinearMap.mem_ker]
        simp only [bankEval, LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.codRestrict_apply, LinearMap.mulLeft_apply]
        change symbolAt x (MvPolynomial.C (linearFactor x) * P.val) = 0
        have h0 : symbolAt x (MvPolynomial.C (linearFactor x)) = 0 := by
          simp only [symbolAt, linearFactor, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
        rw [RingHom.map_mul, h0, zero_mul])
  have hL : Function.Bijective L := by
    have hnz : (MvPolynomial.C (linearFactor x) : Row 4) ≠ 0 := by
      simpa only [ne_eq, MvPolynomial.C_eq_zero] using linearFactor_ne x
    constructor
    · intro P Q h
      apply Subtype.ext
      have heq := congrArg (fun V : LinearMap.ker (bankEval w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor x) * P.val = MvPolynomial.C (linearFactor x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization P.val.val x h
      have hmem : BankRow w (T + 1) (MvPolynomial.C (linearFactor x) * Q) := by
        rw [hQ]
        exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
theorem proof : ExpandedOrderH2307Proof.c3 := by
  classical
  intro w x hr hx
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bank w T) =
        ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank w 0) (V₂ := Symbol) (bankEval w x 0)
        rw [zero_cutoff_kernel, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank w (T + 1)) (V₂ := Symbol) (bankEval w x (T + 1))
        rw [kernel_finrank w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]
        exact h.symm
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bank w primaryCutoff)) :=
      LinearIndependent.of_comp (bank w primaryCutoff).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]
end
end ExpandedOrderH2307Proof_3
end

namespace ExpandedOrderH2307
export ExpandedOrderH2307Proof (BankRow requiredOrder)
export ExpandedOrderH2307Proof_1 (order_of_contact)
theorem symbol_families : ExpandedOrderH2307Proof.c3 := ExpandedOrderH2307Proof_3.proof
theorem certified_hceil
    (hr : (∑ i : ExpandedTaper6970.BlockIndex, ExpandedTaper6970.debit i) ≤ 358677469259814) :
    layerWidth * (21230822871131 - 1) < sourceRank := by
  let R := ExpandedWidePrimary6970.rankCharge
  have hR : R ≤ 358677469259814 := by simpa only [R,ExpandedWidePrimary6970.rankCharge_eq] using hr
  change 46355 * (21230822871131-1) < 95009301295835942878 - 262144*R
  omega

end ExpandedOrderH2307

end Merged_Z6970ExpandedOrderH2307

-- merged module Z6970H2307SlopeShape
section Merged_Z6970H2307SlopeShape

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 0

namespace ExpandedShape6970

theorem cap_antitone {a b : ℕ} (h : a ≤ b) :
    ExpandedTaper6970.cap b ≤ ExpandedTaper6970.cap a := by
  unfold ExpandedTaper6970.cap
  split <;> split <;> omega

theorem jet_count : ExpandedColumns6970.jetColumns.card = 427286700047 := by
  have h := congrArg (fun z : ℤ × ℤ × ℤ => z.1) ExpandedColumns6970.exact_moments
  change ExpandedColumns6970.sourceCount = 427286700047 at h
  have hc := ExpandedColumns6970.jet_card_eq
  change (ExpandedColumns6970.jetColumns.card : ℤ) = ExpandedColumns6970.sourceCount at hc
  exact Int.ofNat.inj (hc.trans h)

end ExpandedShape6970

end Merged_Z6970H2307SlopeShape

end ZMerged_Z6970H2307SlopeShape

end Merged_Z6970H2307SlopeShape
