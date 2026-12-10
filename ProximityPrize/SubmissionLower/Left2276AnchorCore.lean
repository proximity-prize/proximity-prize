import ProximityPrize.SubmissionLower.E6970ReceiptBase

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
# LeftBank 2256-2276 Euler Anchor Core (`m = 109, B = 146, J = 61, T = 16, act = 183`)

Adapts `E6970FinalAnchorSpace`, `E6970FinalRankCore`, `E6970FinalRankBlocks`, and
`E6970FinalRankReceipt.Fast` to `(109, 146, 61, 16, 183)` at `A = 179,691`, `D = 133,347`.
-/

namespace Koala6974.Left2276AnchorSpace
open K1_13 (Geom)
open PolynomialDifferential ReedSolomon.HiddenDerivative

def gradeLimit (t : ℕ) : ℕ :=
  min 146 (183 - min 61 t)

def cap (s : ℕ) : ℕ :=
  min s (min 61 (183 - s))

theorem cap_le_grade (s : ℕ) : cap s ≤ s := min_le_left _ _

theorem cap_le_index (s : ℕ) : cap s ≤ 61 := (min_le_right _ _).trans (min_le_left _ _)

theorem gradeLimit_antitone : Antitone gradeLimit := by
  intro a b h
  unfold gradeLimit
  exact min_le_min_left _ (Nat.sub_le_sub_left (min_le_min_left _ h) _)

theorem cap_of_grade {s t : ℕ} (ht : t ≤ 61) (hts : t ≤ s) (h : s ≤ gradeLimit t) : t ≤ cap s := by
  have hb : (List.range 62).all (fun i => decide (gradeLimit i ≤ 146)) = true := by decide +kernel
  have hh := of_decide_eq_true (List.all_eq_true.mp hb t (List.mem_range.mpr (by omega)))
  have checks : (List.range 147).all (fun s => (List.range 62).all
      (fun t => decide (t ≤ s → s ≤ gradeLimit t → t ≤ cap s))) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checks s
    (List.mem_range.mpr (by omega))) t (List.mem_range.mpr (by omega)))) hts h

theorem cap_active (s : ℕ) (hs : s ≤ 146) : s + cap s ≤ 183 := by
  have checks : (List.range 147).all (fun g => decide (g + cap g ≤ 183)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks s (List.mem_range.mpr (by omega)))

def AnchorEligible (u : JetVariable 3 →₀ ℕ) : Prop :=
  u.some.degree ≤ 146 ∧ u.some.weight (fun i => i.val) ≤ 61 ∧ u (some 3) ≤ 16 ∧
    u.some.degree ≤ gradeLimit (u (some 1) + u (some 2) + u (some 3)) ∧
    u.weight (differentialWeight 133347) ≤ 109 * 179691 - 1 + 61

noncomputable def anchorSpace : Submodule Geom (DifferentialPolynomial Geom 3) :=
  MvPolynomial.restrictSupport Geom {u | AnchorEligible u}

noncomputable def anchorLocal (x y : Geom) : anchorSpace →ₗ[Geom] LocalPolynomial Geom 3 :=
  (localConstraintAt 109 x y).domRestrict _

end Koala6974.Left2276AnchorSpace

namespace Koala6974.Left2276RankCore
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace bandCount backShift targetOrder bandSpace_finite finrank_bandSpace)
open AnchorPivot82180 (encode)
open MvPolynomial
open scoped BigOperators
open A6966Rows (band_mono)
open AnchorPivot82180 (independent)

abbrev Row := A6966Rows.Row

def orderCutoff (s : ℕ) (g : ℤ) : ℤ := 109 - (s : ℤ) - g

private def accept (s : ℕ) (g : ℤ) (r : Row) : Bool :=
  decide (-g ≤ (r.index : ℤ) ∧ (orderCutoff s g).toNat ≤ r.ord)

noncomputable def blockAt (d s : ℕ) (g : ℤ) : bandSpace d (-g) 61 16 →ₗ[Geom] Form :=
  ((weightedTruncation targetOrder (orderCutoff s g).toNat).comp
    backShift.toLinearMap).domRestrict _

def good (d : ℕ) (r : Row) : Bool :=
  let x := r.bounds
  decide (x.deg = d ∧ r.index ≤ x.lo ∧ x.hi ≤ 61 ∧ x.top ≤ 16 ∧ r.ord ≤ x.ord ∧ x.tag = r.tag)

def gradeFee (s : ℕ) (rows : List Row) : ℕ :=
  (rows.map (fun r => 109 + r.index - (s + r.ord))).sum

def covers (d : ℕ) (rows : List Row) : Prop :=
  ∀ i : Fin 62, bandCount d (i.val : ℤ) 61 16 ≤
    (rows.filter (fun r => decide (i.val ≤ r.index))).length

private theorem row_kernel (d s : ℕ) (g : ℤ) (r : Row) (hv : good d r = true)
    (ha : accept s g r = true) :
    ∃ w : LinearMap.ker (blockAt d s g), ((w.val : Form) = r.form) ∧
      (encode (w.val : Form)).degree = (r.tag : ℕ) := by
  obtain ⟨hd,hl,hh,ht,ho,hk⟩ := of_decide_eq_true hv
  obtain ⟨hl',ho'⟩ := of_decide_eq_true ha
  have hb := r.sound.band
  rw [hd] at hb
  let w : bandSpace d (-g) 61 16 := ⟨r.form,
    band_mono (hl'.trans (Int.ofNat_le.mpr hl)) (by exact_mod_cast hh) ht hb⟩
  have hw : w ∈ LinearMap.ker (blockAt d s g) := by
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    exact restrictWeightedOrder_anti _ (ho'.trans ho) r.sound.contact
  exact ⟨⟨w,hw⟩,rfl,r.sound.degree.trans (congrArg (fun n : ℕ => (n : WithBot ℕ)) hk)⟩

theorem count_bound (rows : List Row) (d s : ℕ) (g : ℤ)
    (hgood : ∀ r ∈ rows, good d r = true)
    (sorted : rows.Pairwise fun a b => a.tag < b.tag) :
    Module.finrank Geom (LinearMap.range (blockAt d s g)) + (rows.filter (accept s g)).length ≤
      bandCount d (-g) 61 16 := by
  classical
  let use := rows.filter (accept s g)
  have memb (i : Fin use.length) : use.get i ∈ rows ∧ accept s g (use.get i) = true :=
    List.mem_filter.mp (List.get_mem use i)
  have hsort : use.Pairwise (fun a b => a.tag < b.tag) := sorted.sublist (List.filter_sublist ..)
  have hmono : StrictMono (fun i : Fin use.length => (use.get i).tag) :=
    fun _ _ h => hsort.rel_get_of_lt h
  have h (i : Fin use.length) := row_kernel d s g (use.get i) (hgood _ (memb i).1) (memb i).2
  let w (i : Fin use.length) := Classical.choose (h i)
  let embed : LinearMap.ker (blockAt d s g) →ₗ[Geom] Polynomial Geom :=
    encode.toLinearMap.comp ((bandSpace d (-g) 61 16).subtype.comp (LinearMap.ker (blockAt d s g)).subtype)
  have hw := independent embed w _ hmono.injective (fun i => (Classical.choose_spec (h i)).2)
  let _ : Module.Finite Geom (bandSpace d (-g) 61 16) := bandSpace_finite _ _ _ _
  have hc := hw.fintype_card_le_finrank
  have hd := (blockAt d s g).finrank_range_add_finrank_ker
  rw [finrank_bandSpace] at hd
  simpa only [Fintype.card_fin] using
    ((Nat.add_le_add_left hc (Module.finrank Geom (LinearMap.range (blockAt d s g)))).trans_eq hd)

private def charge (s : ℕ) (g : ℤ) (r : Row) : ℕ :=
  if -g ≤ (r.index : ℤ) ∧ r.ord < (orderCutoff s g).toNat then 1 else 0

private theorem filter_split (s : ℕ) (g : ℤ) (rows : List Row) :
    (rows.filter (fun r => decide (-g ≤ (r.index : ℤ)))).length =
      (rows.filter (accept s g)).length + (rows.map (charge s g)).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    by_cases hi : -g ≤ (r.index : ℤ) <;> by_cases ho : (orderCutoff s g).toNat ≤ r.ord <;>
      simp [hi,ho,accept,charge,lt_iff_not_ge,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem coverage_at {d : ℕ} {rows : List Row} (hc : covers d rows)
    (g : ℤ) (hg : -61 ≤ g) :
    bandCount d (-g) 61 16 ≤ (rows.filter (fun r => decide (-g ≤ (r.index : ℤ)))).length := by
  let i : Fin 62 := ⟨(-g).toNat, by omega⟩
  have hn (c f : ℕ) : max (0 : ℤ) (-g - 2*c - 3*f) =
      max 0 ((i.val : ℤ) - 2*c - 3*f) := by dsimp [i]; omega
  have hh : bandCount d (-g) 61 16 = bandCount d (i.val : ℤ) 61 16 := by
    simp only [bandCount, hn]
  have he (r : Row) : (-g ≤ (r.index : ℤ)) ↔ (i.val ≤ r.index) := by dsimp [i]; omega
  simp_rw [hh, he]
  exact hc i

private theorem charge_offsets (s : ℕ) (r : Row) :
    (∑ i : Fin 170, charge s ((i.val : ℤ) - 61) r) ≤ 109 + r.index - (s + r.ord) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => charge s ((i : ℤ) - 61) r)]
  unfold charge
  rw [Finset.sum_boole]
  have hs : (Finset.range 170).filter (fun i : ℕ => -((i : ℤ) - 61) ≤ r.index ∧
      r.ord < (orderCutoff s ((i : ℤ) - 61)).toNat) ⊆
      Finset.Ico (61 - r.index) (170 - (s + r.ord)) := by
    intro i hi
    obtain ⟨_,a,b⟩ := Finset.mem_filter.mp hi
    unfold orderCutoff at b
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have h := Finset.card_le_card hs
  rw [Nat.card_Ico] at h
  exact h.trans (by omega)

private theorem list_charge_offsets (s : ℕ) (rows : List Row) :
    (∑ i : Fin 170, (rows.map (charge s ((i.val : ℤ) - 61))).sum) ≤ gradeFee s rows := by
  induction rows with
  | nil => simp [gradeFee]
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    exact Nat.add_le_add (charge_offsets s r) ih

theorem grade_bound (s d : ℕ) (rows : List Row) (hg : ∀ r ∈ rows, good d r = true)
    (hs : rows.Pairwise fun a b => a.tag < b.tag) (hc : covers d rows) :
    (∑ i : Fin 170, Module.finrank Geom (LinearMap.range (blockAt d s ((i.val : ℤ) - 61)))) ≤
      gradeFee s rows := by
  apply le_trans (Finset.sum_le_sum (g := fun i : Fin 170 =>
    (rows.map (charge s ((i.val : ℤ) - 61))).sum) ?_) (list_charge_offsets s rows)
  intro i _
  let g := (i.val : ℤ) - 61
  have h := count_bound rows d s g hg hs
  have u := coverage_at hc g (by dsimp [g]; omega)
  rw [filter_split s g rows] at u
  change Module.finrank Geom (LinearMap.range (blockAt d s g)) ≤ (rows.map (charge s g)).sum
  omega

end Koala6974.Left2276RankCore

section Left2276BlocksSec
set_option backward.isDefEq.respectTransparency false

namespace Koala6974.Left2276RankBlocks
noncomputable section
open K1_13 K1_13_1_1 MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open Koala6974.Left2276AnchorSpace
open scoped BigOperators
open K1_13_1_1 (liftJets liftJets_X lift_value liftImage liftPower liftVar lift_order lift_value_order project_monomial jet_index_formula value_hom source_monomial_expr form_monomial_expr merge merge_single)

private abbrev Local := LocalPolynomial Geom 3
private abbrev T : Local := MvPolynomial.X (localT 3)
private def offset (i : Fin 170) : ℤ := (i : ℕ) - (61 : ℤ)

private abbrev selectedBlock (s : ℕ) (g : ℤ) :=
  Koala6974.Left2276RankCore.blockAt (cap s) s g

private def postprocess (s : ℕ) (g : ℤ) : Form →ₗ[Geom] Local :=
  (projectLowContact 170).comp
    ((LinearMap.mulLeft Geom (T ^ (g + 61).toNat *
      (liftJets valueForm) ^ (s - cap s))).comp liftJets.toLinearMap)

private theorem postprocess_truncate (s : ℕ) (g : ℤ) (hg : -61 ≤ g) {P : Form}
    (hP : P.IsWeightedHomogeneous (fun _ => (1 : ℕ)) (cap s)) :
    postprocess s g (weightedTruncation targetOrder (Koala6974.Left2276RankCore.orderCutoff s g).toNat P) =
      postprocess s g P := by
  let d := cap s
  let cutoff := (Koala6974.Left2276RankCore.orderCutoff s g).toNat
  let H := filterSupport (fun e : Fin 4 →₀ ℕ => ¬ e.weight targetOrder < cutoff) P
  have hsplit : weightedTruncation targetOrder cutoff P + H = P :=
    filterSupport_add_filterSupport_not _ _
  have hH : H ∈ restrictWeightedOrder (fun j => 1 + targetOrder j) (d + cutoff) := by
    refine mem_restrictWeightedOrder.mpr fun e he => ?_
    have hc := mem_support_iff.mp he
    change (filterSupport _ P).coeff e ≠ 0 at hc
    rw [coeff_filterSupport] at hc
    by_cases hl : e.weight targetOrder < cutoff
    · simp [hl] at hc
    · have hd := hP (d := e) (by simpa [hl] using hc)
      rw [← Finsupp.degree_eq_weight_one] at hd
      have hw : e.weight (fun j => 1 + targetOrder j) = e.degree + e.weight targetOrder := by
        rw [Finsupp.degree_eq_sum, Finsupp.weight_eq_sum, Finsupp.weight_eq_sum,
          ← Finset.sum_add_distrib]
        simp [Nat.mul_add]
      rw [hw, hd]
      exact Nat.add_le_add_left (Nat.le_of_not_lt hl) d
  have ht : (T ^ (g + 61).toNat) ∈
      restrictWeightedOrder (localContactWeight 3) ((g + 61).toNat * 1) :=
    pow_mem_restrictWeightedOrder (X_mem_restrictWeightedOrder _ _ (localContactWeight_T 3).ge) _
  have hf := pow_mem_restrictWeightedOrder lift_value_order (s - d)
  have hh := mul_mem_restrictWeightedOrder (mul_mem_restrictWeightedOrder ht hf)
    (bind₁_mem_restrictWeightedOrder lift_order hH)
  have hc : 170 ≤ ((g + 61).toNat * 1 + (s - d) * 1) + (d + cutoff) := by
    have hd : d ≤ s := cap_le_grade s
    dsimp [cutoff, Koala6974.Left2276RankCore.orderCutoff]
    omega
  have hz : postprocess s g H = 0 :=
    (weightedTruncation_eq_zero_iff _ _ _).mpr (restrictWeightedOrder_anti _ hc hh)
  calc
    postprocess s g (weightedTruncation targetOrder cutoff P) =
        postprocess s g (weightedTruncation targetOrder cutoff P + H) := by rw [map_add, hz, add_zero]
    _ = postprocess s g P := by rw [hsplit]

private def trimmed (u : JetVariable 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
  u.some - Finsupp.single 0 (u.some.degree - cap u.some.degree)

private theorem trimmed_other (u : JetVariable 3 →₀ ℕ) (j : Fin 4) (h : j ≠ 0) :
    trimmed u j = u (some j) := by
  simp [trimmed, Ne.symm h]

private theorem trimmed_id (u : JetVariable 3 →₀ ℕ) :
    (trimmed u).weight jetIndex = u.some.weight jetIndex := by
  rw [jet_index_formula, jet_index_formula]
  rw [trimmed_other u 1 (by decide), trimmed_other u 2 (by decide), trimmed_other u 3 (by decide)]
  simp

private theorem trimmed_value_and_degree (u : JetVariable 3 →₀ ℕ) (hu : AnchorEligible u) :
    trimmed u 0 + (u.some.degree - cap u.some.degree) = u (some 0) ∧
      (trimmed u).degree = cap u.some.degree := by
  have htotal : u.some.degree = u (some 0) + u (some 1) + u (some 2) + u (some 3) := by
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_four]
  have hj : u (some 1) + u (some 2) + u (some 3) ≤ 61 := by
    have hi := hu.2.1
    change u.some.weight jetIndex ≤ 61 at hi
    rw [jet_index_formula] at hi
    simp only [Finsupp.some_apply] at hi
    omega
  have hcap := cap_of_grade hj (by omega) hu.2.2.2.1
  have htrim : trimmed u 0 =
      u (some 0) - (u.some.degree - cap u.some.degree) := by
    simp [trimmed]
  have hnew : (trimmed u).degree =
      trimmed u 0 + u (some 1) + u (some 2) + u (some 3) := by
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_four, trimmed_other u 1 (by decide),
      trimmed_other u 2 (by decide), trimmed_other u 3 (by decide)]
  have hle := cap_le_grade u.some.degree
  omega

private theorem trimmed_mem_band (u : JetVariable 3 →₀ ℕ) (hu : AnchorEligible u) :
    BandExponent (cap u.some.degree) (-((u none : ℤ) - u.some.weight jetIndex))
      61 16 (trimmed u) := by
  refine ⟨(trimmed_value_and_degree u hu).2, ?_, ?_, ?_⟩
  · rw [trimmed_id]; omega
  · rw [trimmed_id]; exact_mod_cast hu.2.1
  · rw [trimmed_other u 3 (by decide)]; exact hu.2.2.1

private theorem backShift_hom (u : JetVariable 3 →₀ ℕ) (hu : AnchorEligible u) (a : Geom) :
    (backShift (monomial (trimmed u) a)).IsWeightedHomogeneous
      (fun _ => (1 : ℕ)) (cap u.some.degree) := by
  have h := isWeightedHomogeneous_monomial (fun _ : Fin 4 => (1 : ℕ)) (trimmed u) a
    (m := cap u.some.degree)
    (by rw [← Finsupp.degree_eq_weight_one, (trimmed_value_and_degree u hu).2])
  apply h.bind₁
  intro j
  split_ifs
  · exact value_hom
  · exact isWeightedHomogeneous_X _ _ _

private theorem shifted_substitution (u : JetVariable 3 →₀ ℕ) (hu : AnchorEligible u) (a : Geom) :
    T ^ 61 * unscaledLocalSubstitution 3 0 0 (monomial u a) =
      T ^ (((u none : ℤ) - u.some.weight jetIndex) + 61).toNat *
        (liftJets valueForm) ^ (u.some.degree - cap u.some.degree) *
        liftJets (backShift (monomial (trimmed u) a)) := by
  have hi := hu.2.1
  change u.some.weight jetIndex ≤ 61 at hi
  let r := (((u none : ℤ) - u.some.weight jetIndex) + 61).toNat
  have ht : r + u.some.weight jetIndex = u none + 61 := by dsimp [r]; omega
  rw [jet_index_formula] at ht
  simp only [Finsupp.some_apply] at ht
  have hv := (trimmed_value_and_degree u hu).1
  have h1 : unscaledLocalSubstitution (R := Geom) 3 0 0 (MvPolynomial.X (some 1)) =
      MvPolynomial.X (localY (0 : Fin 3)) := unscaledLocalSubstitution_Y_succ 3 0 0 0
  have h2 : unscaledLocalSubstitution (R := Geom) 3 0 0 (MvPolynomial.X (some 2)) =
      MvPolynomial.X (localY (1 : Fin 3)) := unscaledLocalSubstitution_Y_succ 3 0 0 1
  have h3 : unscaledLocalSubstitution (R := Geom) 3 0 0 (MvPolynomial.X (some 3)) =
      MvPolynomial.X (localY (2 : Fin 3)) := unscaledLocalSubstitution_Y_succ 3 0 0 2
  have b0 : backShift (MvPolynomial.X 0) = valueForm := by simp [backShift]
  have b (j : Fin 4) (hj : j ≠ 0) : backShift (MvPolynomial.X j) = MvPolynomial.X j := by
    simp [backShift, hj]
  rw [source_monomial_expr, form_monomial_expr]
  simp only [map_mul, map_pow, algHom_C, algebraMap_eq, unscaledLocalSubstitution_X, map_zero,
    zero_add, ← lift_value, h1, h2, h3, b0, b 1 (by decide), b 2 (by decide), b 3 (by decide),
    trimmed_other u 1 (by decide), trimmed_other u 2 (by decide), trimmed_other u 3 (by decide),
    liftJets_X]
  have hpow : T ^ r * T ^ u (some 1) * (T ^ 2) ^ u (some 2) * (T ^ 3) ^ u (some 3) =
      T ^ (u none + 61) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  calc
    _ = T ^ (u none + 61) * MvPolynomial.C a * liftJets valueForm ^ u (some 0) *
        MvPolynomial.X (localY (0 : Fin 3)) ^ u (some 1) *
        MvPolynomial.X (localY (1 : Fin 3)) ^ u (some 2) *
        MvPolynomial.X (localY (2 : Fin 3)) ^ u (some 3) := by rw [pow_add]; ring
    _ = _ := by
      rw [← hpow, ← hv, pow_add]
      simp [liftImage, liftPower, liftVar, mul_pow]
      ring

private theorem shift_projection (P : Local) :
    T ^ 61 * projectLowContact 109 P = projectLowContact 170 (T ^ 61 * P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e a =>
      have hmul : T ^ 61 * monomial e a = monomial (Finsupp.single (localT 3) 61 + e) a := by
        rw [MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      rw [project_monomial, hmul, project_monomial]
      have ho : localContactOrder 3 (Finsupp.single (localT 3) 61 + e) =
          61 + localContactOrder 3 e := by
        simp [localContactOrder, Finsupp.weight_single]
      have hlt : localContactOrder 3 (Finsupp.single (localT 3) 61 + e) < 170 ↔
          localContactOrder 3 e < 109 := by rw [ho]; omega
      by_cases he : localContactOrder 3 e < 109
      · simp [he, hlt.mpr he, hmul]
      · have hnot : ¬ localContactOrder 3 (Finsupp.single (localT 3) 61 + e) < 170 :=
          fun h => he (hlt.mp h)
        simp [he, hnot]
  | add P Q hP hQ => simp only [map_add, mul_add, hP, hQ]

private theorem shifted_constraint_monomial (u : JetVariable 3 →₀ ℕ) (hu : AnchorEligible u)
    (a : Geom) :
    let s := u.some.degree
    let g := (u none : ℤ) - u.some.weight jetIndex
    T ^ 61 * localConstraintAt 109 0 0 (monomial u a) =
      postprocess s g (selectedBlock s g ⟨monomial (trimmed u) a,
        (monomial_mem_restrictSupport (R := Geom)).mpr (Or.inl (trimmed_mem_band u hu))⟩) := by
  dsimp only [localConstraintAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [shift_projection, shifted_substitution u hu]
  have hi := hu.2.1
  change u.some.weight jetIndex ≤ 61 at hi
  let s := u.some.degree
  let g : ℤ := (u none : ℤ) - u.some.weight jetIndex
  let P := backShift (monomial (trimmed u) a)
  change postprocess s g P = postprocess s g
    (weightedTruncation targetOrder (Koala6974.Left2276RankCore.orderCutoff s g).toNat P)
  exact (postprocess_truncate s g (by dsimp [g]; omega) (backShift_hom u hu a)).symm

private theorem selected_zero (s : ℕ) (g : ℤ) (h : 109 - (s : ℤ) ≤ g) :
    selectedBlock s g = 0 := by
  apply LinearMap.ext
  intro q
  change weightedTruncation targetOrder (Koala6974.Left2276RankCore.orderCutoff s g).toNat (backShift q) = 0
  have hcut : (Koala6974.Left2276RankCore.orderCutoff s g).toNat = 0 := by
    unfold Koala6974.Left2276RankCore.orderCutoff; omega
  rw [hcut, weightedTruncation_eq_zero_iff, restrictWeightedOrder_zero]
  trivial

private abbrev Block := Fin 147 × Fin 170
private abbrev Image (b : Block) := LinearMap.range (selectedBlock b.1 (offset b.2))
private def assemble : (∀ b : Block, Image b) →ₗ[Geom] Local :=
  merge (fun b => postprocess b.1 (offset b.2))

private theorem postprocess_mem_assemble (b : Block) (s : ℕ) (g : ℤ)
    (hs : (b.1 : ℕ) = s) (hg : offset b.2 = g)
    (q : bandSpace (cap s) (-g) 61 16) :
    postprocess s g (selectedBlock s g q) ∈ LinearMap.range assemble := by
  subst s
  subst g
  let v : Image b := ⟨selectedBlock b.1 (offset b.2) q, LinearMap.mem_range_self _ q⟩
  exact ⟨Pi.single b v, merge_single (fun j : Block => postprocess j.1 (offset j.2)) b v⟩

private theorem shifted_monomial_mem_assemble (u : JetVariable 3 →₀ ℕ)
    (hu : AnchorEligible u) (a : Geom) :
    T ^ 61 * localConstraintAt 109 0 0 (monomial u a) ∈ LinearMap.range assemble := by
  classical
  let s := u.some.degree
  let g : ℤ := (u none : ℤ) - u.some.weight jetIndex
  let q : bandSpace (cap s) (-g) 61 16 :=
    ⟨monomial (trimmed u) a, (monomial_mem_restrictSupport (R := Geom)).mpr (Or.inl (trimmed_mem_band u hu))⟩
  have hmono : T ^ 61 * localConstraintAt 109 0 0 (monomial u a) =
      postprocess s g (selectedBlock s g q) := shifted_constraint_monomial u hu a
  rw [hmono]
  by_cases hg : g < 109
  · have hJ := hu.2.1
    change u.some.weight jetIndex ≤ 61 at hJ
    have hs : s < 147 := Nat.lt_succ_of_le hu.1
    have hr : (g + 61).toNat < 170 := by dsimp [g] at *; omega
    let b : Block := (⟨s, hs⟩, ⟨(g + 61).toNat, hr⟩)
    have ho : offset b.2 = g := by dsimp [b, offset, g]; omega
    exact postprocess_mem_assemble b s g rfl ho q
  · rw [selected_zero s g (by omega), LinearMap.zero_apply, map_zero]
    exact Submodule.zero_mem _

theorem origin_le_blocks :
    Module.finrank Geom (LinearMap.range (anchorLocal 0 0)) ≤
      ∑ s : Fin 147, ∑ r : Fin 170,
        Module.finrank Geom (LinearMap.range (Koala6974.Left2276RankCore.blockAt (cap s) s ((r : ℕ) - (61 : ℤ)))) := by
  classical
  let shift := LinearMap.mulLeft Geom (T ^ 61)
  have hshift : Function.Injective shift :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) h
  let shifted := shift.comp (anchorLocal 0 0)
  have hdim : Module.finrank Geom (LinearMap.range shifted) =
      Module.finrank Geom (LinearMap.range (anchorLocal 0 0)) := by
    rw [LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective shift hshift _).finrank_eq.symm
  have hsub : LinearMap.range shifted ≤ LinearMap.range assemble := by
    rintro _ ⟨Q, rfl⟩
    change shift (localConstraintAt 109 0 0 (Q : DifferentialPolynomial Geom 3)) ∈ _
    rw [(Q : DifferentialPolynomial Geom 3).as_sum, map_sum, map_sum]
    exact Submodule.sum_mem _ fun u hu => shifted_monomial_mem_assemble u (Q.property hu) _
  have (b : Block) : Module.Finite Geom (Image b) := by
    have : Module.Finite Geom (bandSpace (cap b.1) (-offset b.2) 61 16) :=
      restrictSupport_finite ((Finsupp.finite_of_degree_le _).subset fun _ he =>
        Nat.le_of_eq he.1)
    infer_instance
  calc
    _ = Module.finrank Geom (LinearMap.range shifted) := hdim.symm
    _ ≤ Module.finrank Geom (LinearMap.range assemble) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank Geom (∀ b : Block, Image b) := LinearMap.finrank_range_le assemble
    _ = _ := by
      rw [Module.finrank_pi_fintype, Fintype.sum_prod_type]
      rfl

end
end Koala6974.Left2276RankBlocks
end Left2276BlocksSec

namespace Koala6974.Left2276RankReceipt
open K1_13_1_1 (bandCount)
open AnchorPivot82180 (monoData)

abbrev Row := A6966Rows.Row

def good (d : ℕ) (r : Row) : Bool :=
  let x := r.bounds
  decide (x.deg = d ∧ r.index ≤ x.lo ∧ x.hi ≤ 61 ∧ x.top ≤ 16 ∧ r.ord ≤ x.ord ∧ x.tag = r.tag)

private def pivot (i : Fin 9) : AnchorPivot82180.E :=
  match i.val with
  | 0 => ⟨1,0,0,0⟩ | 1 => ⟨1,0,0,0⟩ | 2 => ⟨1,0,0,0⟩ | 3 => ⟨1,1,0,0⟩ | 4 => ⟨1,1,0,0⟩
  | 5 => ⟨1,0,1,0⟩ | 6 => ⟨2,0,1,0⟩ | 7 => ⟨1,3,0,0⟩ | _ => ⟨2,3,0,0⟩

private abbrev E := AnchorPivot82180.E
private abbrev Factor := A6966Rows.Factor

private def readFactors : ℕ → ℕ → List Factor × ℕ
  | 0, bits => ([], bits)
  | n+1, bits =>
    let i : Fin 9 := ⟨(bits % 16) % 9, Nat.mod_lt _ (by decide)⟩
    let k := bits / 16 % 16
    let rest := bits / 256
    let (fs, tail) := readFactors n (if k = 0 then rest / 64 else rest)
    ((i, if k = 0 then rest % 64 else k) :: fs, tail)

private def readSchedules : ℕ → ℕ → List (List Factor)
  | 0, _ => []
  | n+1, bits =>
    let (fs, rest) := readFactors (bits % 8) (bits / 8)
    fs :: readSchedules n rest

private def pivots (d i : ℕ) : List E :=
  (List.range (min (min d 16) (i / 3) + 1)).flatMap fun f =>
    let lo := i - (d + 2*f)
    let hi := min (d-f) ((i-3*f)/2)
    (List.range (hi+1-lo)).map fun k =>
      let c := lo+k
      let b := i-2*c-3*f
      ⟨d-b-c-f, b, c, f⟩

private def subtractPivot (e : E) (f : Factor) : E :=
  let p := pivot f.1
  ⟨e.a-f.2*p.a, e.b-f.2*p.b, e.c-f.2*p.c, e.f-f.2*p.f⟩

private def decodeRow (e : E) (fs : List Factor) : Row :=
  let r := fs.foldl subtractPivot e
  let x := (monoData r).plus (A6966Rows.measure fs)
  ⟨x.tag, x.lo, x.ord, r, fs⟩

def decode (d i start n data : ℕ) : List Row :=
  ((pivots d i).drop start).zipWith decodeRow (readSchedules n data)

def fee (s : ℕ) (r : Row) : ℕ := 109 + r.index - (s + r.ord)
def triangle (n : ℕ) : ℕ := n * (n+1) / 2

def stageRange : ℕ → ℕ × ℕ
  | 37 => (146, 147)
  | 38 => (145, 146)
  | 39 => (144, 145)
  | 40 => (143, 144)
  | 41 => (142, 143)
  | 42 => (141, 142)
  | 43 => (140, 141)
  | 44 => (139, 140)
  | 45 => (138, 139)
  | 46 => (137, 138)
  | 47 => (136, 137)
  | 48 => (135, 136)
  | 49 => (134, 135)
  | 50 => (133, 134)
  | 51 => (132, 133)
  | 52 => (131, 132)
  | 53 => (130, 131)
  | 54 => (129, 130)
  | 55 => (128, 129)
  | 56 => (127, 128)
  | 57 => (126, 127)
  | 58 => (125, 126)
  | 59 => (124, 125)
  | 60 => (123, 124)
  | 61 => (62, 123)
  | _ => (147, 147)

def lateLo (d : ℕ) : ℕ := (stageRange d).1
def lateHi (d : ℕ) : ℕ := (stageRange d).2

def price (d : ℕ) (r : Row) : ℕ :=
  fee d r + (triangle (fee (lateLo d) r) - triangle (fee (lateHi d) r))

def checkRows (d i upper lower : ℕ) : List Row → Bool
  | [] => true
  | r :: rs => decide (lower ≤ r.tag ∧ r.tag ≤ upper ∧ r.index = i) &&
      good d r && checkRows d i upper (r.tag + 1) rs

theorem checkRows_sound {d i u l : ℕ} {rs : List Row} (h : checkRows d i u l rs = true) :
    (∀ r ∈ rs, l ≤ r.tag ∧ r.tag ≤ u ∧ r.index = i ∧ good d r = true) ∧
      rs.Pairwise (fun a b => a.tag < b.tag) := by
  induction rs generalizing l with
  | nil => simp
  | cons r rs ih =>
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hu, hi⟩, hg⟩, hr⟩ := h
    obtain ⟨ha, hs⟩ := ih hr
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hs⟩⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hl, hu, hi, hg⟩
      · obtain ⟨hb, hc, hd, he⟩ := ha q hq
        exact ⟨by omega, hc, hd, he⟩
    · intro q hq
      exact (ha q hq).1

structure Chunk (d : ℕ) where
  index : ℕ
  lower : ℕ
  upper : ℕ
  size : ℕ
  total : ℕ
  rows : List Row
  checked : checkRows d index upper lower rows = true
  length_eq : rows.length = size
  total_eq : (rows.map (price d)).sum = total

def witnessRaw (d i start lo hi n total bits : ℕ)
    (checked : checkRows d i hi lo (decode d i start n bits) = true ∧
      (decode d i start n bits).length = n ∧
      ((decode d i start n bits).map (price d)).sum = total) : Chunk d :=
  ⟨i, lo, hi, n, total, decode d i start n bits, checked.1, checked.2.1, checked.2.2⟩

def rowsFrom {d : ℕ} (cs : List (Chunk d)) : List Row :=
  cs.flatMap Chunk.rows

theorem rowsFrom_good {d : ℕ} (cs : List (Chunk d)) :
    ∀ r ∈ rowsFrom cs, good d r = true := by
  intro r hr
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hr
  exact ((checkRows_sound c.checked).1 r hc).2.2.2

def chunksOrdered {d : ℕ} (limit : ℕ) : List (Chunk d) → Bool
  | [] => true
  | a :: cs => decide (limit ≤ a.lower ∧ a.lower ≤ a.upper) && chunksOrdered (a.upper + 1) cs

theorem rowsFrom_sorted_aux {d : ℕ} (cs : List (Chunk d)) (limit : ℕ)
    (h : chunksOrdered limit cs = true) :
    (rowsFrom cs).Pairwise (fun a b => a.tag < b.tag) ∧
      ∀ r ∈ rowsFrom cs, limit ≤ r.tag := by
  induction cs generalizing limit with
  | nil => simp [rowsFrom]
  | cons a cs ih =>
    simp only [chunksOrdered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs, hl⟩ := ih _ h.2
    have ha := checkRows_sound a.checked
    change (a.rows ++ rowsFrom cs).Pairwise _ ∧ _
    refine ⟨List.pairwise_append.mpr ⟨ha.2, hs, ?_⟩, ?_⟩
    · intro r hr q hq
      exact (ha.1 r hr).2.1.trans_lt (hl q hq)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h.1.1.trans (ha.1 r hr).1
      · exact (h.1.1.trans h.1.2).trans ((Nat.le_succ _).trans (hl r hr))

def mass {d : ℕ} (i : ℕ) (cs : List (Chunk d)) : ℕ :=
  (cs.map fun c => if i ≤ c.index then c.size else 0).sum

theorem mass_eq {d : ℕ} (i : ℕ) (cs : List (Chunk d)) :
    ((rowsFrom cs).filter fun r => decide (i ≤ r.index)).length = mass i cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change ((c.rows ++ rowsFrom cs).filter fun r => decide (i ≤ r.index)).length = _
    rw [List.filter_append, List.length_append, ih]
    have heq : c.rows.filter (fun r => decide (i ≤ r.index)) =
        c.rows.filter (fun _ => decide (i ≤ c.index)) := by
      apply List.filter_congr
      intro r hr
      rw [((checkRows_sound c.checked).1 r hr).2.2.1]
    rw [heq]
    by_cases h : i ≤ c.index <;> simp [mass, h, c.length_eq]

def total {d : ℕ} (cs : List (Chunk d)) : ℕ :=
  (cs.map Chunk.total).sum

theorem total_eq {d : ℕ} (cs : List (Chunk d)) :
    ((rowsFrom cs).map (price d)).sum = total cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change ((c.rows ++ rowsFrom cs).map (price d)).sum = _
    rw [List.map_append, List.sum_append, c.total_eq, ih]
    rfl

namespace Fast
open AnchorPivot82180 (Data)

def dataN : ℕ → Data
  | 0 => AnchorPivot82180.data0 | 1 => AnchorPivot82180.data1 | 2 => AnchorPivot82180.data2
  | 3 => AnchorPivot82180.data3 | 4 => AnchorPivot82180.data4 | 5 => AnchorPivot82180.data5
  | 6 => AnchorPivot82180.data6 | 7 => AnchorPivot82180.data7 | _ => AnchorPivot82190.data8

theorem dataN_eq (i : Fin 9) : dataN i.val = AnchorPivot82190.allData i := by
  fin_cases i <;> rfl

def plusF (x y : Data) : Data :=
  ⟨Nat.add x.deg y.deg, Nat.add x.lo y.lo, Nat.add x.hi y.hi, Nat.add x.top y.top,
    Nat.add x.ord y.ord, Nat.add x.tag y.tag⟩

def timesF (n : ℕ) (x : Data) : Data :=
  ⟨Nat.mul n x.deg, Nat.mul n x.lo, Nat.mul n x.hi, Nat.mul n x.top, Nat.mul n x.ord,
    Nat.mul n x.tag⟩

theorem plusF_eq (x y : Data) : plusF x y = x.plus y := rfl
theorem timesF_eq (n : ℕ) (x : Data) : timesF n x = x.times n := rfl

def measureF : List Factor → Data
  | [] => AnchorPivot82180.Data.unit
  | (i,k)::xs => plusF (timesF k (dataN i.val)) (measureF xs)

theorem measureF_eq (fs : List Factor) : measureF fs = A6966Rows.measure fs := by
  induction fs with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i, k⟩ := t
    simp only [measureF, A6966Rows.measure, dataN_eq, plusF_eq, timesF_eq, ih]

theorem cond_beq_zero (k a b : ℕ) : (cond (Nat.beq k 0) a b) = (if k = 0 then a else b) := by
  by_cases h : k = 0
  · subst h; rfl
  · have hb : Nat.beq k 0 = false := by
      cases hb : Nat.beq k 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [hb, if_neg h]; rfl

def readFactorsP : ℕ → ℕ → List Factor × ℕ
  | 0, bits => ([], bits)
  | n+1, bits =>
    (fun k rest => (fun p => (((⟨Nat.mod (Nat.mod bits 16) 9, Nat.mod_lt _ (by decide)⟩ : Fin 9),
        cond (Nat.beq k 0) (Nat.mod rest 64) k) :: p.1, p.2))
      (readFactorsP n (cond (Nat.beq k 0) (Nat.div rest 64) rest)))
      (Nat.mod (Nat.div bits 16) 16) (Nat.div bits 256)

theorem readFactorsP_eq (n bits : ℕ) : readFactorsP n bits = readFactors n bits := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    simp only [readFactorsP, readFactors, cond_beq_zero, ih]
    rfl

def readSchedulesP : ℕ → ℕ → List (List Factor)
  | 0, _ => []
  | n+1, bits =>
    (fun p => p.1 :: readSchedulesP n p.2) (readFactorsP (Nat.mod bits 8) (Nat.div bits 8))

theorem readSchedulesP_eq (n bits : ℕ) : readSchedulesP n bits = readSchedules n bits := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    simp only [readSchedulesP, readSchedules, readFactorsP_eq, ih]
    rfl

def pivotsP (d i : ℕ) : List E :=
  (List.range (Nat.add (min (min d 16) (Nat.div i 3)) 1)).flatMap fun f =>
    (fun lo => (fun hi => (List.range (Nat.sub (Nat.add hi 1) lo)).map fun k =>
      (fun c => (fun b => (⟨Nat.sub (Nat.sub (Nat.sub d b) c) f, b, c, f⟩ : E))
        (Nat.sub (Nat.sub i (Nat.mul 2 c)) (Nat.mul 3 f))) (Nat.add lo k))
      (min (Nat.sub d f) (Nat.div (Nat.sub i (Nat.mul 3 f)) 2)))
      (Nat.sub i (Nat.add d (Nat.mul 2 f)))

theorem pivotsP_eq (d i : ℕ) : pivotsP d i = pivots d i := rfl

def subtractPivotP (e : E) (f : Factor) : E :=
  (fun p => (⟨Nat.sub e.a (Nat.mul f.2 p.a), Nat.sub e.b (Nat.mul f.2 p.b),
    Nat.sub e.c (Nat.mul f.2 p.c), Nat.sub e.f (Nat.mul f.2 p.f)⟩ : E)) (pivot f.1)

theorem subtractPivotP_eq : subtractPivotP = subtractPivot := rfl

def decodeRowP (e : E) (fs : List Factor) : Row :=
  (fun r => (fun x => (⟨x.tag, x.lo, x.ord, r, fs⟩ : Row))
    (plusF (monoData r) (measureF fs))) (fs.foldl subtractPivotP e)

theorem decodeRowP_eq (e : E) (fs : List Factor) : decodeRowP e fs = decodeRow e fs := by
  unfold decodeRowP decodeRow
  simp only [measureF_eq, plusF_eq, subtractPivotP_eq]

def decodeP (d i start n data : ℕ) : List Row :=
  ((pivotsP d i).drop start).zipWith decodeRowP (readSchedulesP n data)

theorem decodeP_eq (d i start n data : ℕ) : decodeP d i start n data = decode d i start n data := by
  have h : decodeRowP = decodeRow := funext fun e => funext fun fs => decodeRowP_eq e fs
  unfold decodeP decode
  rw [pivotsP_eq, readSchedulesP_eq, h]

def blockLenP (d i f : ℕ) : ℕ :=
  Nat.sub (Nat.add (min (Nat.sub d f) (Nat.div (Nat.sub i (Nat.mul 3 f)) 2)) 1)
    (Nat.sub i (Nat.add d (Nat.mul 2 f)))

def blockP (d i f : ℕ) : List E :=
  (List.range (blockLenP d i f)).map fun k =>
    (fun c => (fun b => (⟨Nat.sub (Nat.sub (Nat.sub d b) c) f, b, c, f⟩ : E))
      (Nat.sub (Nat.sub i (Nat.mul 2 c)) (Nat.mul 3 f)))
      (Nat.add (Nat.sub i (Nat.add d (Nat.mul 2 f))) k)

theorem pivots_eq_blocks (d i : ℕ) :
    pivots d i = (List.range (Nat.add (min (min d 16) (Nat.div i 3)) 1)).flatMap (blockP d i) := rfl

def goP (d i : ℕ) : ℕ → ℕ → ℕ → List E
  | 0, _, _ => []
  | r+1, f, s =>
    cond (Nat.ble (blockLenP d i f) s) (goP d i r (Nat.add f 1) (Nat.sub s (blockLenP d i f)))
      ((blockP d i f).drop s ++ goP d i r (Nat.add f 1) 0)

theorem goP_eq (d i : ℕ) (r : ℕ) : ∀ f s,
    ((List.range' f r).flatMap (blockP d i)).drop s = goP d i r f s := by
  induction r with
  | zero => intro f s; simp [goP]
  | succ r ih =>
    intro f s
    rw [List.range'_succ, List.flatMap_cons, List.drop_append]
    have hlen : (blockP d i f).length = blockLenP d i f := by simp [blockP]
    rw [hlen]
    unfold goP
    by_cases h : blockLenP d i f ≤ s
    · rw [Nat.ble_eq_true_of_le h]
      have h0 : (blockP d i f).drop s = [] := List.drop_of_length_le (by rw [hlen]; exact h)
      rw [h0, List.nil_append, ih]
      rfl
    · have hb : Nat.ble (blockLenP d i f) s = false := by
        cases hb : Nat.ble (blockLenP d i f) s
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) h
      rw [hb]
      have h1 : s - blockLenP d i f = 0 := by omega
      rw [h1, List.drop_zero]
      have h2 := ih (f+1) 0
      rw [List.drop_zero] at h2
      rw [h2]
      rfl

def pivFromP (d i start : ℕ) : List E :=
  goP d i (Nat.add (min (min d 16) (Nat.div i 3)) 1) 0 start

theorem pivFromP_eq (d i start : ℕ) : pivFromP d i start = (pivots d i).drop start := by
  rw [pivots_eq_blocks, List.range_eq_range', goP_eq]
  rfl

def decodeQ (d i start n data : ℕ) : List Row :=
  (pivFromP d i start).zipWith decodeRowP (readSchedulesP n data)

theorem decodeQ_eq (d i start n data : ℕ) : decodeQ d i start n data = decode d i start n data := by
  rw [← decodeP_eq]
  unfold decodeQ decodeP
  rw [pivFromP_eq, pivotsP_eq]

def goodF (d : ℕ) (r : Row) : Bool :=
  (fun x => decide (x.deg = d ∧ r.index ≤ x.lo ∧ x.hi ≤ 61 ∧ x.top ≤ 16 ∧ r.ord ≤ x.ord ∧
    x.tag = r.tag)) (plusF (monoData r.e) (measureF r.factors))

theorem goodF_eq (d : ℕ) (r : Row) : goodF d r = good d r := by
  unfold goodF good A6966Rows.Row.bounds
  rw [measureF_eq, plusF_eq]

def checkRowsF (d i upper lower : ℕ) : List Row → Bool
  | [] => true
  | r :: rs => decide (lower ≤ r.tag ∧ r.tag ≤ upper ∧ r.index = i) &&
      goodF d r && checkRowsF d i upper (r.tag + 1) rs

theorem checkRowsF_eq (d i upper lower : ℕ) (rs : List Row) :
    checkRowsF d i upper lower rs = checkRows d i upper lower rs := by
  induction rs generalizing lower with
  | nil => rfl
  | cons r rs ih => simp only [checkRowsF, checkRows, goodF_eq, ih]

def feeP (s : ℕ) (r : Row) : ℕ := Nat.sub (Nat.add 109 r.index) (Nat.add s r.ord)
def triP (n : ℕ) : ℕ := Nat.div (Nat.mul n (Nat.add n 1)) 2

def priceSumP (d lo hi : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.add (feeP d r) (Nat.sub (triP (feeP lo r)) (triP (feeP hi r))))
      (priceSumP d lo hi rs)

theorem priceSumP_eq (d : ℕ) (rs : List Row) :
    priceSumP d (lateLo d) (lateHi d) rs = (rs.map (price d)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [priceSumP, List.map_cons, List.sum_cons, ih]
    rfl

private structure FacState where
  ea : ℕ
  eb : ℕ
  ec : ℕ
  ef : ℕ
  deg : ℕ
  lo : ℕ
  hi : ℕ
  top : ℕ
  ord : ℕ
  tag : ℕ
  bits : ℕ

private def facStep (idx k : ℕ) (st : FacState) (bits' : ℕ) : FacState :=
  match idx with
  | 0 => ⟨Nat.sub st.ea k, st.eb, st.ec, st.ef,
          Nat.add st.deg k, st.lo, Nat.add st.hi k, st.top, Nat.add st.ord k,
          Nat.add st.tag (Nat.mul 30000 k), bits'⟩
  | 1 => ⟨Nat.sub st.ea k, st.eb, st.ec, st.ef,
          Nat.add st.deg k, st.lo, Nat.add st.hi (Nat.mul 2 k), st.top, Nat.add st.ord (Nat.mul 2 k),
          Nat.add st.tag (Nat.mul 30000 k), bits'⟩
  | 2 => ⟨Nat.sub st.ea k, st.eb, st.ec, st.ef,
          Nat.add st.deg k, st.lo, Nat.add st.hi (Nat.mul 3 k), Nat.add st.top k, Nat.add st.ord (Nat.mul 3 k),
          Nat.add st.tag (Nat.mul 30000 k), bits'⟩
  | 3 => ⟨Nat.sub st.ea k, Nat.sub st.eb k, st.ec, st.ef,
          Nat.add st.deg (Nat.mul 2 k), Nat.add st.lo k, Nat.add st.hi (Nat.mul 2 k), st.top, Nat.add st.ord (Nat.mul 2 k),
          Nat.add st.tag (Nat.mul 50000 k), bits'⟩
  | 4 => ⟨Nat.sub st.ea k, Nat.sub st.eb k, st.ec, st.ef,
          Nat.add st.deg (Nat.mul 2 k), Nat.add st.lo k, Nat.add st.hi (Nat.mul 3 k), Nat.add st.top k, Nat.add st.ord (Nat.mul 3 k),
          Nat.add st.tag (Nat.mul 50000 k), bits'⟩
  | 5 => ⟨Nat.sub st.ea k, st.eb, Nat.sub st.ec k, st.ef,
          Nat.add st.deg (Nat.mul 2 k), Nat.add st.lo (Nat.mul 2 k), Nat.add st.hi (Nat.mul 4 k), Nat.add st.top k, Nat.add st.ord (Nat.mul 4 k),
          Nat.add st.tag (Nat.mul 40001 k), bits'⟩
  | 6 => ⟨Nat.sub st.ea (Nat.mul 2 k), st.eb, Nat.sub st.ec k, st.ef,
          Nat.add st.deg (Nat.mul 3 k), Nat.add st.lo (Nat.mul 2 k), Nat.add st.hi (Nat.mul 3 k), Nat.add st.top k, Nat.add st.ord (Nat.mul 3 k),
          Nat.add st.tag (Nat.mul 70001 k), bits'⟩
  | 7 => ⟨Nat.sub st.ea k, Nat.sub st.eb (Nat.mul 3 k), st.ec, st.ef,
          Nat.add st.deg (Nat.mul 4 k), Nat.add st.lo (Nat.mul 3 k), Nat.add st.hi (Nat.mul 4 k), Nat.add st.top k, Nat.add st.ord (Nat.mul 3 k),
          Nat.add st.tag (Nat.mul 90000 k), bits'⟩
  | _ => ⟨Nat.sub st.ea (Nat.mul 2 k), Nat.sub st.eb (Nat.mul 3 k), st.ec, st.ef,
          Nat.add st.deg (Nat.mul 5 k), Nat.add st.lo (Nat.mul 3 k), Nat.add st.hi (Nat.mul 6 k), Nat.add st.top (Nat.mul 2 k), Nat.add st.ord (Nat.mul 6 k),
          Nat.add st.tag (Nat.mul 120000 k), bits'⟩

private def facLoop : ℕ → FacState → FacState
  | 0, st => st
  | m + 1, st =>
    let raw := Nat.land st.bits 15
    let idx := cond (Nat.ble 9 raw) (Nat.sub raw 9) raw
    let k0 := Nat.land (Nat.shiftRight st.bits 4) 15
    let rest := Nat.shiftRight st.bits 8
    let k := cond (Nat.beq k0 0) (Nat.land rest 63) k0
    let bits' := cond (Nat.beq k0 0) (Nat.shiftRight rest 6) rest
    facLoop m (facStep idx k st bits')

private structure PivState where
  rem : ℕ
  f : ℕ
  s : ℕ

private def skipPiv (d i : ℕ) : ℕ → ℕ → ℕ → PivState
  | 0, f, s => ⟨0, f, s⟩
  | r + 1, f, s =>
    let bl := blockLenP d i f
    cond (Nat.ble bl s) (skipPiv d i r (Nat.add f 1) (Nat.sub s bl)) ⟨r + 1, f, s⟩

private def rowLoop (d i lLo lHi hi total : ℕ) : ℕ → ℕ → ℕ → ℕ → PivState → Bool
  | 0, _, acc, _, _ => Nat.beq acc total
  | n + 1, lower, acc, bits, ps =>
    match ps.rem with
    | 0 => false
    | r + 1 =>
      let f := ps.f
      let s := ps.s
      let loF := Nat.sub i (Nat.add d (Nat.mul 2 f))
      let hiF := min (Nat.sub d f) (Nat.shiftRight (Nat.sub i (Nat.mul 3 f)) 1)
      let bl := Nat.sub (Nat.add hiF 1) loF
      let c := Nat.add loF s
      let b := Nat.sub (Nat.sub i (Nat.mul 2 c)) (Nat.mul 3 f)
      let a := Nat.sub (Nat.sub (Nat.sub d b) c) f
      let m := Nat.land bits 7
      let st := facLoop m ⟨a, b, c, f, 0, 0, 0, 0, 0, 0, Nat.shiftRight bits 3⟩
      let idxM := Nat.add (Nat.add st.eb (Nat.mul 2 st.ec)) (Nat.mul 3 st.ef)
      let xDeg := Nat.add (Nat.add (Nat.add (Nat.add st.ea st.eb) st.ec) st.ef) st.deg
      let xLo := Nat.add idxM st.lo
      let xHi := Nat.add idxM st.hi
      let xTop := Nat.add st.ef st.top
      let xOrd := Nat.add (Nat.add st.ec (Nat.mul 2 st.ef)) st.ord
      let xTag := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 30000 st.ea) (Nat.mul 20000 st.eb)) (Nat.mul 10001 st.ec)) (Nat.mul 64 st.ef)) st.tag
      Nat.ble lower xTag && Nat.ble xTag hi && Nat.beq xLo i &&
      Nat.beq xDeg d && Nat.ble xHi 61 && Nat.ble xTop 16 &&
      (let f0 := Nat.sub (Nat.add 109 i) (Nat.add d xOrd)
       let f1 := Nat.sub (Nat.add 109 i) (Nat.add lLo xOrd)
       let f2 := Nat.sub (Nat.add 109 i) (Nat.add lHi xOrd)
       let pr := Nat.add f0 (Nat.sub (Nat.shiftRight (Nat.mul f1 (Nat.add f1 1)) 1)
                                     (Nat.shiftRight (Nat.mul f2 (Nat.add f2 1)) 1))
       let s' := Nat.add s 1
       let nextPs := cond (Nat.blt s' bl) ⟨r + 1, f, s'⟩ (skipPiv d i r (Nat.add f 1) 0)
       rowLoop d i lLo lHi hi total n (Nat.add xTag 1) (Nat.add acc pr) st.bits nextPs)

def fastOK (d i start lo hi n total bits : ℕ) : Bool :=
  let numF := Nat.add (min (min d 16) (Nat.div i 3)) 1
  rowLoop d i (lateLo d) (lateHi d) hi total n lo 0 bits (skipPiv d i numF 0 start)

private theorem land_eq_mod_pow2 (x k : ℕ) : Nat.land x (2 ^ k - 1) = Nat.mod x (2 ^ k) :=
  Nat.and_two_pow_sub_one_eq_mod x k

private theorem shiftRight_eq_div_pow2 (x k : ℕ) : Nat.shiftRight x k = x / 2 ^ k :=
  Nat.shiftRight_eq_div_pow x k

private theorem mod9_of_lt16 (r : ℕ) (hr : r < 16) :
    cond (Nat.ble 9 r) (Nat.sub r 9) r = r % 9 := by
  interval_cases r <;> rfl

private theorem facStep_eq (idx k : ℕ) (hidx : idx < 9) (st : FacState) (bits' : ℕ) :
    let st' := facStep idx k st bits'
    let e0 : E := ⟨st.ea, st.eb, st.ec, st.ef⟩
    let d0 : Data := ⟨st.deg, st.lo, st.hi, st.top, st.ord, st.tag⟩
    let f : Factor := (⟨idx, hidx⟩, k)
    (⟨st'.ea, st'.eb, st'.ec, st'.ef⟩ : E) = subtractPivotP e0 f ∧
    (⟨st'.deg, st'.lo, st'.hi, st'.top, st'.ord, st'.tag⟩ : Data) = plusF d0 (timesF k (dataN idx)) ∧
    st'.bits = bits' := by
  interval_cases idx <;>
    refine ⟨?_, ?_, rfl⟩
  all_goals
    simp only [facStep, subtractPivotP, pivot, plusF, timesF, dataN,
      AnchorPivot82180.data0, AnchorPivot82180.data1, AnchorPivot82180.data2,
      AnchorPivot82180.data3, AnchorPivot82180.data4, AnchorPivot82180.data5,
      AnchorPivot82180.data6, AnchorPivot82180.data7, AnchorPivot82190.data8,
      Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    congr 1 <;> omega

private theorem plusF_assoc (a b c : Data) : plusF (plusF a b) c = plusF a (plusF b c) := by
  rcases a; rcases b; rcases c; unfold plusF; simp only [Nat.add_eq, Nat.add_assoc]

private theorem plusF_comm (a b : Data) : plusF a b = plusF b a := by
  rcases a; rcases b; unfold plusF; simp only [Nat.add_eq, Nat.add_comm]

private theorem plusF_unit (a : Data) : plusF a AnchorPivot82180.Data.unit = a := by
  rcases a; unfold plusF AnchorPivot82180.Data.unit; simp only [Nat.add_eq, Nat.add_zero]

private theorem facLoop_eq (m : ℕ) : ∀ (st : FacState),
    let res := facLoop m st
    let p := readFactorsP m st.bits
    let e0 : E := ⟨st.ea, st.eb, st.ec, st.ef⟩
    let d0 : Data := ⟨st.deg, st.lo, st.hi, st.top, st.ord, st.tag⟩
    (⟨res.ea, res.eb, res.ec, res.ef⟩ : E) = p.1.foldl subtractPivotP e0 ∧
    (⟨res.deg, res.lo, res.hi, res.top, res.ord, res.tag⟩ : Data) = plusF d0 (measureF p.1) ∧
    res.bits = p.2 := by
  induction m with
  | zero =>
    intro st
    refine ⟨rfl, ?_, rfl⟩
    exact (plusF_unit _).symm
  | succ m ih =>
    intro st
    have hraw : Nat.land st.bits 15 = Nat.mod st.bits 16 := by
      have := land_eq_mod_pow2 st.bits 4; simpa using this
    have hidx_eq : cond (Nat.ble 9 (Nat.land st.bits 15)) (Nat.sub (Nat.land st.bits 15) 9) (Nat.land st.bits 15) =
        Nat.mod (Nat.mod st.bits 16) 9 := by
      rw [hraw]; exact mod9_of_lt16 _ (Nat.mod_lt _ (by decide))
    have hk0 : Nat.land (Nat.shiftRight st.bits 4) 15 = Nat.mod (Nat.div st.bits 16) 16 := by
      rw [shiftRight_eq_div_pow2 _ 4, show (2 ^ 4 : ℕ) = 16 by decide]
      exact land_eq_mod_pow2 (Nat.div st.bits 16) 4
    have hrest : Nat.shiftRight st.bits 8 = Nat.div st.bits 256 := by
      rw [shiftRight_eq_div_pow2 _ 8]; rfl
    have hland63 : Nat.land (Nat.div st.bits 256) 63 = Nat.mod (Nat.div st.bits 256) 64 := by
      exact land_eq_mod_pow2 (Nat.div st.bits 256) 6
    have hshr6 : Nat.shiftRight (Nat.div st.bits 256) 6 = Nat.div (Nat.div st.bits 256) 64 := by
      rw [shiftRight_eq_div_pow2 _ 6]; rfl
    have hidx_lt : Nat.mod (Nat.mod st.bits 16) 9 < 9 := Nat.mod_lt _ (by decide)
    set idx := Nat.mod (Nat.mod st.bits 16) 9
    set k0 := Nat.mod (Nat.div st.bits 16) 16
    set rest := Nat.div st.bits 256
    set k := cond (Nat.beq k0 0) (Nat.mod rest 64) k0
    set bits' := cond (Nat.beq k0 0) (Nat.div rest 64) rest
    have hstep_eq : facLoop (m + 1) st = facLoop m (facStep idx k st bits') := by
      conv_lhs => unfold facLoop
      dsimp only
      rw [hidx_eq, hk0, hrest, hland63, hshr6]
    rw [hstep_eq]
    have hfs := facStep_eq idx k hidx_lt st bits'
    have hih := ih (facStep idx k st bits')
    dsimp only at hfs hih ⊢
    rcases hfs with ⟨hfsE, hfsD, hfsB⟩
    rcases hih with ⟨hihE, hihD, hihB⟩
    have hrp : readFactorsP (m + 1) st.bits =
        ((⟨idx, hidx_lt⟩, k) :: (readFactorsP m bits').1, (readFactorsP m bits').2) := rfl
    rw [hfsB] at hihE hihD hihB
    rw [hrp]
    refine ⟨?_, ?_, hihB⟩
    · simp only [List.foldl_cons, ← hfsE]; exact hihE
    · rw [hihD, hfsD, plusF_assoc]; rfl

private theorem skipPiv_eq (d i : ℕ) : ∀ (r f s : ℕ),
    let ps := skipPiv d i r f s
    goP d i r f s = goP d i ps.rem ps.f ps.s ∧
    (ps.rem = 0 ∨ ps.s < blockLenP d i ps.f) := by
  intro r
  induction r with
  | zero => intro f s; exact ⟨rfl, Or.inl rfl⟩
  | succ r ih =>
    intro f s
    unfold skipPiv
    cases h : Nat.ble (blockLenP d i f) s with
    | true =>
      dsimp only
      rw [h, Bool.cond_true]
      have h1 := ih (Nat.add f 1) (Nat.sub s (blockLenP d i f))
      dsimp only at h1
      refine ⟨?_, h1.2⟩
      conv_lhs => unfold goP
      rw [h, Bool.cond_true]
      exact h1.1
    | false =>
      dsimp only
      rw [h, Bool.cond_false]
      refine ⟨rfl, Or.inr ?_⟩
      by_contra hge
      dsimp only at hge
      have hle : blockLenP d i f ≤ s := by omega
      rw [Nat.ble_eq_true_of_le hle] at h
      exact Bool.noConfusion h

private theorem blockP_drop_cons (d i f s : ℕ) (hs : s < blockLenP d i f) :
    (blockP d i f).drop s =
      (let loF := Nat.sub i (Nat.add d (Nat.mul 2 f))
       let c := Nat.add loF s
       let b := Nat.sub (Nat.sub i (Nat.mul 2 c)) (Nat.mul 3 f)
       let a := Nat.sub (Nat.sub (Nat.sub d b) c) f
       (⟨a, b, c, f⟩ : E)) :: (blockP d i f).drop (Nat.add s 1) := by
  unfold blockP
  rw [← List.map_drop, ← List.map_drop, List.range_eq_range', List.drop_range']
  have h1 : blockLenP d i f - s = (blockLenP d i f - (s + 1)) + 1 := by omega
  rw [h1, List.range'_succ, List.map_cons, List.drop_range']
  simp only [Nat.zero_add, Nat.mul_one, Nat.add_eq]

private theorem goP_cons (d i r f s : ℕ) (hs : s < blockLenP d i f) :
    goP d i (r + 1) f s =
      (let loF := Nat.sub i (Nat.add d (Nat.mul 2 f))
       let c := Nat.add loF s
       let b := Nat.sub (Nat.sub i (Nat.mul 2 c)) (Nat.mul 3 f)
       let a := Nat.sub (Nat.sub (Nat.sub d b) c) f
       (⟨a, b, c, f⟩ : E)) ::
      (if s + 1 < blockLenP d i f then goP d i (r + 1) f (s + 1) else goP d i r (f + 1) 0) := by
  have hb : Nat.ble (blockLenP d i f) s = false := by
    cases e : Nat.ble (blockLenP d i f) s
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true e) (by omega)
  conv_lhs => unfold goP
  rw [hb, Bool.cond_false, blockP_drop_cons d i f s hs, List.cons_append]
  congr 1
  by_cases hs1 : s + 1 < blockLenP d i f
  · rw [if_pos hs1]
    have hb1 : Nat.ble (blockLenP d i f) (s + 1) = false := by
      cases e : Nat.ble (blockLenP d i f) (s + 1)
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) (by omega)
    conv_rhs => unfold goP
    rw [hb1, Bool.cond_false]
  · rw [if_neg hs1]
    have hlen : (blockP d i f).length = blockLenP d i f := by simp [blockP]
    have hnil : (blockP d i f).drop (Nat.add s 1) = [] :=
      List.drop_of_length_le (by rw [hlen]; simp only [Nat.add_eq]; omega)
    rw [hnil, List.nil_append]

private theorem rowLoop_sound (d i hi total : ℕ) :
    ∀ (n lower acc bits : ℕ) (ps : PivState),
      (ps.rem = 0 ∨ ps.s < blockLenP d i ps.f) →
      rowLoop d i (lateLo d) (lateHi d) hi total n lower acc bits ps = true →
      let rows := (goP d i ps.rem ps.f ps.s).zipWith decodeRowP (readSchedulesP n bits)
      checkRowsF d i hi lower rows = true ∧
      rows.length = n ∧
      acc + priceSumP d (lateLo d) (lateHi d) rows = total := by
  intro n
  induction n with
  | zero =>
    intro lower acc bits ps _ h
    unfold rowLoop at h
    refine ⟨by simp [readSchedulesP, checkRowsF], by simp [readSchedulesP], ?_⟩
    simpa [priceSumP, readSchedulesP] using Nat.eq_of_beq_eq_true h
  | succ n ih =>
    intro lower acc bits ps hps h
    rcases ps with ⟨rem, f, s⟩
    cases rem with
    | zero => simp [rowLoop] at h
    | succ r =>
      have hs : s < blockLenP d i f := by
        rcases hps with h0 | hlt
        · exact absurd h0 (Nat.succ_ne_zero r)
        · exact hlt
      have hbl_eq : Nat.sub (Nat.add (min (Nat.sub d f) (Nat.shiftRight (Nat.sub i (Nat.mul 3 f)) 1)) 1)
          (Nat.sub i (Nat.add d (Nat.mul 2 f))) = blockLenP d i f := by
        unfold blockLenP; rw [shiftRight_eq_div_pow2 _ 1]; rfl
      have hgo := goP_cons d i r f s hs
      set loF := Nat.sub i (Nat.add d (Nat.mul 2 f))
      set c := Nat.add loF s
      set b := Nat.sub (Nat.sub i (Nat.mul 2 c)) (Nat.mul 3 f)
      set a := Nat.sub (Nat.sub (Nat.sub d b) c) f
      set e : E := ⟨a, b, c, f⟩
      have hm_eq : Nat.land bits 7 = Nat.mod bits 8 := by
        have := land_eq_mod_pow2 bits 3; simpa using this
      have hb3_eq : Nat.shiftRight bits 3 = Nat.div bits 8 := by
        rw [shiftRight_eq_div_pow2 _ 3]; rfl
      set st0 : FacState := ⟨a, b, c, f, 0, 0, 0, 0, 0, 0, Nat.div bits 8⟩
      have hfl := facLoop_eq (Nat.mod bits 8) st0
      dsimp only at hfl
      rcases hfl with ⟨hflE, hflD, hflB⟩
      set st := facLoop (Nat.mod bits 8) st0
      set p := readFactorsP (Nat.mod bits 8) (Nat.div bits 8)
      set row := decodeRowP e p.1
      have hr_e : row.e = ⟨st.ea, st.eb, st.ec, st.ef⟩ := hflE.symm
      have hm_d : measureF p.1 = ⟨st.deg, st.lo, st.hi, st.top, st.ord, st.tag⟩ := by
        have h0 : (⟨0, 0, 0, 0, 0, 0⟩ : Data) = AnchorPivot82180.Data.unit := rfl
        have h1 : plusF AnchorPivot82180.Data.unit (measureF p.1) = measureF p.1 := by
          rw [plusF_comm, plusF_unit]
        rw [h0, h1] at hflD
        exact hflD.symm
      set x := plusF (monoData row.e) (measureF p.1)
      have hx_eq : x =
          ⟨Nat.add (Nat.add (Nat.add (Nat.add st.ea st.eb) st.ec) st.ef) st.deg,
           Nat.add (Nat.add (Nat.add st.eb (Nat.mul 2 st.ec)) (Nat.mul 3 st.ef)) st.lo,
           Nat.add (Nat.add (Nat.add st.eb (Nat.mul 2 st.ec)) (Nat.mul 3 st.ef)) st.hi,
           Nat.add st.ef st.top,
           Nat.add (Nat.add st.ec (Nat.mul 2 st.ef)) st.ord,
           Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 30000 st.ea) (Nat.mul 20000 st.eb)) (Nat.mul 10001 st.ec)) (Nat.mul 64 st.ef)) st.tag⟩ := by
        dsimp only [x]; rw [hr_e, hm_d]
        unfold plusF monoData AnchorPivot82180.E.deg AnchorPivot82180.E.index AnchorPivot82180.E.key
        simp only [Nat.add_eq, Nat.mul_eq]
      have hrow_tag : row.tag = x.tag := rfl
      have hrow_idx : row.index = x.lo := rfl
      have hrow_ord : row.ord = x.ord := rfl
      unfold rowLoop at h
      dsimp only at h
      rw [hbl_eq, hm_eq, hb3_eq] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨hlo_le, hhi_le⟩, hidx_eq⟩, hdeg_eq⟩, hxhi_le⟩, hxtop_le⟩, hrec⟩ := h
      have hxlo : x.lo = i := by rw [hx_eq]; exact Nat.eq_of_beq_eq_true hidx_eq
      have hxdeg : x.deg = d := by rw [hx_eq]; exact Nat.eq_of_beq_eq_true hdeg_eq
      have hxhi : x.hi ≤ 61 := by rw [hx_eq]; exact Nat.le_of_ble_eq_true hxhi_le
      have hxtop : x.top ≤ 16 := by rw [hx_eq]; exact Nat.le_of_ble_eq_true hxtop_le
      have hlotag : lower ≤ x.tag := by rw [hx_eq]; exact Nat.le_of_ble_eq_true hlo_le
      have hhitag : x.tag ≤ hi := by rw [hx_eq]; exact Nat.le_of_ble_eq_true hhi_le
      have hpr_eq :
          Nat.add (Nat.sub (Nat.add 109 i) (Nat.add d x.ord))
            (Nat.sub (Nat.shiftRight (Nat.mul (Nat.sub (Nat.add 109 i) (Nat.add (lateLo d) x.ord))
                        (Nat.add (Nat.sub (Nat.add 109 i) (Nat.add (lateLo d) x.ord)) 1)) 1)
                     (Nat.shiftRight (Nat.mul (Nat.sub (Nat.add 109 i) (Nat.add (lateHi d) x.ord))
                        (Nat.add (Nat.sub (Nat.add 109 i) (Nat.add (lateHi d) x.ord)) 1)) 1)) =
          Nat.add (feeP d row) (Nat.sub (triP (feeP (lateLo d) row)) (triP (feeP (lateHi d) row))) := by
        unfold feeP triP
        rw [hrow_idx, hrow_ord, hxlo, shiftRight_eq_div_pow2 _ 1, shiftRight_eq_div_pow2 _ 1]
        rfl
      set nextPs := cond (Nat.blt (Nat.add s 1) (blockLenP d i f)) ⟨r + 1, f, Nat.add s 1⟩ (skipPiv d i r (Nat.add f 1) 0)
      have hnext_ok : (nextPs.rem = 0 ∨ nextPs.s < blockLenP d i nextPs.f) ∧
          goP d i nextPs.rem nextPs.f nextPs.s =
          (if s + 1 < blockLenP d i f then goP d i (r + 1) f (s + 1) else goP d i r (f + 1) 0) := by
        dsimp only [nextPs]
        by_cases hs1 : s + 1 < blockLenP d i f
        · rw [Nat.blt_eq.mpr hs1, Bool.cond_true, if_pos hs1]
          exact ⟨Or.inr hs1, rfl⟩
        · have hb : Nat.blt (Nat.add s 1) (blockLenP d i f) = false :=
            Bool.eq_false_iff.mpr (fun hl => hs1 (Nat.blt_eq.mp hl))
          rw [hb, Bool.cond_false, if_neg hs1]
          have hsp := skipPiv_eq d i r (Nat.add f 1) 0
          exact ⟨hsp.2, hsp.1.symm⟩
      have hih := ih (Nat.add x.tag 1)
        (Nat.add acc (Nat.add (feeP d row) (Nat.sub (triP (feeP (lateLo d) row)) (triP (feeP (lateHi d) row)))))
        p.2 nextPs hnext_ok.1 (by
          rw [← hflB, ← hpr_eq]
          convert hrec using 2 <;> rw [hx_eq])
      dsimp only at hih ⊢
      rw [hgo, hnext_ok.2.symm]
      have hrs : readSchedulesP (n + 1) bits = p.1 :: readSchedulesP n p.2 := rfl
      rw [hrs, List.zipWith_cons_cons]
      refine ⟨?_, ?_, ?_⟩
      · unfold checkRowsF goodF
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨hlotag, hhitag, hxlo⟩, ?_⟩, hih.1⟩
        change x.deg = d ∧ x.lo ≤ x.lo ∧ x.hi ≤ 61 ∧ x.top ≤ 16 ∧ x.ord ≤ x.ord ∧ x.tag = x.tag
        exact ⟨hxdeg, le_rfl, hxhi, hxtop, le_rfl, rfl⟩
      · simp only [List.length_cons, hih.2.1]
      · unfold priceSumP
        have htot := hih.2.2
        change acc + ((feeP d row).add ((triP (feeP (lateLo d) row)).sub (triP (feeP (lateHi d) row))) +
          priceSumP d (lateLo d) (lateHi d)
            (List.zipWith decodeRowP (goP d i nextPs.rem nextPs.f nextPs.s) (readSchedulesP n p.2))) = total
        simp only [Nat.add_eq] at htot ⊢
        omega

theorem fastOK_sound (d i start lo hi n total bits : ℕ)
    (h : fastOK d i start lo hi n total bits = true) :
    checkRows d i hi lo (decode d i start n bits) = true ∧
      (decode d i start n bits).length = n ∧
      ((decode d i start n bits).map (price d)).sum = total := by
  unfold fastOK at h
  have hsp := skipPiv_eq d i (Nat.add (min (min d 16) (Nat.div i 3)) 1) 0 start
  have hrl := rowLoop_sound d i hi total n lo 0 bits _ hsp.2 h
  dsimp only at hrl
  rw [← hsp.1] at hrl
  have hdec : (goP d i (Nat.add (min (min d 16) (Nat.div i 3)) 1) 0 start).zipWith decodeRowP (readSchedulesP n bits) =
      decode d i start n bits := by
    rw [← decodeQ_eq]; rfl
  rw [hdec] at hrl
  rw [checkRowsF_eq] at hrl
  rw [priceSumP_eq, Nat.zero_add] at hrl
  exact hrl

def witnessFast (d i start lo hi n total bits : ℕ)
    (h : fastOK d i start lo hi n total bits = true) : Chunk d :=
  witnessRaw d i start lo hi n total bits (fastOK_sound d i start lo hi n total bits h)

def bcInner (d j f c : ℕ) : ℕ :=
  Nat.sub (Nat.add (min (Nat.sub (Nat.sub d f) c) (Nat.sub (Nat.sub 61 (Nat.mul 2 c)) (Nat.mul 3 f))) 1)
    (Nat.sub j (Nat.add (Nat.mul 2 c) (Nat.mul 3 f)))

def bcN (d j : ℕ) : ℕ :=
  K1_13_1_1.sumRange (Nat.add (min d 16) 1) fun f =>
    K1_13_1_1.sumRange (Nat.add (min (Nat.sub d f) (Nat.div (Nat.sub 61 (Nat.mul 3 f)) 2)) 1)
      fun c => bcInner d j f c

theorem sumRange_congr (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i, i < n → f i = g i) :
    K1_13_1_1.sumRange n f = K1_13_1_1.sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show K1_13_1_1.sumRange n f + f n = K1_13_1_1.sumRange n g + g n
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem bcN_eq (d j : ℕ) : bandCount d (j : ℤ) 61 16 = bcN d j := by
  unfold bandCount bcN
  apply sumRange_congr
  intro f hf
  have hf' : f ≤ 16 ∧ f ≤ d := by
    have := Nat.lt_succ_iff.mp hf; constructor <;> omega
  have e1 : (((61:ℤ) - 3 * (f:ℤ)) / 2).toNat = (61 - 3*f)/2 := by omega
  rw [e1]
  apply sumRange_congr
  intro c hc
  have hc' : c ≤ d - f ∧ c ≤ (61 - 3*f)/2 := by
    have := Nat.lt_succ_iff.mp hc; constructor <;> omega
  unfold K1_13_1_1.intervalSize bcInner
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  omega

end Fast

end Koala6974.Left2276RankReceipt
