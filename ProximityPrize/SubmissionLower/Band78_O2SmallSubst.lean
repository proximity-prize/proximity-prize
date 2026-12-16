import ProximityPrize.SubmissionLower.Jet88Charge
import ProximityPrize.SubmissionLower.Order2_6978UpperSubst
import ProximityPrize.SubmissionLower.Order2Small6978

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Parametric 4-Bank ExactPeelRankD2 Order-2 Pricing for `69.78` (`A = 179,652`, `[2397, 2619]`)

Provides a single unified parametric Case A theorem (`caseA_zero_card_le_param`) plus
supply/escape theorems for all four Order-2 banks `(56, 77, 21)`, `(60, 82, 23)`,
`(68, 93, 25)`, and `(78, 107, 29)` across any sub-window `[lo, hi] ⊆ [2397, 2619]`,
and general-`a` separant pricing (`separant_zero_card_le_gen`) at `D = 133,499`.
-/

namespace Koala6978.Band78.Order2Small

open Koala6971.Order2
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB
open Koala6978.Order2Upper (clearedSubstGen liftFX3 substEval2_liftFX3 clearedSubstGen_ne_zero
  clearedSubstGen_seedDegree_le evaluate_clearedSubstGen evalJet2 evalJet2_liftFX3
  evalJet2_centerEval2 evaluated2_le_jet2Filt6978Upper)

noncomputable section

open K1 (I K p node)
open K1_14 (L FX Seeds Equation Jet atX liftPoly seedEmbedding jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues SeedPoly nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

/-- The word at the new model height. The old chart fixes height 34143. -/
def word91 {u del} (M : P1.ModelAt 34163 u del) : I → L :=
  fun i => algebraMap K L (M.word i)

/-! ### General-`a` Degree Bound for `P2` and `clearedSubstGen` -/

private theorem eqDX_natDegree_le_s (E : Equation) : (eqDX E).natDegree ≤ E.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
  rw [eqDX_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]

private theorem P2_natDegree_le_gen {G : Jet} {a : ℕ} (ha : 2 ≤ a) (hjet : jetDegree G ≤ a) :
    (P2 G).natDegree ≤ 3 * a - 2 := by
  have hj := (jetDegree_le G a).mp hjet
  have hG0 : (G.coeff 0).natDegree ≤ a :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 0 k hne; omega
  have hG1 : (G.coeff 1).natDegree ≤ a - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 1 k hne; omega
  have hG0' : (G.coeff 0).derivative.natDegree ≤ a - 1 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hG1' : (G.coeff 1).derivative.natDegree ≤ a - 2 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hdG0 : (eqDX (G.coeff 0)).natDegree ≤ a := (eqDX_natDegree_le_s _).trans hG0
  have hdG1 : (eqDX (G.coeff 1)).natDegree ≤ a - 1 := (eqDX_natDegree_le_s _).trans hG1
  unfold P2
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 := Polynomial.natDegree_mul_le (p := G.coeff 1) (q := G.coeff 0)
      have h2 := Polynomial.natDegree_add_le (G.coeff 0).derivative (eqDX (G.coeff 1))
      omega
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have := Polynomial.natDegree_pow_le (p := G.coeff 1) (n := 2)
      omega
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have := Polynomial.natDegree_pow_le (p := G.coeff 0) (n := 2)
    omega

theorem clearedSubstGen_natDegree_le_gen {G : Jet} {a B K : ℕ} {P : Jet2}
    (ha : 2 ≤ a) (hjet : jetDegree G ≤ a)
    (hB : ∀ e ∈ P.support, grade2 e ≤ B)
    (hK : ∀ e ∈ P.support, e 1 + 3 * e 2 ≤ K) :
    (clearedSubstGen G K P).natDegree ≤ (a - 1) * K + B := by
  have hj := (jetDegree_le G a).mp hjet
  have hG0 : (G.coeff 0).natDegree ≤ a :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 0 k hne; omega
  have hG1 : (G.coeff 1).natDegree ≤ a - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 1 k hne; omega
  have h2G1 : (2 * G.coeff 1).natDegree ≤ a - 1 :=
    (Polynomial.natDegree_mul_le).trans (by
      have : (2 : Equation).natDegree = 0 := Polynomial.natDegree_ofNat 2; omega)
  have hm2G0 : (-2 * G.coeff 0).natDegree ≤ a :=
    (Polynomial.natDegree_mul_le).trans (by
      have : (-2 : Equation).natDegree = 0 := by
        rw [Polynomial.natDegree_neg]; exact Polynomial.natDegree_ofNat 2
      omega)
  have hP2 : (4 * P2 G).natDegree ≤ 3 * a - 2 :=
    (Polynomial.natDegree_mul_le).trans (by
      have h4 : (4 : Equation).natDegree = 0 := Polynomial.natDegree_ofNat 4
      have hp := P2_natDegree_le_gen ha hjet; omega)
  unfold clearedSubstGen
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
  dsimp only [Function.comp_apply]
  have hge := hB e he
  have hke := hK e he
  have hd0 : (Polynomial.C (P.coeff e) * (Polynomial.X : Equation) ^ e 0).natDegree ≤ e 0 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hd1 : ((2 * G.coeff 1) ^ (K - e 1 - 3 * e 2)).natDegree ≤ (K - e 1 - 3 * e 2) * (a - 1) :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h2G1)
  have hd2 : ((-2 * G.coeff 0) ^ e 1).natDegree ≤ e 1 * a :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ hm2G0)
  have hd3 : ((4 * P2 G) ^ e 2).natDegree ≤ e 2 * (3 * a - 2) :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ hP2)
  have hm1 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff e) * Polynomial.X ^ e 0)
    (q := (2 * G.coeff 1) ^ (K - e 1 - 3 * e 2))
  have hm2 := Polynomial.natDegree_mul_le
    (p := Polynomial.C (P.coeff e) * Polynomial.X ^ e 0 * (2 * G.coeff 1) ^ (K - e 1 - 3 * e 2))
    (q := (-2 * G.coeff 0) ^ e 1)
  have hm3 := Polynomial.natDegree_mul_le
    (p := Polynomial.C (P.coeff e) * Polynomial.X ^ e 0 * (2 * G.coeff 1) ^ (K - e 1 - 3 * e 2) *
      (-2 * G.coeff 0) ^ e 1)
    (q := (4 * P2 G) ^ e 2)
  dsimp only [grade2] at hge
  have halg : e 0 + (K - e 1 - 3 * e 2) * (a - 1) + e 1 * a + e 2 * (3 * a - 2) =
      (a - 1) * K + (e 0 + e 1 + e 2) := by
    have hsub : K - e 1 - 3 * e 2 + e 1 + 3 * e 2 = K := by omega
    have ha1 : a = (a - 1) + 1 := by omega
    have h3a : 3 * a - 2 = 3 * (a - 1) + 1 := by omega
    nlinarith
  omega

/-! ### Parametric Supply & Escape for the Four Exact-Peel Banks -/

theorem escape_56_param {lo hi U h : ℕ} (hlo0 : 2402 ≤ lo) (hhi0 : hi ≤ 2619)
    (hlo : lo ≤ h) (hhi : h ≤ hi)
    (hsup : ∀ t, lo ≤ t → t ≤ hi →
      3 * t * K1_14.triangle U * 90662 <
        K1_14.triangle U * (8910 * (56 * 179526) + 120362 - 388366 * (131071 - t)) -
          (K1_14.triangle U * (262144 * 148302) + 2 * t * (U + 1) * 19678450))
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 56 * 179526, ∃ Q ∈ complete2 Crt word 56 77 21 U W, substEval2 G (centerEval2 Q) ≠ 0 := by
  have hw : rawWidthCond2 h 77 21 (56 * 179526 - 1) := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 77 * (131071 - 2402) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega)
    (hchar := by change h < 2130706433; omega) (hhi := by omega) Crt word (m := 56) (U := U) hw
  have hvol := rawSlotVolume2_eq hw
  rw [Koala6978.Order2Small.sumSlots2_77_21, Koala6978.Order2Small.sumOrd2_77_21,
    Koala6978.Order2Small.sumDeg2_77_21] at hvol
  unfold rawVolume2 at hge
  have hvol' : rawSlotVolume2 h 77 21 (56 * 179526 - 1) =
      8910 * (56 * 179526) + 120362 - 388366 * (131071 - h) := by omega
  rw [peelLB_56_77_21, Koala6978.Order2Small.poleMoment2_77_21, hvol'] at hge
  have hcardI : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  rw [hcardI, show 56 * 179526 - 1 + 1 = 56 * 179526 from rfl] at hge
  have hlt : 3 * h * K1_14.triangle U * sumJetBC2 77 21 <
      ∑ k ∈ Finset.range (56 * 179526), Module.finrank FX (evaluated2 Crt word 56 77 21 U k) := by
    rw [Koala6978.Order2Small.sumJetBC2_77_21]
    have hs := hsup h hlo hhi
    omega
  exact Koala6978.Order2Small.escape_of_supply_gt_avoid2
    (by change 21 < 2130706433; decide) (by omega) Crt word hlt G hJ

theorem escape_60_param {lo hi U h : ℕ} (hlo0 : 2402 ≤ lo) (hhi0 : hi ≤ 2619)
    (hlo : lo ≤ h) (hhi : h ≤ hi)
    (hsup : ∀ t, lo ≤ t → t ≤ hi →
      3 * t * K1_14.triangle U * 124228 <
        K1_14.triangle U * (11154 * (60 * 179526) + 165126 - 519428 * (131071 - t)) -
          (K1_14.triangle U * (262144 * 199368) + 2 * t * (U + 1) * 27987102))
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 60 * 179526, ∃ Q ∈ complete2 Crt word 60 82 23 U W, substEval2 G (centerEval2 Q) ≠ 0 := by
  have hw : rawWidthCond2 h 82 23 (60 * 179526 - 1) := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 82 * (131071 - 2402) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega)
    (hchar := by change h < 2130706433; omega) (hhi := by omega) Crt word (m := 60) (U := U) hw
  have hvol := rawSlotVolume2_eq hw
  rw [Koala6978.Order2Small.sumSlots2_82_23, Koala6978.Order2Small.sumOrd2_82_23,
    Koala6978.Order2Small.sumDeg2_82_23] at hvol
  unfold rawVolume2 at hge
  have hvol' : rawSlotVolume2 h 82 23 (60 * 179526 - 1) =
      11154 * (60 * 179526) + 165126 - 519428 * (131071 - h) := by omega
  rw [peelLB_60_82_23, Koala6978.Order2Small.poleMoment2_82_23, hvol'] at hge
  have hcardI : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  rw [hcardI, show 60 * 179526 - 1 + 1 = 60 * 179526 from rfl] at hge
  have hlt : 3 * h * K1_14.triangle U * sumJetBC2 82 23 <
      ∑ k ∈ Finset.range (60 * 179526), Module.finrank FX (evaluated2 Crt word 60 82 23 U k) := by
    rw [Koala6978.Order2Small.sumJetBC2_82_23]
    have hs := hsup h hlo hhi
    omega
  exact Koala6978.Order2Small.escape_of_supply_gt_avoid2
    (by change 23 < 2130706433; decide) (by omega) Crt word hlt G hJ

theorem escape_68_param {lo hi U h : ℕ} (hlo0 : 2402 ≤ lo) (hhi0 : hi ≤ 2619)
    (hlo : lo ≤ h) (hhi : h ≤ hi)
    (hsup : ∀ t, lo ≤ t → t ≤ hi →
      3 * t * K1_14.triangle U * 179907 <
        K1_14.triangle U * (14833 * (68 * 179526) + 239239 - 779688 * (131071 - t)) -
          (K1_14.triangle U * (262144 * 301847) + 2 * t * (U + 1) * 47679996))
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 68 * 179526, ∃ Q ∈ complete2 Crt word 68 93 25 U W, substEval2 G (centerEval2 Q) ≠ 0 := by
  have hw : rawWidthCond2 h 93 25 (68 * 179526 - 1) := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 93 * (131071 - 2402) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega)
    (hchar := by change h < 2130706433; omega) (hhi := by omega) Crt word (m := 68) (U := U) hw
  have hvol := rawSlotVolume2_eq hw
  rw [Koala6978.Order2Small.sumSlots2_93_25, Koala6978.Order2Small.sumOrd2_93_25,
    Koala6978.Order2Small.sumDeg2_93_25] at hvol
  unfold rawVolume2 at hge
  have hvol' : rawSlotVolume2 h 93 25 (68 * 179526 - 1) =
      14833 * (68 * 179526) + 239239 - 779688 * (131071 - h) := by omega
  rw [peelLB_68_93_25, Koala6978.Order2Small.poleMoment2_93_25, hvol'] at hge
  have hcardI : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  rw [hcardI, show 68 * 179526 - 1 + 1 = 68 * 179526 from rfl] at hge
  have hlt : 3 * h * K1_14.triangle U * sumJetBC2 93 25 <
      ∑ k ∈ Finset.range (68 * 179526), Module.finrank FX (evaluated2 Crt word 68 93 25 U k) := by
    rw [Koala6978.Order2Small.sumJetBC2_93_25]
    have hs := hsup h hlo hhi
    omega
  exact Koala6978.Order2Small.escape_of_supply_gt_avoid2
    (by change 25 < 2130706433; decide) (by omega) Crt word hlt G hJ

theorem escape_78_param {lo hi U h : ℕ} (hlo0 : 2402 ≤ lo) (hhi0 : hi ≤ 2619)
    (hlo : lo ≤ h) (hhi : h ≤ hi)
    (hsup : ∀ t, lo ≤ t → t ≤ hi →
      3 * t * K1_14.triangle U * 315800 <
        K1_14.triangle U * (22440 * (78 * 179526) + 420520 - 1358440 * (131071 - t)) -
          (K1_14.triangle U * (262144 * 520200) + 2 * t * (U + 1) * 95474200))
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 78 * 179526, ∃ Q ∈ complete2 Crt word 78 107 29 U W, substEval2 G (centerEval2 Q) ≠ 0 := by
  have hw : rawWidthCond2 h 107 29 (78 * 179526 - 1) := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 107 * (131071 - 2402) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega)
    (hchar := by change h < 2130706433; omega) (hhi := by omega) Crt word (m := 78) (U := U) hw
  have hvol := rawSlotVolume2_eq hw
  rw [Koala6978.Order2Small.sumSlots2_107_29, Koala6978.Order2Small.sumOrd2_107_29,
    Koala6978.Order2Small.sumDeg2_107_29] at hvol
  unfold rawVolume2 at hge
  have hvol' : rawSlotVolume2 h 107 29 (78 * 179526 - 1) =
      22440 * (78 * 179526) + 420520 - 1358440 * (131071 - h) := by omega
  rw [peelLB_78_107_29, Koala6978.Order2Small.poleMoment2_107_29, hvol'] at hge
  have hcardI : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  rw [hcardI, show 78 * 179526 - 1 + 1 = 78 * 179526 from rfl] at hge
  have hlt : 3 * h * K1_14.triangle U * sumJetBC2 107 29 <
      ∑ k ∈ Finset.range (78 * 179526), Module.finrank FX (evaluated2 Crt word 78 107 29 U k) := by
    rw [Koala6978.Order2Small.sumJetBC2_107_29]
    have hs := hsup h hlo hhi
    omega
  exact Koala6978.Order2Small.escape_of_supply_gt_avoid2
    (by change 29 < 2130706433; decide) (by omega) Crt word hlt G hJ

/-! ### Universal Parametric Case A Bound (`caseA_zero_card_le_param`) -/

theorem caseA_zero_card_le_param {m B J U hi : ℕ}
    (hhi_max : hi ≤ 2619)
    {u del} {M : P1.ModelAt 34163 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179526 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hhi : M.overhead.toNat ≤ hi)
    (hnoPole : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (hres : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs55 : s ≤ 55)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hesc : ∃ W < m * 179526,
      ∃ Q ∈ complete2 Crt (word91 M) m B J U W,
        substEval2 G (centerEval2 Q) ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (T.card : ℚ) ≤ (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      ((((B + (J + J / 2) * (a - 1)) * s ^ 2 +
          2 * (U + (J + J / 2) * s) * (a - 1) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) (131071 + hi) 179526 ^ 2 := by
  let word : I → L := word91 M
  obtain ⟨W, hW_lt, Q, hQ_mem, hQ_esc⟩ := hesc
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := centerEval2 Q
  have hP_eval : P ∈ evaluated2 Crt word m B J U W :=
    Submodule.subset_span ⟨Q, hQ_mem, rfl⟩
  have hP_filt := evaluated2_le_jet2Filt6978Upper Crt word hP_eval
  let Kdeg := J + J / 2
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ B ∧ e 1 + 3 * e 2 ≤ Kdeg ∧
      (P.coeff e).totalDegree ≤ U := by
    intro e he
    have hcoeff_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have ⟨u0, hu0⟩ : ∃ u0, (P.coeff e).coeff u0 ≠ 0 := by
      by_contra! h0; apply hcoeff_ne; apply MvPolynomial.ext; intro u; simpa using h0 u
    have hf0 := hP_filt e u0 hu0
    have hord : e 1 + 3 * e 2 ≤ Kdeg := by
      have := hf0.2.1; unfold jetOrder2 at this; dsimp only [Kdeg]; omega
    have htd : (P.coeff e).totalDegree ≤ U := by
      apply Finset.sup_le; intro u hu
      have hfu := hP_filt e u (MvPolynomial.mem_support_iff.mp hu)
      exact hfu.2.2.1
    exact ⟨hf0.1, hord, htd⟩
  let H : Equation := clearedSubstGen G Kdeg P
  have hH_ne : H ≠ 0 :=
    clearedSubstGen_ne_zero G Kdeg P hG1 (fun e he => (hP_supp e he).2.1) hQ_esc
  have hH_deg : H.natDegree ≤ B + Kdeg * (a - 1) := by
    have := clearedSubstGen_natDegree_le_gen ha2 (le_of_eq hjet)
      (fun e he => (hP_supp e he).1) (fun e he => (hP_supp e he).2.1)
    dsimp only [H]
    linarith
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ U + Kdeg * s :=
    clearedSubstGen_seedDegree_le hseed (fun e he => (hP_supp e he).2.2)
      (fun e he => (hP_supp e he).2.1)
  have hH_on : ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
    intro γ hγ
    rw [evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hγ) Kdeg P
      (fun e he => (hP_supp e he).2.1), evalJet2_centerEval2]
    have hmark := F.mark γ (sub hγ)
    have hdeg_L : (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat := by
      have h1 : (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat := by
        rcases hmark.scalar_degree with h0 | hle
        · simp [h0]
        · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
          omega
      exact Polynomial.natDegree_map_le.trans h1
    have hhits_L : ∀ k ∈ hmark.bad.support,
        (liftPoly (F.scalar γ)).eval (nodeL k) = word k := by
      intro k hk
      dsimp only [liftPoly, nodeL, word, word91]
      rw [Polynomial.eval_map_apply, hmark.scalar_hits k hk]
    have hev0 : evalAt2 Q (M.label γ) (F.scalar γ) = 0 :=
      contact_vanish2 Crt word hnoPole
        (M.label γ) (F.scalar γ) (hres γ hγ) hdeg_L hmark.bad.support hmark.bad.agreement
        hhits_L (by omega) hQ_mem
    rw [hev0, map_zero, mul_zero]
  obtain ⟨row, N, gp, hN_eq, hdeg_eq⟩ := HelperGraph.of_prime hprime hslope
  have hgd : row.graphDegree = a := hdeg_eq.trans hjet
  have hphys : (131071 : ℤ) + M.overhead ≤ ((131071 + hi : ℕ) : ℤ) := by omega
  have hposI : 179526 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs55) (by decide)
  have hprice := NativeSurfaceCount.price_equation F sub hH_ne N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) hH_seed hsmall_s
    hphys (by omega) (by omega) hposI (by change 131071 + hi < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    hH_on
  rw [hgd] at hprice
  refine hprice.trans ?_
  have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) (131071 + hi) 179526 ^ 2 := sq_nonneg _
  have hcoef : ((H.natDegree * s ^ 2 + 2 * (U + Kdeg * s) * (a - 1) * s : ℕ) : ℚ) ≤
      (((B + Kdeg * (a - 1)) * s ^ 2 + 2 * (U + Kdeg * s) * (a - 1) * s : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH_deg) _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hRnn)

theorem caseA_zero_card_le_88 {m B J U hi : ℕ}
    (hhi_max : hi ≤ 2619)
    {u del} {M : P1.ModelAt 34163 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179526 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hhi : M.overhead.toNat ≤ hi)
    (hnoPole : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (hres : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs55 : s ≤ 55)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hesc : ∃ W < m * 179526,
      ∃ Q ∈ complete2 Crt (word91 M) m B J U W,
        substEval2 G (centerEval2 Q) ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (T.card : ℚ) ≤ (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      (((Jet88.rate (a-1) s (B+(J+J/2)*(a-1)) (U+(J+J/2)*s) : ℕ) : ℚ)) *
        Jet88.price (Fintype.card I) (131071 + hi) 179526 ^ 2 := by
  let word : I → L := word91 M
  obtain ⟨W, hW_lt, Q, hQ_mem, hQ_esc⟩ := hesc
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := centerEval2 Q
  have hP_eval : P ∈ evaluated2 Crt word m B J U W :=
    Submodule.subset_span ⟨Q, hQ_mem, rfl⟩
  have hP_filt := evaluated2_le_jet2Filt6978Upper Crt word hP_eval
  let Kdeg := J + J / 2
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ B ∧ e 1 + 3 * e 2 ≤ Kdeg ∧
      (P.coeff e).totalDegree ≤ U := by
    intro e he
    have hcoeff_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have ⟨u0, hu0⟩ : ∃ u0, (P.coeff e).coeff u0 ≠ 0 := by
      by_contra! h0; apply hcoeff_ne; apply MvPolynomial.ext; intro u; simpa using h0 u
    have hf0 := hP_filt e u0 hu0
    have hord : e 1 + 3 * e 2 ≤ Kdeg := by
      have := hf0.2.1; unfold jetOrder2 at this; dsimp only [Kdeg]; omega
    have htd : (P.coeff e).totalDegree ≤ U := by
      apply Finset.sup_le; intro u hu
      have hfu := hP_filt e u (MvPolynomial.mem_support_iff.mp hu)
      exact hfu.2.2.1
    exact ⟨hf0.1, hord, htd⟩
  let H : Equation := clearedSubstGen G Kdeg P
  have hH_ne : H ≠ 0 :=
    clearedSubstGen_ne_zero G Kdeg P hG1 (fun e he => (hP_supp e he).2.1) hQ_esc
  have hH_deg : H.natDegree ≤ B + Kdeg * (a - 1) := by
    have := clearedSubstGen_natDegree_le_gen ha2 (le_of_eq hjet)
      (fun e he => (hP_supp e he).1) (fun e he => (hP_supp e he).2.1)
    dsimp only [H]
    linarith
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ U + Kdeg * s :=
    clearedSubstGen_seedDegree_le hseed (fun e he => (hP_supp e he).2.2)
      (fun e he => (hP_supp e he).2.1)
  have hH_on : ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
    intro γ hγ
    rw [evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hγ) Kdeg P
      (fun e he => (hP_supp e he).2.1), evalJet2_centerEval2]
    have hmark := F.mark γ (sub hγ)
    have hdeg_L : (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat := by
      have h1 : (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat := by
        rcases hmark.scalar_degree with h0 | hle
        · simp [h0]
        · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
          omega
      exact Polynomial.natDegree_map_le.trans h1
    have hhits_L : ∀ k ∈ hmark.bad.support,
        (liftPoly (F.scalar γ)).eval (nodeL k) = word k := by
      intro k hk
      dsimp only [liftPoly, nodeL, word, word91]
      rw [Polynomial.eval_map_apply, hmark.scalar_hits k hk]
    have hev0 : evalAt2 Q (M.label γ) (F.scalar γ) = 0 :=
      contact_vanish2 Crt word hnoPole
        (M.label γ) (F.scalar γ) (hres γ hγ) hdeg_L hmark.bad.support hmark.bad.agreement
        hhits_L (by omega) hQ_mem
    rw [hev0, map_zero, mul_zero]
  obtain ⟨row, N, gp, hN_eq, hdeg_eq⟩ := HelperGraph.of_prime hprime hslope
  have hgd : row.graphDegree = a := hdeg_eq.trans hjet
  have hphys : (131071 : ℤ) + M.overhead ≤ ((131071 + hi : ℕ) : ℤ) := by omega
  have hposI : 179526 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs55) (by decide)
  have hprice := Jet88.price_equation F sub hH_ne N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) hH_seed hsmall_s
    hphys (by omega) (by omega) hposI (by change 131071 + hi < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    hH_on
  rw [hgd] at hprice
  refine hprice.trans ?_
  have hRnn : (0 : ℚ) ≤ Jet88.price (Fintype.card I) (131071 + hi) 179526 ^ 2 := sq_nonneg _
  have hcoef : (Jet88.rate (a-1) s H.natDegree (U+Kdeg*s):ℚ) ≤
      (Jet88.rate (a-1) s (B+Kdeg*(a-1)) (U+Kdeg*s):ℚ) := by
    rw [Nat.cast_le]
    unfold Jet88.rate
    gcongr
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hRnn)

/-! ### General-`a` Separant Pricing at `D = 133,499` (`hi ≤ 2619`) -/

theorem separant_zero_card_le_gen {u del} {M : P1.ModelAt 34163 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179526 M Γ) (sub : T ⊆ Γ)
    (hhi : M.overhead.toNat ≤ 2619)
    {G : Jet} {a s D d2 : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs55 : s ≤ 55)
    (hKpos : 0 < D + 2 * d2)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (S₀ : MvPolynomial (Fin 3) FX) (hS_tot : S₀.totalDegree ≤ D) (hS_d2 : S₀.degreeOf 2 ≤ d2)
    (hS_ne : evalQ0 G S₀ ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0)
    (hsep : ∀ γ ∈ T,
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0 ∨
      MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
        atX (hasse2 (F.scalar γ))] S₀ = 0) :
    (T.card : ℚ) ≤ (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      (((((a - 1) * (D + 2 * d2) + D) * s ^ 2 + 2 * ((D + 2 * d2) * s) * (a - 1) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133690 179526 ^ 2 := by
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := liftFX3 S₀
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ D ∧ e 1 + 3 * e 2 ≤ D + 2 * d2 ∧
      (P.coeff e).totalDegree ≤ 0 := by
    intro e he
    have heS : e ∈ S₀.support := by
      by_contra hnot
      exact MvPolynomial.mem_support_iff.mp he (by
        dsimp only [P, liftFX3]
        rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
    have htot : e 0 + e 1 + e 2 ≤ D := by
      have := (MvPolynomial.le_totalDegree heS).trans hS_tot
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this; exact this
    have hd2 : e 2 ≤ d2 := by
      have := (Finset.le_sup (f := fun d : Fin 3 →₀ ℕ => d 2) heS).trans_eq
        (MvPolynomial.degreeOf_eq_sup 2 S₀).symm
      exact this.trans hS_d2
    refine ⟨htot, by omega, ?_⟩
    dsimp only [P, liftFX3]; rw [MvPolynomial.coeff_map, MvPolynomial.totalDegree_C]
  let Kdeg := D + 2 * d2
  let H : Equation := clearedSubstGen G Kdeg P
  have hH_ne : H ≠ 0 := clearedSubstGen_ne_zero G Kdeg P hG1
    (fun e he => (hP_supp e he).2.1) (by rw [substEval2_liftFX3]; exact hS_ne)
  have hH_deg : H.natDegree ≤ (a - 1) * Kdeg + D :=
    clearedSubstGen_natDegree_le_gen ha2 (le_of_eq hjet)
      (fun e he => (hP_supp e he).1) (fun e he => (hP_supp e he).2.1)
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ Kdeg * s := fun i => by
    simpa [zero_add] using clearedSubstGen_seedDegree_le hseed
      (fun e he => (hP_supp e he).2.2) (fun e he => (hP_supp e he).2.1) i
  have hH_on : ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
    intro γ hγ
    rw [evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hγ) Kdeg P
      (fun e he => (hP_supp e he).2.1), evalJet2_liftFX3]
    rcases hsep γ hγ with h1 | h2
    · rw [h1, mul_zero, zero_pow (by omega), zero_mul]
    · rw [h2, mul_zero]
  obtain ⟨row, N, gp, hN_eq, hdeg_eq⟩ := HelperGraph.of_prime hprime hslope
  have hgd : row.graphDegree = a := hdeg_eq.trans hjet
  have hphys : (131071 : ℤ) + M.overhead ≤ (133690 : ℕ) := by omega
  have hposI : 179526 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs55) (by decide)
  have hprice := NativeSurfaceCount.price_equation F sub hH_ne N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) hH_seed hsmall_s
    hphys (by omega) (by omega) hposI (by change 133690 < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    hH_on
  rw [hgd] at hprice
  refine hprice.trans ?_
  have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133690 179526 ^ 2 := sq_nonneg _
  have hcoef : ((H.natDegree * s ^ 2 + 2 * (Kdeg * s) * (a - 1) * s : ℕ) : ℚ) ≤
      ((((a - 1) * Kdeg + D) * s ^ 2 + 2 * (Kdeg * s) * (a - 1) * s : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH_deg) _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hRnn)

/-- The cleared separant gives the auxiliary equation on its zero set,
including marks where the slope denominator vanishes. -/
theorem separant_equation6990 {u del} {M : P1.ModelAt 34163 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179526 M Γ)
    {G : Jet} {a s D d2 : ℕ} (ha2 : 2 ≤ a)
    (hKpos : 0 < D + 2 * d2)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G ≤ a)
    (hseed : seedDegree G ≤ s)
    (S₀ : MvPolynomial (Fin 3) FX) (hS_tot : S₀.totalDegree ≤ D) (hS_d2 : S₀.degreeOf 2 ≤ d2)
    (hS_ne : evalQ0 G S₀ ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0)
    (hsep : ∀ γ ∈ T,
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0 ∨
      MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
        atX (hasse2 (F.scalar γ))] S₀ = 0) :
    ∃ H : Equation, H ≠ 0 ∧ H.natDegree ≤ (a - 1) * (D + 2 * d2) + D ∧
      (∀ i, (H.coeff i).totalDegree ≤ (D + 2 * d2) * s) ∧
      ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := liftFX3 S₀
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ D ∧ e 1 + 3 * e 2 ≤ D + 2 * d2 ∧
      (P.coeff e).totalDegree ≤ 0 := by
    intro e he
    have heS : e ∈ S₀.support := by
      by_contra hnot
      exact MvPolynomial.mem_support_iff.mp he (by
        dsimp only [P, liftFX3]
        rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
    have htot : e 0 + e 1 + e 2 ≤ D := by
      have := (MvPolynomial.le_totalDegree heS).trans hS_tot
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this; exact this
    have hd2 : e 2 ≤ d2 := by
      have := (Finset.le_sup (f := fun d : Fin 3 →₀ ℕ => d 2) heS).trans_eq
        (MvPolynomial.degreeOf_eq_sup 2 S₀).symm
      exact this.trans hS_d2
    refine ⟨htot, by omega, ?_⟩
    dsimp only [P, liftFX3]; rw [MvPolynomial.coeff_map, MvPolynomial.totalDegree_C]
  let Kdeg := D + 2 * d2
  let H : Equation := clearedSubstGen G Kdeg P
  have hH_ne : H ≠ 0 := clearedSubstGen_ne_zero G Kdeg P hG1
    (fun e he => (hP_supp e he).2.1) (by rw [substEval2_liftFX3]; exact hS_ne)
  have hH_deg : H.natDegree ≤ (a - 1) * Kdeg + D :=
    clearedSubstGen_natDegree_le_gen ha2 (hjet)
      (fun e he => (hP_supp e he).1) (fun e he => (hP_supp e he).2.1)
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ Kdeg * s := fun i => by
    simpa [zero_add] using clearedSubstGen_seedDegree_le hseed
      (fun e he => (hP_supp e he).2.2) (fun e he => (hP_supp e he).2.1) i
  have hH_on : ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
    intro γ hγ
    rw [evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hγ) Kdeg P
      (fun e he => (hP_supp e he).2.1), evalJet2_liftFX3]
    rcases hsep γ hγ with h1 | h2
    · rw [h1, mul_zero, zero_pow (by omega), zero_mul]
    · rw [h2, mul_zero]
  exact ⟨H,hH_ne,hH_deg,hH_seed,hH_on⟩


end

end Koala6978.Band78.Order2Small
