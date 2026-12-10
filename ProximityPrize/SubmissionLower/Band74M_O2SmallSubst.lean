import ProximityPrize.SubmissionLower.Band74M_O2Subst
import ProximityPrize.SubmissionLower.Order2Small6974

namespace Band74M

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Compact ExactPeelRankD2 Order-2 69.74 Bank (m = 60, B = 82, J = 23, U = 1036) on [2277, 2290]
Wired directly to `Koala6974.Order2Small.escape_of_jacDet_ne_zero_60_6974`.
-/

namespace Koala6974.Band74M.Order2Small

open Koala6971.Order2
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB
open Koala6974.Band74M.Order2 (clearedSubstGen liftFX3 substEval2_liftFX3 clearedSubstGen_ne_zero
  clearedSubstGen_seedDegree_le evaluate_clearedSubstGen evalJet2 evalJet2_liftFX3
  evalJet2_centerEval2 evaluated2_le_jet2Filt6974)

noncomputable section

open K1 (I K p node)
open K1_14 (L FX Seeds Equation Jet atX liftPoly seedEmbedding jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues SeedPoly nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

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


/-- Bank `(60, 82, 23, U = 1036)` supply > avoidance across `2277 <= h <= 2290` (`W = 10,781,459`). -/
theorem supply_gt_avoid2_60_6974M {h : ℕ} (hlo : 2277 ≤ h) (hhi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) :
    3 * h * K1_14.triangle 1036 * sumJetBC2 82 23 <
      ∑ k ∈ Finset.range 10781460, Module.finrank FX (evaluated2 Crt word 60 82 23 1036 k) := by
  have hw : rawWidthCond2 h 82 23 10781459 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 82 * (131071 - 2277) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega)
    (hchar := by change h < 2130706433; omega) (hhi := by omega) Crt word (m := 60) (U := 1036) hw
  have hvol := rawSlotVolume2_eq hw
  rw [Koala6974.Order2Small.sumSlots2_82_23, Koala6974.Order2Small.sumOrd2_82_23,
    Koala6974.Order2Small.sumDeg2_82_23] at hvol
  unfold rawVolume2 at hge
  rw [peelLB_60_82_23, Koala6974.Order2Small.poleMoment2_82_23] at hge
  rw [Koala6974.Order2Small.sumJetBC2_82_23]
  have hcardI : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  have htri : K1_14.triangle 1036 = 538203 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (10781459 + 1 : ℕ) = 10781460 from rfl] at hge
  rw [htri] at hge ⊢
  omega

theorem escape_60_6974M {h : ℕ} (hlo : 2277 ≤ h) (hhi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 10781460, ∃ Q ∈ complete2 Crt word 60 82 23 1036 W, substEval2 G (centerEval2 Q) ≠ 0 :=
  Koala6974.Order2Small.escape_of_supply_gt_avoid2 (by change 23 < 2130706433; decide) (by omega)
    Crt word (supply_gt_avoid2_60_6974M hlo hhi Crt word) G hJ

/-- Bank `(78, 107, 29, U = 840)` supply > avoidance across `2277 <= h <= 2290` (`W = 14,015,897`). -/
theorem supply_gt_avoid2_78_6974M {h : ℕ} (hlo : 2277 ≤ h) (hhi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) :
    3 * h * K1_14.triangle 840 * sumJetBC2 107 29 <
      ∑ k ∈ Finset.range 14015898, Module.finrank FX (evaluated2 Crt word 78 107 29 840 k) := by
  have hw : rawWidthCond2 h 107 29 14015897 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 107 * (131071 - 2277) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega)
    (hchar := by change h < 2130706433; omega) (hhi := by omega) Crt word (m := 78) (U := 840) hw
  have hvol := rawSlotVolume2_eq hw
  rw [Koala6974.Order2Small.sumSlots2_107_29, Koala6974.Order2Small.sumOrd2_107_29,
    Koala6974.Order2Small.sumDeg2_107_29] at hvol
  unfold rawVolume2 at hge
  rw [peelLB_78_107_29, Koala6974.Order2Small.poleMoment2_107_29] at hge
  rw [Koala6974.Order2Small.sumJetBC2_107_29]
  have hcardI : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  have htri : K1_14.triangle 840 = 354061 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (14015897 + 1 : ℕ) = 14015898 from rfl] at hge
  rw [htri] at hge ⊢
  omega

theorem escape_78_6974M {h : ℕ} (hlo : 2277 ≤ h) (hhi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 14015898, ∃ Q ∈ complete2 Crt word 78 107 29 840 W, substEval2 G (centerEval2 Q) ≠ 0 :=
  Koala6974.Order2Small.escape_of_supply_gt_avoid2 (by change 29 < 2130706433; decide) (by omega)
    Crt word (supply_gt_avoid2_78_6974M hlo hhi Crt word) G hJ

/-- **GENERAL-`a` CASE A BOUND FOR `(78, 107, 29, 1583)` ON `[2277, 2290]` (`d = 133361`):**
For ANY `2 ≤ a ≤ 7`, `1 ≤ s ≤ 35`, `jetDegree G = a`, `seedDegree G ≤ s`, `jacDet G ≠ 0`:
```
T.card ≤ (2*a - 1) * (p + 1) * s
       + ((82 + 34 * (a - 1)) * s^2 + 2 * (1036 + 34 * s) * (a - 1) * s) * R^2
```
where `R = MarkedAdaptive.price 262144 133361 179691`. -/
theorem caseA_zero_card_le_60 {u del} {M : P1.ModelAt 33833 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179691 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2277 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2290)
    (hnoPole : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (hres : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs30 : s ≤ 55)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s) (hJ : jacDet G ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (T.card : ℚ) ≤ (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      ((((82 + 34 * (a - 1)) * s ^ 2 + 2 * (1036 + 34 * s) * (a - 1) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133361 179691 ^ 2 := by
  let word : I → L := Lower6960.Far6969RescueGeometry.word M
  obtain ⟨W, hW_lt, Q, hQ_mem, hQ_esc⟩ :=
    escape_60_6974M hlo hhi Crt word G hJ
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := centerEval2 Q
  have hP_eval : P ∈ evaluated2 Crt word 60 82 23 1036 W :=
    Submodule.subset_span ⟨Q, hQ_mem, rfl⟩
  have hP_filt := evaluated2_le_jet2Filt6974 Crt word hP_eval
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ 82 ∧ e 1 + 3 * e 2 ≤ 34 ∧
      (P.coeff e).totalDegree ≤ 1036 := by
    intro e he
    have hcoeff_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have ⟨u0, hu0⟩ : ∃ u0, (P.coeff e).coeff u0 ≠ 0 := by
      by_contra! h0; apply hcoeff_ne; apply MvPolynomial.ext; intro u; simpa using h0 u
    have hf0 := hP_filt e u0 hu0
    have hord : e 1 + 3 * e 2 ≤ 34 := by
      have := hf0.2.1; unfold jetOrder2 at this; omega
    have htd : (P.coeff e).totalDegree ≤ 1036 := by
      apply Finset.sup_le; intro u hu
      have hfu := hP_filt e u (MvPolynomial.mem_support_iff.mp hu)
      exact hfu.2.2.1
    exact ⟨hf0.1, hord, htd⟩
  let H : Equation := clearedSubstGen G 34 P
  have hH_ne : H ≠ 0 :=
    clearedSubstGen_ne_zero G 34 P hG1 (fun e he => (hP_supp e he).2.1) hQ_esc
  have hH_deg : H.natDegree ≤ 82 + 34 * (a - 1) := by
    have := clearedSubstGen_natDegree_le_gen (by omega) (le_of_eq hjet)
      (fun e he => (hP_supp e he).1) (fun e he => (hP_supp e he).2.1)
    dsimp only [H]
    linarith
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ 1036 + 34 * s :=
    clearedSubstGen_seedDegree_le hseed (fun e he => (hP_supp e he).2.2)
      (fun e he => (hP_supp e he).2.1)
  have hH_on : ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
    intro γ hγ
    rw [evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hγ) 34 P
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
        (liftPoly (F.scalar γ)).eval (nodeL k) = Lower6960.Far6969RescueGeometry.word M k := by
      intro k hk
      dsimp only [liftPoly, nodeL, Lower6960.Far6969RescueGeometry.word]
      rw [Polynomial.eval_map_apply, hmark.scalar_hits k hk]
    have hev0 : evalAt2 Q (M.label γ) (F.scalar γ) = 0 :=
      contact_vanish2 Crt (Lower6960.Far6969RescueGeometry.word M) hnoPole
        (M.label γ) (F.scalar γ) (hres γ hγ) hdeg_L hmark.bad.support hmark.bad.agreement
        hhits_L (by omega) hQ_mem
    rw [hev0, map_zero, mul_zero]
  obtain ⟨row, N, gp, hN_eq, hdeg_eq⟩ := HelperGraph.of_prime hprime hslope
  have hgd : row.graphDegree = a := hdeg_eq.trans hjet
  have hphys : (131071 : ℤ) + M.overhead ≤ (133361 : ℕ) := by omega
  have hposI : 179691 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs30) (by decide)
  have hprice := NativeSurfaceCount.price_equation F sub hH_ne N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) hH_seed hsmall_s
    hphys (by omega) (by omega) hposI (by change 133361 < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    hH_on
  rw [hgd] at hprice
  refine hprice.trans ?_
  have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133361 179691 ^ 2 := sq_nonneg _
  have hcoef : ((H.natDegree * s ^ 2 + 2 * (1036 + 34 * s) * (a - 1) * s : ℕ) : ℚ) ≤
      (((82 + 34 * (a - 1)) * s ^ 2 + 2 * (1036 + 34 * s) * (a - 1) * s : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH_deg) _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hRnn)


theorem caseA_zero_card_le_78 {u del} {M : P1.ModelAt 33833 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179691 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2277 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2290)
    (hnoPole : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (hres : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs30 : s ≤ 55)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s) (hJ : jacDet G ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (T.card : ℚ) ≤ (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      ((((107 + 43 * (a - 1)) * s ^ 2 + 2 * (840 + 43 * s) * (a - 1) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133361 179691 ^ 2 := by
  let word : I → L := Lower6960.Far6969RescueGeometry.word M
  obtain ⟨W, hW_lt, Q, hQ_mem, hQ_esc⟩ :=
    escape_78_6974M hlo hhi Crt word G hJ
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := centerEval2 Q
  have hP_eval : P ∈ evaluated2 Crt word 78 107 29 840 W :=
    Submodule.subset_span ⟨Q, hQ_mem, rfl⟩
  have hP_filt := evaluated2_le_jet2Filt6974 Crt word hP_eval
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ 107 ∧ e 1 + 3 * e 2 ≤ 43 ∧
      (P.coeff e).totalDegree ≤ 840 := by
    intro e he
    have hcoeff_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have ⟨u0, hu0⟩ : ∃ u0, (P.coeff e).coeff u0 ≠ 0 := by
      by_contra! h0; apply hcoeff_ne; apply MvPolynomial.ext; intro u; simpa using h0 u
    have hf0 := hP_filt e u0 hu0
    have hord : e 1 + 3 * e 2 ≤ 43 := by
      have := hf0.2.1; unfold jetOrder2 at this; omega
    have htd : (P.coeff e).totalDegree ≤ 840 := by
      apply Finset.sup_le; intro u hu
      have hfu := hP_filt e u (MvPolynomial.mem_support_iff.mp hu)
      exact hfu.2.2.1
    exact ⟨hf0.1, hord, htd⟩
  let H : Equation := clearedSubstGen G 43 P
  have hH_ne : H ≠ 0 :=
    clearedSubstGen_ne_zero G 43 P hG1 (fun e he => (hP_supp e he).2.1) hQ_esc
  have hH_deg : H.natDegree ≤ 107 + 43 * (a - 1) := by
    have := clearedSubstGen_natDegree_le_gen (by omega) (le_of_eq hjet)
      (fun e he => (hP_supp e he).1) (fun e he => (hP_supp e he).2.1)
    dsimp only [H]
    linarith
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ 840 + 43 * s :=
    clearedSubstGen_seedDegree_le hseed (fun e he => (hP_supp e he).2.2)
      (fun e he => (hP_supp e he).2.1)
  have hH_on : ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
    intro γ hγ
    rw [evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hγ) 43 P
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
        (liftPoly (F.scalar γ)).eval (nodeL k) = Lower6960.Far6969RescueGeometry.word M k := by
      intro k hk
      dsimp only [liftPoly, nodeL, Lower6960.Far6969RescueGeometry.word]
      rw [Polynomial.eval_map_apply, hmark.scalar_hits k hk]
    have hev0 : evalAt2 Q (M.label γ) (F.scalar γ) = 0 :=
      contact_vanish2 Crt (Lower6960.Far6969RescueGeometry.word M) hnoPole
        (M.label γ) (F.scalar γ) (hres γ hγ) hdeg_L hmark.bad.support hmark.bad.agreement
        hhits_L (by omega) hQ_mem
    rw [hev0, map_zero, mul_zero]
  obtain ⟨row, N, gp, hN_eq, hdeg_eq⟩ := HelperGraph.of_prime hprime hslope
  have hgd : row.graphDegree = a := hdeg_eq.trans hjet
  have hphys : (131071 : ℤ) + M.overhead ≤ (133361 : ℕ) := by omega
  have hposI : 179691 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs30) (by decide)
  have hprice := NativeSurfaceCount.price_equation F sub hH_ne N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) hH_seed hsmall_s
    hphys (by omega) (by omega) hposI (by change 133361 < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    hH_on
  rw [hgd] at hprice
  refine hprice.trans ?_
  have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133361 179691 ^ 2 := sq_nonneg _
  have hcoef : ((H.natDegree * s ^ 2 + 2 * (840 + 43 * s) * (a - 1) * s : ℕ) : ℚ) ≤
      (((107 + 43 * (a - 1)) * s ^ 2 + 2 * (840 + 43 * s) * (a - 1) * s : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH_deg) _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hRnn)


/-- **GENERAL-`a` SEPARANT PRICING HELPER ON `[2277, 2290]`:** -/
theorem separant_zero_card_le_gen {u del} {M : P1.ModelAt 33833 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179691 M Γ) (sub : T ⊆ Γ)
    (hhi : M.overhead.toNat ≤ 2290)
    {G : Jet} {a s D d2 : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs30 : s ≤ 55)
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
        MarkedAdaptive.price (Fintype.card I) 133361 179691 ^ 2 := by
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
    clearedSubstGen_natDegree_le_gen (by omega) (le_of_eq hjet)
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
  have hphys : (131071 : ℤ) + M.overhead ≤ (133361 : ℕ) := by omega
  have hposI : 179691 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs30) (by decide)
  have hprice := NativeSurfaceCount.price_equation F sub hH_ne N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) hH_seed hsmall_s
    hphys (by omega) (by omega) hposI (by change 133361 < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    hH_on
  rw [hgd] at hprice
  refine hprice.trans ?_
  have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133361 179691 ^ 2 := sq_nonneg _
  have hcoef : ((H.natDegree * s ^ 2 + 2 * (Kdeg * s) * (a - 1) * s : ℕ) : ℚ) ≤
      ((((a - 1) * Kdeg + D) * s ^ 2 + 2 * (Kdeg * s) * (a - 1) * s : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH_deg) _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hRnn)

end

end Koala6974.Band74M.Order2Small

end Band74M
