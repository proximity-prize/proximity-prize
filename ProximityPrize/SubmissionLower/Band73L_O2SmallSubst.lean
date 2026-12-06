import ProximityPrize.SubmissionLower.Band73L_O2Subst

namespace LowBand

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Compact Order-2 69.72 Bank `(m = 78, B = 107, J = 29, U = 1583)` & General-`a` Case A

Proves for the compact Order-2 jet CRT pole bank `(m = 78, B = 107, J = 29, U = 1583, W = 14016677)`
uniformly across `2271 ≤ h ≤ 2291`:
1. `nodeRank2_78_107_29 : nodeRank2 78 107 29 = 522112`
2. `supply_gt_avoid2_78` (`3 * h * triangle 1583 * sumJetBC2 107 29 < ∑ finrank`)
3. `escape_of_jacDet_ne_zero_78` (`jacDet G ≠ 0 → ∃ W < 14016678, Q ∈ complete2, substEval2 G (centerEval2 Q) ≠ 0`)
4. `clearedSubstGen_natDegree_le_gen` for ANY `1 ≤ a` (`≤ (a - 1) * K + B`)
5. `caseA_zero_card_le_78` for ANY `2 ≤ a ≤ 7, 1 ≤ s ≤ 35` on `[2271, 2291]` (`d = 133362`)
6. `separant_zero_card_le_gen` for ANY `2 ≤ a ≤ 7, 1 ≤ s ≤ 35` on `[2271, 2291]` (`d = 133362`).
-/

namespace Koala6972.Order2Small

open Koala6971.Order2
open Koala6972.Order2 (clearedSubstGen liftFX3 substEval2_liftFX3 clearedSubstGen_ne_zero
  clearedSubstGen_seedDegree_le evaluate_clearedSubstGen evalJet2 evalJet2_liftFX3
  evalJet2_centerEval2 evaluated2_le_jet2Filt6972)

section ComputableMoments78

private def sumPow2S (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2S f a d + sumPow2S f (a + 2 ^ d) d

private theorem sumPow2S_eq (f : ℕ → ℕ) (d : ℕ) : ∀ a,
    sumPow2S f a d = ∑ j ∈ Finset.range (2 ^ d), f (a + j) := by
  induction d with
  | zero => intro a; simp [sumPow2S]
  | succ d ih =>
    intro a
    rw [sumPow2S, ih a, ih (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]

-- 108 = 64 + 32 + 8 + 4
private def sum108 (f : ℕ → ℕ) : ℕ :=
  sumPow2S f 0 6 + sumPow2S f 64 5 + sumPow2S f 96 3 + sumPow2S f 104 2

private theorem sum108_eq (f : ℕ → ℕ) :
    sum108 f = ∑ q ∈ Finset.range 108, f q := by
  unfold sum108
  rw [sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq]
  change (∑ j ∈ Finset.range 64, f (0 + j)) + (∑ j ∈ Finset.range 32, f (64 + j)) +
      (∑ j ∈ Finset.range 8, f (96 + j)) + (∑ j ∈ Finset.range 4, f (104 + j)) =
    ∑ q ∈ Finset.range (64 + (32 + (8 + 4))), f q
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

private def sumRangeS (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeS f n + f n

private theorem sumRangeS_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeS f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeS, ih, Finset.sum_range_succ]

-- 107 = 64 + 32 + 8 + 2 + 1
private def sum107 (f : ℕ → ℕ) : ℕ :=
  sumPow2S f 0 6 + sumPow2S f 64 5 + sumPow2S f 96 3 + sumPow2S f 104 1 + sumPow2S f 106 0

private theorem sum107_eq (f : ℕ → ℕ) :
    sum107 f = ∑ k ∈ Finset.range 107, f k := by
  unfold sum107
  rw [sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq]
  change (∑ j ∈ Finset.range 64, f (0 + j)) + (∑ j ∈ Finset.range 32, f (64 + j)) +
      (∑ j ∈ Finset.range 8, f (96 + j)) + (∑ j ∈ Finset.range 2, f (104 + j)) +
      (∑ j ∈ Finset.range 1, f (106 + j)) =
    ∑ k ∈ Finset.range (64 + (32 + (8 + (2 + 1)))), f k
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

private theorem sumSlots2_107_29 : sumSlots2 107 29 = 22440 := by
  have h1 : sumSlots2 107 29 =
      sum108 (fun q => sumRangeS (fun r => slotCount2 q r) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

private theorem sumOrd2_107_29 : sumOrd2 107 29 = 420520 := by
  have h1 : sumOrd2 107 29 =
      sum108 (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

private theorem sumDeg2_107_29 : sumDeg2 107 29 = 1358440 := by
  have h1 : sumDeg2 107 29 =
      sum108 (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

private theorem poleMoment2_107_29 : poleMoment2 107 29 = 95474200 := by
  have h1 : poleMoment2 107 29 =
      sum108 (fun q => (107 + 29 - q) * (107 - q) *
        sumRangeS (fun r => slotCount2 q r) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

private theorem sumJetBC2_107_29 : sumJetBC2 107 29 = 315800 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 107 29 =
      sum108 (fun q => sumRangeS (fun e2 =>
        sumRangeS (fun e1 => e1 + e2) (min (q - e2) (29 - 2 * e2) + 1)) (min q 14 + 1)) := by
    rw [sum108_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeS_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

private theorem nodeRank2_78_107_29 : nodeRank2 78 107 29 = 522112 := by
  have h1 : nodeRank2 78 107 29 =
      sum108 (fun q => sum107 (fun k => blockBound2 78 29 q (offset2 29 k))) := by
    rw [sum108_eq]; unfold nodeRank2
    apply Finset.sum_congr rfl; intro q _; rw [sum107_eq]
  rw [h1]; decide +kernel

theorem supply_gt_avoid2_78 {h : ℕ} (hlo : 2271 ≤ h) (hhi : h ≤ 2291)
    {D : K1_14_1.PoleData h} (Crt : K1_14_1.CRTLift D) (word : K1.I → K1_14.L) :
    3 * h * K1_14.triangle 1583 * sumJetBC2 107 29 <
      ∑ k ∈ Finset.range 14016678, Module.finrank K1_14.FX (evaluated2 Crt word 78 107 29 1583 k) := by
  have hw : rawWidthCond2 h 107 29 14016677 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 107 * (131071 - 2271) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge (hpos := by omega) (hchar := by change h < 2130706433; omega)
    (hhi := by omega) Crt word (m := 78) (U := 1583) hw
  have hvol := rawSlotVolume2_eq hw
  rw [sumSlots2_107_29, sumOrd2_107_29, sumDeg2_107_29] at hvol
  unfold rawVolume2 at hge
  rw [nodeRank2_78_107_29, poleMoment2_107_29] at hge
  rw [sumJetBC2_107_29]
  have hcardI : Fintype.card K1.I = 262144 := Fintype.card_fin (2 ^ 18)
  have htri : K1_14.triangle 1583 = 1255320 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (14016677 + 1 : ℕ) = 14016678 from rfl] at hge
  rw [htri] at hge ⊢
  omega

end ComputableMoments78

noncomputable section

open K1 (I K p node)
open K1_14 (L FX Seeds Equation Jet atX liftPoly seedEmbedding jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues SeedPoly nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

private def jet2Filt78 (B J U k : ℕ) : Submodule FX Jet2 where
  carrier := {P | ∀ e u, (P.coeff e).coeff u ≠ 0 →
    grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ K1_14_1.seedWeight u ≤ U ∧ e 1 + e 2 < k}
  zero_mem' := fun _ _ h => by simp at h
  add_mem' := fun {P Q} hP hQ e u h => by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add] at h
    by_cases hp : (P.coeff e).coeff u ≠ 0
    · exact hP e u hp
    · push Not at hp; rw [hp, zero_add] at h; exact hQ e u h
  smul_mem' := fun c P hP e u h => by
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul] at h
    exact hP e u (right_ne_zero_of_mul h)

private theorem jet2Filt78_finite (B J U k : ℕ) : Module.Finite FX (jet2Filt78 B J U k) := by
  let idx := (jetExpFinset B J).filter (fun e => e 1 + e 2 < k) ×ˢ seedExpFinset U
  let f : jet2Filt78 B J U k →ₗ[FX] (idx → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (jet2Filt78 B J U k).subtype
  apply Module.Finite.of_injective f
  intro P Q hPQ
  apply Subtype.ext; apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
  by_cases hmem : (e, u) ∈ idx
  · exact congrFun hPQ ⟨(e, u), hmem⟩
  · have hP0 : (P.1.coeff e).coeff u = 0 := by
      by_contra hne
      have h := P.2 e u hne
      exact hmem (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨h.1, h.2.1⟩, h.2.2.2⟩,
        mem_seedExpFinset.mpr h.2.2.1⟩)
    have hQ0 : (Q.1.coeff e).coeff u = 0 := by
      by_contra hne
      have h := Q.2 e u hne
      exact hmem (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨h.1, h.2.1⟩, h.2.2.2⟩,
        mem_seedExpFinset.mpr h.2.2.1⟩)
    rw [hP0, hQ0]

private theorem finrank_jet2Filt78_step (B J U k : ℕ) (V : Submodule FX Jet2) :
    Module.finrank FX (V ⊓ jet2Filt78 B J U (k + 1) : Submodule FX Jet2) -
      Module.finrank FX (V ⊓ jet2Filt78 B J U k : Submodule FX Jet2) ≤
    K1_14.triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
  haveI : Module.Finite FX (jet2Filt78 B J U (k + 1)) := jet2Filt78_finite B J U (k + 1)
  haveI : IsNoetherian FX (jet2Filt78 B J U (k + 1)) := isNoetherian_of_isNoetherianRing_of_finite FX _
  haveI : Module.Finite FX (V ⊓ jet2Filt78 B J U (k + 1) : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  haveI : Module.Finite FX (jet2Filt78 B J U k) := jet2Filt78_finite B J U k
  haveI : IsNoetherian FX (jet2Filt78 B J U k) := isNoetherian_of_isNoetherianRing_of_finite FX _
  haveI : Module.Finite FX (V ⊓ jet2Filt78 B J U k : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  let slice := ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)) ×ˢ seedExpFinset U
  let proj : (V ⊓ jet2Filt78 B J U (k + 1) : Submodule FX Jet2) →ₗ[FX] (slice → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (V ⊓ jet2Filt78 B J U (k + 1) : Submodule FX Jet2).subtype
  have hker_le : Module.finrank FX (LinearMap.ker proj) ≤
      Module.finrank FX (V ⊓ jet2Filt78 B J U k : Submodule FX Jet2) := by
    let g : LinearMap.ker proj →ₗ[FX] (V ⊓ jet2Filt78 B J U k : Submodule FX Jet2) :=
      { toFun := fun P =>
          ⟨P.1.1, P.1.2.1, fun e u hne => by
            have h := P.1.2.2 e u hne
            refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
            by_contra hge
            have heq : e 1 + e 2 = k := by omega
            have hmem : (e, u) ∈ slice :=
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨h.1, h.2.1⟩, heq⟩,
                mem_seedExpFinset.mpr h.2.2.1⟩
            exact hne (congrFun (LinearMap.mem_ker.mp P.2) ⟨(e, u), hmem⟩)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective g := fun a b hab => by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun x : ↥(V ⊓ jet2Filt78 B J U k : Submodule FX Jet2) => (x : Jet2)) hab
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrange_le : Module.finrank FX (LinearMap.range proj) ≤
      K1_14.triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
    refine (Submodule.finrank_le (LinearMap.range proj)).trans ?_
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_product, card_seedExpFinset, mul_comm]
  have hnull := LinearMap.finrank_range_add_finrank_ker proj
  omega

/-- **CASE A ESCAPE FOR `(78, 107, 29, 1583)`:**
Whenever `jacDet G ≠ 0` and `2271 ≤ h ≤ 2291`, produces `W < 14016678` and
`Q ∈ complete2 Crt word 78 107 29 1583 W` with `substEval2 G (centerEval2 Q) ≠ 0`. -/
theorem escape_of_jacDet_ne_zero_78 {h : ℕ} (hlo : 2271 ≤ h) (hhi : h ≤ 2291)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 14016678, ∃ Q ∈ complete2 Crt word 78 107 29 1583 W,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  by_contra! hall
  have hall_eval : ∀ W < 14016678, ∀ P ∈ evaluated2 Crt word 78 107 29 1583 W,
      substEval2 G P = 0 := by
    intro W hW P hP
    refine Submodule.span_induction (p := fun P _ => substEval2 G P = 0) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨Q, hQ, rfl⟩; exact hall W hW Q hQ
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      have hsmul : c • x = MvPolynomial.C (MvPolynomial.C c) * x := by
        apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
        simp [MvPolynomial.coeff_C_mul]
      rw [hsmul, map_mul, hx, mul_zero]
  have hW_tele (W : ℕ) :
      Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W) =
        ∑ k ∈ Finset.range 30,
          (Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 (k + 1) :
              Submodule FX Jet2) -
            Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 k :
              Submodule FX Jet2)) := by
    let f (k : ℕ) := Module.finrank FX
      (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 k : Submodule FX Jet2)
    have hmono : ∀ k, f k ≤ f (k + 1) := by
      intro k
      haveI : Module.Finite FX (jet2Filt78 107 29 1583 (k + 1)) := jet2Filt78_finite 107 29 1583 (k + 1)
      haveI : IsNoetherian FX (jet2Filt78 107 29 1583 (k + 1)) :=
        isNoetherian_of_isNoetherianRing_of_finite FX _
      haveI : Module.Finite FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 (k + 1) :
          Submodule FX Jet2) :=
        Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
      apply Submodule.finrank_mono
      refine inf_le_inf_left _ fun P hP e u hne => ?_
      have h := hP e u hne
      exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
    have hf0 : f 0 = 0 := by
      have hbot : (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 0 :
          Submodule FX Jet2) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro P hP
        apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
        by_contra hne; have := (hP.2 e u (by simpa using hne)).2.2.2; omega
      dsimp only [f]; rw [hbot, finrank_bot]
    have hf30 : f 30 = Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W) := by
      dsimp only [f]
      have hle : evaluated2 Crt word 78 107 29 1583 W ≤ jet2Filt78 107 29 1583 30 :=
        evaluated2_le_jet2Filt6972 Crt word
      rw [inf_eq_left.mpr hle]
    have hsum_tele : ∀ n, ∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        have h0n : f 0 ≤ f n := by
          clear ihn; induction n with
          | zero => exact le_rfl
          | succ m ihm => exact ihm.trans (hmono m)
        have hnn := hmono n; omega
    rw [hsum_tele 30, hf0, Nat.sub_zero, hf30]
  have hstep_zero (k W : ℕ) (hk : k < 30) (hW : W + 3 * h * k < 14016678) :
      Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 (k + 1) :
          Submodule FX Jet2) -
        Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 k :
          Submodule FX Jet2) = 0 := by
    have heq : (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 (k + 1) :
        Submodule FX Jet2) =
        (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 k : Submodule FX Jet2) := by
      apply le_antisymm
      · intro P hP
        refine ⟨hP.1, fun e u hne => ?_⟩
        have hb := hP.2 e u hne
        refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
        have he_supp : e ∈ P.support := MvPolynomial.mem_support_iff.mpr fun hz =>
          hne (by rw [hz]; simp)
        refine vanish_of_all_shifts G hJ k (by change k < 2130706433; omega) P ?_ ?_ e he_supp
        · intro d hd
          have hne_d : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
          obtain ⟨v, hv⟩ : ∃ v, (P.coeff d).coeff v ≠ 0 := by
            by_contra! h0; apply hne_d; apply MvPolynomial.ext; intro v; simpa using h0 v
          have := (hP.2 d v hv).2.2.2; omega
        · intro r0 r1 hr
          have hmem := jet2DZ_iter_mem_evaluated2 Crt word r0 r1 hP.1
          exact hall_eval (W + 3 * h * (r0 + r1))
            (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _) hW) _ hmem
      · refine inf_le_inf_left _ fun P hP e u hne => ?_
        have h := hP e u hne; exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
    rw [heq, Nat.sub_self]
  have hsum_bc : ∑ k ∈ Finset.range 30,
      k * ((jetExpFinset 107 29).filter (fun e => e 1 + e 2 = k)).card = sumJetBC2 107 29 := by
    unfold sumJetBC2
    have hpart : jetExpFinset 107 29 =
        (Finset.range 30).biUnion (fun k => (jetExpFinset 107 29).filter (fun e => e 1 + e 2 = k)) := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro he; have hr := (mem_jetExpFinset.mp he).2; unfold jetOrder2 at hr
        exact ⟨e 1 + e 2, by omega, he, rfl⟩
      · rintro ⟨_, _, he, _⟩; exact he
    conv_rhs => rw [hpart, Finset.sum_biUnion (by
      intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro e ha hb; exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_bound :
      ∑ W ∈ Finset.range 14016678, Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W) ≤
        3 * h * K1_14.triangle 1583 * sumJetBC2 107 29 := by
    calc ∑ W ∈ Finset.range 14016678, Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W)
        = ∑ W ∈ Finset.range 14016678, ∑ k ∈ Finset.range 30,
            (Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 (k + 1) :
                Submodule FX Jet2) -
              Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 k :
                Submodule FX Jet2)) := Finset.sum_congr rfl fun W _ => hW_tele W
      _ = ∑ k ∈ Finset.range 30, ∑ W ∈ Finset.range 14016678,
            (Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 (k + 1) :
                Submodule FX Jet2) -
              Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 k :
                Submodule FX Jet2)) := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range 30,
            (3 * h * k) * (K1_14.triangle 1583 *
              ((jetExpFinset 107 29).filter (fun e => e 1 + e 2 = k)).card) := by
            apply Finset.sum_le_sum; intro k hk
            have hk30 : k < 30 := Finset.mem_range.mp hk
            have hle_split : 3 * h * k ≤ 14016678 := by nlinarith
            let tail := (Finset.range 14016678).filter (fun W => 14016678 ≤ W + 3 * h * k)
            have hsum_eq : ∑ W ∈ Finset.range 14016678,
                (Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 (k + 1) :
                    Submodule FX Jet2) -
                  Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 k :
                    Submodule FX Jet2)) =
                ∑ W ∈ tail,
                  (Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 (k + 1) :
                      Submodule FX Jet2) -
                    Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 k :
                      Submodule FX Jet2)) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range 14016678) (fun W => 14016678 ≤ W + 3 * h * k)]
              have hz : ∑ W ∈ (Finset.range 14016678).filter (fun W => ¬ 14016678 ≤ W + 3 * h * k),
                  (Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 (k + 1) :
                      Submodule FX Jet2) -
                    Module.finrank FX (evaluated2 Crt word 78 107 29 1583 W ⊓ jet2Filt78 107 29 1583 k :
                      Submodule FX Jet2)) = 0 := by
                apply Finset.sum_eq_zero; intro W hW
                exact hstep_zero k W hk30 (Nat.lt_of_not_ge (Finset.mem_filter.mp hW).2)
              rw [hz, add_zero]
            rw [hsum_eq]
            have hcard_tail : tail.card ≤ 3 * h * k := by
              have hsub : tail ⊆ Finset.Ico (14016678 - 3 * h * k) 14016678 := by
                intro W hW; simp only [tail, Finset.mem_filter, Finset.mem_range] at hW
                simp only [Finset.mem_Ico]; omega
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
            refine (Finset.sum_le_sum fun W _ => finrank_jet2Filt78_step 107 29 1583 k _).trans ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ hcard_tail
      _ = 3 * h * K1_14.triangle 1583 *
            ∑ k ∈ Finset.range 30, k * ((jetExpFinset 107 29).filter (fun e => e 1 + e 2 = k)).card := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = 3 * h * K1_14.triangle 1583 * sumJetBC2 107 29 := by rw [hsum_bc]
  exact Nat.not_lt_of_ge hsum_bound (supply_gt_avoid2_78 hlo hhi Crt word)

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

/-- **GENERAL-`a` CASE A BOUND FOR `(78, 107, 29, 1583)` ON `[2271, 2291]` (`d = 133362`):**
For ANY `2 ≤ a ≤ 7`, `1 ≤ s ≤ 35`, `jetDegree G = a`, `seedDegree G ≤ s`, `jacDet G ≠ 0`:
```
T.card ≤ (2*a - 1) * (p + 1) * s
       + ((107 + 43 * (a - 1)) * s^2 + 2 * (1583 + 43 * s) * (a - 1) * s) * R^2
```
where `R = MarkedAdaptive.price 262144 133362 179701`. -/
theorem caseA_zero_card_le_78 {u del} {M : P1.ModelAt 33813 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179701 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2271 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2291)
    (hnoPole : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (hres : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs30 : s ≤ 35)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s) (hJ : jacDet G ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (T.card : ℚ) ≤ (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      ((((107 + 43 * (a - 1)) * s ^ 2 + 2 * (1583 + 43 * s) * (a - 1) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133362 179701 ^ 2 := by
  let word : I → L := Lower6960.Far6969RescueGeometry.word M
  obtain ⟨W, hW_lt, Q, hQ_mem, hQ_esc⟩ :=
    escape_of_jacDet_ne_zero_78 hlo (by omega) Crt word G hJ
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := centerEval2 Q
  have hP_eval : P ∈ evaluated2 Crt word 78 107 29 1583 W :=
    Submodule.subset_span ⟨Q, hQ_mem, rfl⟩
  have hP_filt := evaluated2_le_jet2Filt6972 Crt word hP_eval
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ 107 ∧ e 1 + 3 * e 2 ≤ 43 ∧
      (P.coeff e).totalDegree ≤ 1583 := by
    intro e he
    have hcoeff_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have ⟨u0, hu0⟩ : ∃ u0, (P.coeff e).coeff u0 ≠ 0 := by
      by_contra! h0; apply hcoeff_ne; apply MvPolynomial.ext; intro u; simpa using h0 u
    have hf0 := hP_filt e u0 hu0
    have hord : e 1 + 3 * e 2 ≤ 43 := by
      have := hf0.2.1; unfold jetOrder2 at this; omega
    have htd : (P.coeff e).totalDegree ≤ 1583 := by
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
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ 1583 + 43 * s :=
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
  have hphys : (131071 : ℤ) + M.overhead ≤ (133362 : ℕ) := by omega
  have hposI : 179701 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs30) (by decide)
  have hprice := NativeSurfaceCount.price_equation F sub hH_ne N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) hH_seed hsmall_s
    hphys (by omega) (by omega) hposI (by change 133362 < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    hH_on
  rw [hgd] at hprice
  refine hprice.trans ?_
  have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133362 179701 ^ 2 := sq_nonneg _
  have hcoef : ((H.natDegree * s ^ 2 + 2 * (1583 + 43 * s) * (a - 1) * s : ℕ) : ℚ) ≤
      (((107 + 43 * (a - 1)) * s ^ 2 + 2 * (1583 + 43 * s) * (a - 1) * s : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH_deg) _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hRnn)

/-- **GENERAL-`a` SEPARANT PRICING HELPER ON `[2271, 2291]`:** -/
theorem separant_zero_card_le_gen {u del} {M : P1.ModelAt 33813 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179701 M Γ) (sub : T ⊆ Γ)
    (hhi : M.overhead.toNat ≤ 2291)
    {G : Jet} {a s D d2 : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs30 : s ≤ 35)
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
        MarkedAdaptive.price (Fintype.card I) 133362 179701 ^ 2 := by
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
  have hphys : (131071 : ℤ) + M.overhead ≤ (133362 : ℕ) := by omega
  have hposI : 179701 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs30) (by decide)
  have hprice := NativeSurfaceCount.price_equation F sub hH_ne N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) hH_seed hsmall_s
    hphys (by omega) (by omega) hposI (by change 133362 < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    hH_on
  rw [hgd] at hprice
  refine hprice.trans ?_
  have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133362 179701 ^ 2 := sq_nonneg _
  have hcoef : ((H.natDegree * s ^ 2 + 2 * (Kdeg * s) * (a - 1) * s : ℕ) : ℚ) ≤
      ((((a - 1) * Kdeg + D) * s ^ 2 + 2 * (Kdeg * s) * (a - 1) * s : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH_deg) _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hRnn)

end

end Koala6972.Order2Small

end LowBand
