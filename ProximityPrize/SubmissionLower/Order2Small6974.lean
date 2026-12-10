import ProximityPrize.SubmissionLower.Order2PeelBridge
import ProximityPrize.SubmissionLower.Band73_O2JacobianEscape

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Compact `ExactPeelRankD2`-Powered Order-2 Banks for `69.74`b (`A = 179,691`, `[2256, 2645]`)

Wires `Order2PeelBridge.evaluated2_sum_ge_peel` (`peelLB 2 60 82 23 = 199,368` and
`peelLB 2 78 107 29 = 520,200`) directly into the Order-2 jet CRT pole-bank escape machinery
across the ENTIRE `69.74`b middle gap `[2256, 2645]`:

1. **Optimal Compact Bank `(m = 60, B = 82, J = 23, U = 1,040, W = 10,781,459)`:**
   - `supply_gt_avoid2_60_6974` & `escape_of_jacDet_ne_zero_60_6974` uniformly on `[2256, 2645]`,
   - `smallCap60_6974 2 14 = 9921991749472883` (`9.92P`), `smallCap60_6974 7 35 = 195892478327174701` (`71.24%` of budget!).
2. **Upper-Band Sharpened Bank `(m = 60, B = 82, J = 23, U = 1,034, W = 10,781,459)`:**
   - `supply_gt_avoid2_60_6974U` & `escape_of_jacDet_ne_zero_60_6974U` uniformly on `[2291, 2645]`,
   - `smallCap60_6974U 7 35 = 195508899631563773` (`71.10%` of budget!).
3. **Drop-In Bank `(m = 78, B = 107, J = 29, U = 851, W = 14,015,897)`:**
   - `supply_gt_avoid2_78_6974` & `escape_of_jacDet_ne_zero_78_6974` uniformly on `[2256, 2645]`
     (`1.86x` `U`-reduction vs PR #721's `U = 1,583`!).
-/

namespace Koala6974.Order2Small

open Koala6971.Order2
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB

section ComputableMoments6974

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

private def sumRangeS (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeS f n + f n

private theorem sumRangeS_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeS f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeS, ih, Finset.sum_range_succ]

-- 83 = 64 + 16 + 2 + 1
private def sum83 (f : ℕ → ℕ) : ℕ :=
  sumPow2S f 0 6 + sumPow2S f 64 4 + sumPow2S f 80 1 + sumPow2S f 82 0

private theorem sum83_eq (f : ℕ → ℕ) :
    sum83 f = ∑ q ∈ Finset.range 83, f q := by
  unfold sum83
  rw [sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq]
  change (∑ j ∈ Finset.range 64, f (0 + j)) + (∑ j ∈ Finset.range 16, f (64 + j)) +
      (∑ j ∈ Finset.range 2, f (80 + j)) + (∑ j ∈ Finset.range 1, f (82 + j)) =
    ∑ q ∈ Finset.range (64 + (16 + (2 + 1))), f q
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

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

/-! #### Exact Moments for `(m = 60, B = 82, J = 23)` -/

theorem sumSlots2_82_23 : sumSlots2 82 23 = 11154 := by
  have h1 : sumSlots2 82 23 =
      sum83 (fun q => sumRangeS (fun r => slotCount2 q r) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_82_23 : sumOrd2 82 23 = 165126 := by
  have h1 : sumOrd2 82 23 =
      sum83 (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_82_23 : sumDeg2 82 23 = 519428 := by
  have h1 : sumDeg2 82 23 =
      sum83 (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem poleMoment2_82_23 : poleMoment2 82 23 = 27987102 := by
  have h1 : poleMoment2 82 23 =
      sum83 (fun q => (82 + 23 - q) * (82 - q) *
        sumRangeS (fun r => slotCount2 q r) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumJetBC2_82_23 : sumJetBC2 82 23 = 124228 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 82 23 =
      sum83 (fun q => sumRangeS (fun e2 =>
        sumRangeS (fun e1 => e1 + e2) (min (q - e2) (23 - 2 * e2) + 1)) (min q 11 + 1)) := by
    rw [sum83_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeS_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

/-! #### Exact Moments for `(m = 78, B = 107, J = 29)` -/

theorem sumSlots2_107_29 : sumSlots2 107 29 = 22440 := by
  have h1 : sumSlots2 107 29 =
      sum108 (fun q => sumRangeS (fun r => slotCount2 q r) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_107_29 : sumOrd2 107 29 = 420520 := by
  have h1 : sumOrd2 107 29 =
      sum108 (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_107_29 : sumDeg2 107 29 = 1358440 := by
  have h1 : sumDeg2 107 29 =
      sum108 (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem poleMoment2_107_29 : poleMoment2 107 29 = 95474200 := by
  have h1 : poleMoment2 107 29 =
      sum108 (fun q => (107 + 29 - q) * (107 - q) *
        sumRangeS (fun r => slotCount2 q r) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumJetBC2_107_29 : sumJetBC2 107 29 = 315800 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 107 29 =
      sum108 (fun q => sumRangeS (fun e2 =>
        sumRangeS (fun e1 => e1 + e2) (min (q - e2) (29 - 2 * e2) + 1)) (min q 14 + 1)) := by
    rw [sum108_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeS_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

/-! #### Supply > Avoidance Theorems on `[2256, 2645]` via `ExactPeelRankD2` -/

/-- **Optimal Compact Bank `(60, 82, 23, U = 1,040)` Supply > Avoidance across ALL `2256 ≤ h ≤ 2645` (`A = 179,691`, `W = 10,781,459`).** -/
theorem supply_gt_avoid2_60_6974 {h : ℕ} (hlo : 2256 ≤ h) (hhi : h ≤ 2645)
    {D : K1_14_1.PoleData h} (Crt : K1_14_1.CRTLift D) (word : K1.I → K1_14.L) :
    3 * h * K1_14.triangle 1040 * sumJetBC2 82 23 <
      ∑ k ∈ Finset.range 10781460, Module.finrank K1_14.FX (evaluated2 Crt word 60 82 23 1040 k) := by
  have hw : rawWidthCond2 h 82 23 10781459 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 82 * (131071 - 2256) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega) (hchar := by change h < 2130706433; omega)
    (hhi := by omega) Crt word (m := 60) (U := 1040) hw
  have hvol := rawSlotVolume2_eq hw
  rw [sumSlots2_82_23, sumOrd2_82_23, sumDeg2_82_23] at hvol
  unfold rawVolume2 at hge
  rw [peelLB_60_82_23, poleMoment2_82_23] at hge
  rw [sumJetBC2_82_23]
  have hcardI : Fintype.card K1.I = 262144 := Fintype.card_fin (2 ^ 18)
  have htri : K1_14.triangle 1040 = 542361 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (10781459 + 1 : ℕ) = 10781460 from rfl] at hge
  rw [htri] at hge ⊢
  omega

/-- **Upper-Band Sharpened Bank `(60, 82, 23, U = 1,034)` Supply > Avoidance across `2291 ≤ h ≤ 2645` (`A = 179,691`).** -/
theorem supply_gt_avoid2_60_6974U {h : ℕ} (hlo : 2291 ≤ h) (hhi : h ≤ 2645)
    {D : K1_14_1.PoleData h} (Crt : K1_14_1.CRTLift D) (word : K1.I → K1_14.L) :
    3 * h * K1_14.triangle 1034 * sumJetBC2 82 23 <
      ∑ k ∈ Finset.range 10781460, Module.finrank K1_14.FX (evaluated2 Crt word 60 82 23 1034 k) := by
  have hw : rawWidthCond2 h 82 23 10781459 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 82 * (131071 - 2291) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega) (hchar := by change h < 2130706433; omega)
    (hhi := by omega) Crt word (m := 60) (U := 1034) hw
  have hvol := rawSlotVolume2_eq hw
  rw [sumSlots2_82_23, sumOrd2_82_23, sumDeg2_82_23] at hvol
  unfold rawVolume2 at hge
  rw [peelLB_60_82_23, poleMoment2_82_23] at hge
  rw [sumJetBC2_82_23]
  have hcardI : Fintype.card K1.I = 262144 := Fintype.card_fin (2 ^ 18)
  have htri : K1_14.triangle 1034 = 536130 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (10781459 + 1 : ℕ) = 10781460 from rfl] at hge
  rw [htri] at hge ⊢
  omega

/-- **Drop-In Bank `(78, 107, 29, U = 851)` Supply > Avoidance across ALL `2256 ≤ h ≤ 2645` (`A = 179,691`, `W = 14,015,897`).** -/
theorem supply_gt_avoid2_78_6974 {h : ℕ} (hlo : 2256 ≤ h) (hhi : h ≤ 2645)
    {D : K1_14_1.PoleData h} (Crt : K1_14_1.CRTLift D) (word : K1.I → K1_14.L) :
    3 * h * K1_14.triangle 851 * sumJetBC2 107 29 <
      ∑ k ∈ Finset.range 14015898, Module.finrank K1_14.FX (evaluated2 Crt word 78 107 29 851 k) := by
  have hw : rawWidthCond2 h 107 29 14015897 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 107 * (131071 - 2256) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega) (hchar := by change h < 2130706433; omega)
    (hhi := by omega) Crt word (m := 78) (U := 851) hw
  have hvol := rawSlotVolume2_eq hw
  rw [sumSlots2_107_29, sumOrd2_107_29, sumDeg2_107_29] at hvol
  unfold rawVolume2 at hge
  rw [peelLB_78_107_29, poleMoment2_107_29] at hge
  rw [sumJetBC2_107_29]
  have hcardI : Fintype.card K1.I = 262144 := Fintype.card_fin (2 ^ 18)
  have htri : K1_14.triangle 851 = 363378 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (14015897 + 1 : ℕ) = 14015898 from rfl] at hge
  rw [htri] at hge ⊢
  omega

end ComputableMoments6974

/-! ### Parametric Jacobian-Escape Engine & Instantiations for `69.74`b -/

noncomputable section

open K1 (I K p)
open K1_14 (L FX Seeds Jet)
open K1_14_1 (PoleData CRTLift)
open scoped BigOperators

private def jet2Filt6974 (B J U k : ℕ) : Submodule FX Jet2 where
  carrier := {P | ∀ e u, (P.coeff e).coeff u ≠ 0 →
    grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ K1_14_1.seedWeight u ≤ U ∧ e 1 + e 2 < k}
  zero_mem' := fun _ _ h => by simp at h
  add_mem' := fun {P Q} hP hQ e u h => by
    have hadd : ((P + Q).coeff e).coeff u = (P.coeff e).coeff u + (Q.coeff e).coeff u := by
      rw [show (P + Q).coeff e = P.coeff e + Q.coeff e from Finsupp.add_apply _ _ _]
      exact Finsupp.add_apply _ _ _
    rw [hadd] at h
    by_cases hp : (P.coeff e).coeff u ≠ 0
    · exact hP e u hp
    · push Not at hp; rw [hp, zero_add] at h; exact hQ e u h
  smul_mem' := fun c P hP e u h => by
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul] at h
    exact hP e u (right_ne_zero_of_mul h)

private theorem jet2Filt6974_finite (B J U k : ℕ) : Module.Finite FX (jet2Filt6974 B J U k) := by
  let idx := (jetExpFinset B J).filter (fun e => e 1 + e 2 < k) ×ˢ seedExpFinset U
  let f : jet2Filt6974 B J U k →ₗ[FX] (idx → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (jet2Filt6974 B J U k).subtype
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

private theorem finrank_jet2Filt6974_step (B J U k : ℕ) (V : Submodule FX Jet2) :
    Module.finrank FX (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2) -
      Module.finrank FX (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) ≤
    K1_14.triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
  have : Module.Finite FX (jet2Filt6974 B J U (k + 1)) := jet2Filt6974_finite B J U (k + 1)
  have : IsNoetherian FX (jet2Filt6974 B J U (k + 1)) := isNoetherian_of_isNoetherianRing_of_finite FX _
  have : Module.Finite FX (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  have : Module.Finite FX (jet2Filt6974 B J U k) := jet2Filt6974_finite B J U k
  have : IsNoetherian FX (jet2Filt6974 B J U k) := isNoetherian_of_isNoetherianRing_of_finite FX _
  have : Module.Finite FX (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  let slice := ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)) ×ˢ seedExpFinset U
  let proj : (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2) →ₗ[FX] (slice → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2).subtype
  have hker_le : Module.finrank FX (LinearMap.ker proj) ≤
      Module.finrank FX (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) := by
    let g : LinearMap.ker proj →ₗ[FX] (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) :=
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
      exact congrArg (fun x : ↥(V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) => (x : Jet2)) hab
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrange_le : Module.finrank FX (LinearMap.range proj) ≤
      K1_14.triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
    refine (Submodule.finrank_le (LinearMap.range proj)).trans ?_
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_product, card_seedExpFinset, mul_comm]
  have hnull := LinearMap.finrank_range_add_finrank_ker proj
  omega

/-- Parametric Case-A Jacobian escape from ANY strict supply-vs-avoidance inequality. -/
theorem escape_of_supply_gt_avoid2 {h m B J U Wmax : ℕ}
    (hJp : J < p) (hWsmall : 3 * h * J ≤ Wmax)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (hsup : 3 * h * K1_14.triangle U * sumJetBC2 B J <
      ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W))
    (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < Wmax, ∃ Q ∈ complete2 Crt word m B J U W,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  by_contra! hall
  have hall_eval : ∀ W < Wmax, ∀ P ∈ evaluated2 Crt word m B J U W,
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
      Module.finrank FX (evaluated2 Crt word m B J U W) =
        ∑ k ∈ Finset.range (J + 1),
          (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
              Submodule FX Jet2) -
            Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
              Submodule FX Jet2)) := by
    let f (k : ℕ) := Module.finrank FX
      (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k : Submodule FX Jet2)
    have hmono : ∀ k, f k ≤ f (k + 1) := by
      intro k
      have : Module.Finite FX (jet2Filt6974 B J U (k + 1)) := jet2Filt6974_finite B J U (k + 1)
      have : IsNoetherian FX (jet2Filt6974 B J U (k + 1)) :=
        isNoetherian_of_isNoetherianRing_of_finite FX _
      have : Module.Finite FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
          Submodule FX Jet2) :=
        Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
      apply Submodule.finrank_mono
      refine inf_le_inf_left _ fun P hP e u hne => ?_
      have h := hP e u hne
      exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
    have hf0 : f 0 = 0 := by
      have hbot : (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U 0 :
          Submodule FX Jet2) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro P hP
        apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
        by_contra hne; have := (hP.2 e u (by simpa using hne)).2.2.2; omega
      dsimp only [f]; rw [hbot, finrank_bot]
    have hfTop : f (J + 1) = Module.finrank FX (evaluated2 Crt word m B J U W) := by
      dsimp only [f]
      have hle : evaluated2 Crt word m B J U W ≤ jet2Filt6974 B J U (J + 1) := by
        intro P hP e u hne
        exact evaluated2_le_jet2Filt Crt word hP e u hne
      rw [inf_eq_left.mpr hle]
    have hsum_tele : ∀ n, ∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        have h0n : f 0 ≤ f n := by
          clear ihn; induction n with
          | zero => exact le_rfl
          | succ r ihr => exact ihr.trans (hmono r)
        have hnn := hmono n; omega
    rw [hsum_tele (J + 1), hf0, Nat.sub_zero, hfTop]
  have hstep_zero (k W : ℕ) (hk : k < J + 1) (hW : W + 3 * h * k < Wmax) :
      Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
          Submodule FX Jet2) -
        Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
          Submodule FX Jet2) = 0 := by
    have heq : (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
        Submodule FX Jet2) =
        (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) := by
      apply le_antisymm
      · intro P hP
        refine ⟨hP.1, fun e u hne => ?_⟩
        have hb := hP.2 e u hne
        refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
        have he_supp : e ∈ P.support := MvPolynomial.mem_support_iff.mpr fun hz =>
          hne (by rw [hz]; simp)
        refine vanish_of_all_shifts G hJ k (by omega) P ?_ ?_ e he_supp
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
  have hsum_bc : ∑ k ∈ Finset.range (J + 1),
      k * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card = sumJetBC2 B J := by
    unfold sumJetBC2
    have hpart : jetExpFinset B J =
        (Finset.range (J + 1)).biUnion (fun k => (jetExpFinset B J).filter (fun e => e 1 + e 2 = k)) := by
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
      ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W) ≤
        3 * h * K1_14.triangle U * sumJetBC2 B J := by
    calc ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W)
        = ∑ W ∈ Finset.range Wmax, ∑ k ∈ Finset.range (J + 1),
            (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                Submodule FX Jet2) -
              Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                Submodule FX Jet2)) := Finset.sum_congr rfl fun W _ => hW_tele W
      _ = ∑ k ∈ Finset.range (J + 1), ∑ W ∈ Finset.range Wmax,
            (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                Submodule FX Jet2) -
              Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                Submodule FX Jet2)) := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range (J + 1),
            (3 * h * k) * (K1_14.triangle U *
              ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card) := by
            apply Finset.sum_le_sum; intro k hk
            have hkJ : k < J + 1 := Finset.mem_range.mp hk
            have hle_split : 3 * h * k ≤ Wmax :=
              (Nat.mul_le_mul_left (3 * h) (Nat.lt_succ_iff.mp hkJ)).trans hWsmall
            let tail := (Finset.range Wmax).filter (fun W => Wmax ≤ W + 3 * h * k)
            have hsum_eq : ∑ W ∈ Finset.range Wmax,
                (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                    Submodule FX Jet2) -
                  Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                    Submodule FX Jet2)) =
                ∑ W ∈ tail,
                  (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                      Submodule FX Jet2) -
                    Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                      Submodule FX Jet2)) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range Wmax) (fun W => Wmax ≤ W + 3 * h * k)]
              have hz : ∑ W ∈ (Finset.range Wmax).filter (fun W => ¬ Wmax ≤ W + 3 * h * k),
                  (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                      Submodule FX Jet2) -
                    Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                      Submodule FX Jet2)) = 0 := by
                apply Finset.sum_eq_zero; intro W hW
                exact hstep_zero k W hkJ (Nat.lt_of_not_ge (Finset.mem_filter.mp hW).2)
              rw [hz, add_zero]
            rw [hsum_eq]
            have hcard_tail : tail.card ≤ 3 * h * k := by
              have hsub : tail ⊆ Finset.Ico (Wmax - 3 * h * k) Wmax := by
                intro W hW; simp only [tail, Finset.mem_filter, Finset.mem_range] at hW
                simp only [Finset.mem_Ico]; omega
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
            refine (Finset.sum_le_sum fun W _ => finrank_jet2Filt6974_step B J U k _).trans ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ hcard_tail
      _ = 3 * h * K1_14.triangle U *
            ∑ k ∈ Finset.range (J + 1), k * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = 3 * h * K1_14.triangle U * sumJetBC2 B J := by rw [hsum_bc]
  exact Nat.not_lt_of_ge hsum_bound hsup

/-- **Case-A Escape for Optimal `(60, 82, 23, U = 1,040)` uniformly on `[2256, 2645]`.** -/
theorem escape_of_jacDet_ne_zero_60_6974 {h : ℕ} (hlo : 2256 ≤ h) (hhi : h ≤ 2645)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 10781460, ∃ Q ∈ complete2 Crt word 60 82 23 1040 W,
      substEval2 G (centerEval2 Q) ≠ 0 :=
  escape_of_supply_gt_avoid2 (by change 23 < 2130706433; decide) (by omega) Crt word
    (supply_gt_avoid2_60_6974 hlo hhi Crt word) G hJ

/-- **Case-A Escape for Upper-Band `(60, 82, 23, U = 1,034)` uniformly on `[2291, 2645]`.** -/
theorem escape_of_jacDet_ne_zero_60_6974U {h : ℕ} (hlo : 2291 ≤ h) (hhi : h ≤ 2645)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 10781460, ∃ Q ∈ complete2 Crt word 60 82 23 1034 W,
      substEval2 G (centerEval2 Q) ≠ 0 :=
  escape_of_supply_gt_avoid2 (by change 23 < 2130706433; decide) (by omega) Crt word
    (supply_gt_avoid2_60_6974U hlo hhi Crt word) G hJ

/-- **Case-A Escape for Drop-In `(78, 107, 29, U = 851)` uniformly on `[2256, 2645]`.** -/
theorem escape_of_jacDet_ne_zero_78_6974 {h : ℕ} (hlo : 2256 ≤ h) (hhi : h ≤ 2645)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 14015898, ∃ Q ∈ complete2 Crt word 78 107 29 851 W,
      substEval2 G (centerEval2 Q) ≠ 0 :=
  escape_of_supply_gt_avoid2 (by change 29 < 2130706433; decide) (by omega) Crt word
    (supply_gt_avoid2_78_6974 hlo hhi Crt word) G hJ

end

/-! ### Exact Pure-Kernel `smallCap` Tables for `69.74`b (`[2256, 2645]`, `cap(7, 35) = 71.24%`!) -/

def smallCap60_6974 (a s : ℕ) : ℕ :=
  match a with
  | 2 => match s with
    |  1 => 344618363096738
    |  2 => 745251392854120
    |  3 => 1201899089272145
    |  4 => 1714561452350813
    |  5 => 2283238482090125
    |  6 => 2907930178490080
    |  7 => 3588636541550679
    |  8 => 4325357571271921
    |  9 => 5118093267653806
    | 10 => 5966843630696335
    | 11 => 6871608660399507
    | 12 => 7832388356763322
    | 13 => 8849182719787781
    | 14 => 9921991749472883
    | 15 => 11050815445818629
    | 16 => 12235653808825017
    | 17 => 13476506838492050
    | 18 => 14773374534819725
    | 19 => 16126256897808044
    | 20 => 17535153927457007
    | 21 => 19000065623766612
    | 22 => 20520991986736861
    | 23 => 22097933016367754
    | 24 => 23730888712659290
    | 25 => 25419859075611469
    | 26 => 27164844105224291
    | 27 => 28965843801497757
    | 28 => 30822858164431866
    | 29 => 32735887194026619
    | 30 => 34704930890282015
    | 31 => 36729989253198055
    | 32 => 38811062282774737
    | 33 => 40948149979012063
    | 34 => 43141252341910033
    | 35 => 45390369371468646
    | _  => 0
  | 3 => match s with
    |  1 => 676753066502877
    |  2 => 1440572408358711
    |  3 => 2291458025567502
    |  4 => 3229409918129249
    |  5 => 4254428086043953
    |  6 => 5366512529311613
    |  7 => 6565663247932230
    |  8 => 7851880241905804
    |  9 => 9225163511232334
    | 10 => 10685513055911820
    | 11 => 12232928875944263
    | 12 => 13867410971329663
    | 13 => 15588959342068019
    | 14 => 17397573988159331
    | 15 => 19293254909603600
    | 16 => 21276002106400826
    | 17 => 23345815578551008
    | 18 => 25502695326054147
    | 19 => 27746641348910243
    | 20 => 30077653647119294
    | 21 => 32495732220681303
    | 22 => 35000877069596268
    | 23 => 37593088193864189
    | 24 => 40272365593485067
    | 25 => 43038709268458902
    | 26 => 45892119218785693
    | 27 => 48832595444465440
    | 28 => 51860137945498145
    | 29 => 54974746721883805
    | 30 => 58176421773622422
    | 31 => 61465163100713996
    | 32 => 64840970703158527
    | 33 => 68303844580956013
    | 34 => 71853784734106457
    | 35 => 75490791162609857
    | _  => 0
  | 4 => match s with
    |  1 => 1008887769909016
    |  2 => 2135893423863303
    |  3 => 3381016961862859
    |  4 => 4744258383907685
    |  5 => 6225617689997781
    |  6 => 7825094880133147
    |  7 => 9542689954313782
    |  8 => 11378402912539687
    |  9 => 13332233754810861
    | 10 => 15404182481127305
    | 11 => 17594249091489019
    | 12 => 19902433585896003
    | 13 => 22328735964348257
    | 14 => 24873156226845780
    | 15 => 27535694373388572
    | 16 => 30316350403976635
    | 17 => 33215124318609967
    | 18 => 36232016117288569
    | 19 => 39367025800012441
    | 20 => 42620153366781582
    | 21 => 45991398817595993
    | 22 => 49480762152455674
    | 23 => 53088243371360625
    | 24 => 56813842474310845
    | 25 => 60657559461306335
    | 26 => 64619394332347094
    | 27 => 68699347087433124
    | 28 => 72897417726564423
    | 29 => 77213606249740991
    | 30 => 81647912656962830
    | 31 => 86200336948229938
    | 32 => 90870879123542316
    | 33 => 95659539182899963
    | 34 => 100566317126302881
    | 35 => 105591212953751068
    | _  => 0
  | 5 => match s with
    |  1 => 1341022473315156
    |  2 => 2831214439367895
    |  3 => 4470575898158217
    |  4 => 6259106849686121
    |  5 => 8196807293951609
    |  6 => 10283677230954680
    |  7 => 12519716660695333
    |  8 => 14904925583173569
    |  9 => 17439303998389389
    | 10 => 20122851906342791
    | 11 => 22955569307033776
    | 12 => 25937456200462344
    | 13 => 29068512586628494
    | 14 => 32348738465532228
    | 15 => 35778133837173544
    | 16 => 39356698701552444
    | 17 => 43084433058668926
    | 18 => 46961336908522991
    | 19 => 50987410251114639
    | 20 => 55162653086443870
    | 21 => 59487065414510684
    | 22 => 63960647235315080
    | 23 => 68583398548857060
    | 24 => 73355319355136622
    | 25 => 78276409654153768
    | 26 => 83346669445908496
    | 27 => 88566098730400807
    | 28 => 93934697507630701
    | 29 => 99452465777598178
    | 30 => 105119403540303237
    | 31 => 110935510795745880
    | 32 => 116900787543926105
    | 33 => 123015233784843914
    | 34 => 129278849518499305
    | 35 => 135691634744892279
    | _  => 0
  | 6 => match s with
    |  1 => 1673157176721295
    |  2 => 3526535454872486
    |  3 => 5560134834453574
    |  4 => 7773955315464558
    |  5 => 10167996897905437
    |  6 => 12742259581776213
    |  7 => 15496743367076885
    |  8 => 18431448253807452
    |  9 => 21546374241967916
    | 10 => 24841521331558276
    | 11 => 28316889522578532
    | 12 => 31972478815028684
    | 13 => 35808289208908732
    | 14 => 39824320704218676
    | 15 => 44020573300958516
    | 16 => 48397046999128253
    | 17 => 52953741798727885
    | 18 => 57690657699757413
    | 19 => 62607794702216837
    | 20 => 67705152806106158
    | 21 => 72982732011425374
    | 22 => 78440532318174487
    | 23 => 84078553726353495
    | 24 => 89896796235962400
    | 25 => 95895259847001201
    | 26 => 102073944559469897
    | 27 => 108432850373368490
    | 28 => 114971977288696979
    | 29 => 121691325305455364
    | 30 => 128590894423643645
    | 31 => 135670684643261822
    | 32 => 142930695964309895
    | 33 => 150370928386787864
    | 34 => 157991381910695729
    | 35 => 165792056536033490
    | _  => 0
  | 7 => match s with
    |  1 => 2005291880127434
    |  2 => 4221856470377078
    |  3 => 6649693770748931
    |  4 => 9288803781242994
    |  5 => 12139186501859265
    |  6 => 15200841932597746
    |  7 => 18473770073458436
    |  8 => 21957970924441335
    |  9 => 25653444485546444
    | 10 => 29560190756773762
    | 11 => 33678209738123288
    | 12 => 38007501429595025
    | 13 => 42548065831188970
    | 14 => 47299902942905125
    | 15 => 52263012764743488
    | 16 => 57437395296704061
    | 17 => 62823050538786844
    | 18 => 68419978490991835
    | 19 => 74228179153319036
    | 20 => 80247652525768446
    | 21 => 86478398608340065
    | 22 => 92920417401033893
    | 23 => 99573708903849931
    | 24 => 106438273116788178
    | 25 => 113514110039848634
    | 26 => 120801219673031299
    | 27 => 128299602016336173
    | 28 => 136009257069763257
    | 29 => 143930184833312550
    | 30 => 152062385306984052
    | 31 => 160405858490777763
    | 32 => 168960604384693684
    | 33 => 177726622988731814
    | 34 => 186703914302892153
    | 35 => 195892478327174701
    | _  => 0
  | _ => 0

def smallCap60_6974U (a s : ℕ) : ℕ :=
  match a with
  | 2 => match s with
    |  1 => 342791797879543
    |  2 => 741598262419730
    |  3 => 1196419393620560
    |  4 => 1707255191482034
    |  5 => 2274105656004151
    |  6 => 2896970787186911
    |  7 => 3575850585030315
    |  8 => 4310745049534362
    |  9 => 5101654180699052
    | 10 => 5948577978524386
    | 11 => 6851516443010363
    | 12 => 7810469574156983
    | 13 => 8825437371964247
    | 14 => 9896419836432155
    | 15 => 11023416967560705
    | 16 => 12206428765349899
    | 17 => 13445455229799736
    | 18 => 14740496360910217
    | 19 => 16091552158681341
    | 20 => 17498622623113109
    | 21 => 18961707754205520
    | 22 => 20480807551958574
    | 23 => 22055922016372271
    | 24 => 23687051147446612
    | 25 => 25374194945181596
    | 26 => 27117353409577224
    | 27 => 28916526540633495
    | 28 => 30771714338350409
    | 29 => 32682916802727967
    | 30 => 34650133933766168
    | 31 => 36673365731465013
    | 32 => 38752612195824501
    | 33 => 40887873326844632
    | 34 => 43079149124525406
    | 35 => 45326439588866824
    | _  => 0
  | 3 => match s with
    |  1 => 673099936068487
    |  2 => 1433266147489932
    |  3 => 2280498634264333
    |  4 => 3214797396391690
    |  5 => 4236162433872004
    |  6 => 5344593746705275
    |  7 => 6540091334891502
    |  8 => 7822655198430685
    |  9 => 9192285337322826
    | 10 => 10648981751567922
    | 11 => 12192744441165975
    | 12 => 13823573406116985
    | 13 => 15541468646420951
    | 14 => 17346430162077874
    | 15 => 19238457953087754
    | 16 => 21217552019450590
    | 17 => 23283712361166382
    | 18 => 25436938978235131
    | 19 => 27677231870656837
    | 20 => 30004591038431499
    | 21 => 32419016481559117
    | 22 => 34920508200039692
    | 23 => 37509066193873224
    | 24 => 40184690463059712
    | 25 => 42947381007599157
    | 26 => 45797137827491558
    | 27 => 48733960922736916
    | 28 => 51757850293335231
    | 29 => 54868805939286502
    | 30 => 58066827860590729
    | 31 => 61351916057247913
    | 32 => 64724070529258053
    | 33 => 68183291276621151
    | 34 => 71729578299337204
    | 35 => 75362931597406214
    | _  => 0
  | 4 => match s with
    |  1 => 1003408074257432
    |  2 => 2124934032560134
    |  3 => 3364577874908105
    |  4 => 4722339601301347
    |  5 => 6198219211739858
    |  6 => 7792216706223638
    |  7 => 9504332084752689
    |  8 => 11334565347327009
    |  9 => 13282916493946599
    | 10 => 15349385524611459
    | 11 => 17533972439321588
    | 12 => 19836677238076987
    | 13 => 22257499920877656
    | 14 => 24796440487723594
    | 15 => 27453498938614802
    | 16 => 30228675273551280
    | 17 => 33121969492533028
    | 18 => 36133381595560045
    | 19 => 39262911582632332
    | 20 => 42510559453749889
    | 21 => 45876325208912715
    | 22 => 49360208848120811
    | 23 => 52962210371374177
    | 24 => 56682329778672813
    | 25 => 60520567070016718
    | 26 => 64476922245405893
    | 27 => 68551395304840337
    | 28 => 72743986248320052
    | 29 => 77054695075845036
    | 30 => 81483521787415290
    | 31 => 86030466383030813
    | 32 => 90695528862691606
    | 33 => 95478709226397669
    | 34 => 100380007474149002
    | 35 => 105399423605945604
    | _  => 0
  | 5 => match s with
    |  1 => 1333716212446376
    |  2 => 2816601917630336
    |  3 => 4448657115551878
    |  4 => 6229881806211003
    |  5 => 8160275989607711
    |  6 => 10239839665742002
    |  7 => 12468572834613876
    |  8 => 14846475496223333
    |  9 => 17373547650570373
    | 10 => 20049789297654995
    | 11 => 22875200437477200
    | 12 => 25849781070036989
    | 13 => 28973531195334360
    | 14 => 32246450813369314
    | 15 => 35668539924141851
    | 16 => 39239798527651971
    | 17 => 42960226623899673
    | 18 => 46829824212884959
    | 19 => 50848591294607827
    | 20 => 55016527869068279
    | 21 => 59333633936266313
    | 22 => 63799909496201930
    | 23 => 68415354548875130
    | 24 => 73179969094285913
    | 25 => 78093753132434278
    | 26 => 83156706663320227
    | 27 => 88368829686943758
    | 28 => 93730122203304873
    | 29 => 99240584212403570
    | 30 => 104900215714239850
    | 31 => 110709016708813713
    | 32 => 116666987196125159
    | 33 => 122774127176174188
    | 34 => 129030436648960799
    | 35 => 135435915614484994
    | _  => 0
  | 6 => match s with
    |  1 => 1664024350635320
    |  2 => 3508269802700538
    |  3 => 5532736356195651
    |  4 => 7737424011120660
    |  5 => 10122332767475565
    |  6 => 12687462625260366
    |  7 => 15432813584475063
    |  8 => 18358385645119657
    |  9 => 21464178807194146
    | 10 => 24750193070698532
    | 11 => 28216428435632813
    | 12 => 31862884901996991
    | 13 => 35689562469791064
    | 14 => 39696461139015034
    | 15 => 43883580909668899
    | 16 => 48250921781752661
    | 17 => 52798483755266319
    | 18 => 57526266830209873
    | 19 => 62434271006583323
    | 20 => 67522496284386669
    | 21 => 72790942663619911
    | 22 => 78239610144283049
    | 23 => 83868498726376083
    | 24 => 89677608409899013
    | 25 => 95666939194851839
    | 26 => 101836491081234561
    | 27 => 108186264069047180
    | 28 => 114716258158289694
    | 29 => 121426473348962104
    | 30 => 128316909641064411
    | 31 => 135387567034596613
    | 32 => 142638445529558712
    | 33 => 150069545125950706
    | 34 => 157680865823772597
    | 35 => 165472407623024384
    | _  => 0
  | 7 => match s with
    |  1 => 1994332488824265
    |  2 => 4199937687770739
    |  3 => 6616815596839423
    |  4 => 9244966216030316
    |  5 => 12084389545343418
    |  6 => 15135085584778730
    |  7 => 18397054334336251
    |  8 => 21870295794015981
    |  9 => 25554809963817920
    | 10 => 29450596843742068
    | 11 => 33557656433788426
    | 12 => 37875988733956992
    | 13 => 42405593744247768
    | 14 => 47146471464660754
    | 15 => 52098621895195948
    | 16 => 57262045035853352
    | 17 => 62636740886632965
    | 18 => 68222709447534787
    | 19 => 74019950718558818
    | 20 => 80028464699705059
    | 21 => 86248251390973508
    | 22 => 92679310792364167
    | 23 => 99321642903877036
    | 24 => 106175247725512113
    | 25 => 113240125257269400
    | 26 => 120516275499148896
    | 27 => 128003698451150601
    | 28 => 135702394113274515
    | 29 => 143612362485520639
    | 30 => 151733603567888971
    | 31 => 160066117360379513
    | 32 => 168609903862992264
    | 33 => 177364963075727225
    | 34 => 186331294998584395
    | 35 => 195508899631563773
    | _  => 0
  | _ => 0

private def checkCaseA_60 (U : ℕ) (cap : ℕ → ℕ → ℕ) (a s : ℕ) : Bool :=
  Nat.blt
    (((2 * a - 1) * (2130706434 * s)) * (179691 * 179691) +
      ((82 + 34 * (a - 1)) * s ^ 2 + 2 * (U + 34 * s) * (a - 1) * s) *
        (70105694208 * 70105694208))
    ((cap a s + 1) * (179691 * 179691))

private def checkCaseB_6974 (cap : ℕ → ℕ → ℕ) (a s : ℕ) : Bool :=
  Nat.blt
    (((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179691 * 179691) +
      ((2 * a * s) ^ 2 + a ^ 2) * (70105694208 * 179691) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (70105694208 * 70105694208))
    ((cap a s + 1) * (179691 * 179691))

private def checkAll60_6974 : Bool :=
  (List.range 6).all fun da =>
    (List.range 35).all fun ds =>
      checkCaseA_60 1040 smallCap60_6974 (da + 2) (ds + 1) &&
      checkCaseB_6974 smallCap60_6974 (da + 2) (ds + 1) &&
      checkCaseA_60 1034 smallCap60_6974U (da + 2) (ds + 1) &&
      checkCaseB_6974 smallCap60_6974U (da + 2) (ds + 1)

/-- Pure-kernel verification of BOTH Case A and Case B across ALL `2 ≤ a ≤ 7, 1 ≤ s ≤ 35`
for BOTH `smallCap60_6974` (`U = 1,040`) and `smallCap60_6974U` (`U = 1,034`), plus
`smallCap60_6974 7 35 = 195892478327174701` (`71.24%` of `274,980,728,111,395,087`)! -/
theorem cert_smallCap60_6974_all :
    checkAll60_6974 = true ∧
    smallCap60_6974 2 14 = 9921991749472883 ∧
    smallCap60_6974 7 35 = 195892478327174701 ∧
    smallCap60_6974U 7 35 = 195508899631563773 ∧
    1000 * smallCap60_6974 7 35 < 713 * 274980728111395087 := by
  decide +kernel

end Koala6974.Order2Small
