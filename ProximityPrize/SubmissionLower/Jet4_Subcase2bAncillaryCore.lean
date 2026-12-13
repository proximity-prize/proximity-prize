import ProximityPrize.SubmissionLower.JetShadow
import ProximityPrize.SubmissionLower.Chain
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsC
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncAux

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

/-!
# 100%-Sound 69.76 Ancillary Building Blocks & Tile Dispatchers (`Jet4_Subcase2bAncillaryCore`)

Provides all modular helper theorems consumed by `Jet4_Subcase2bAncillary`:
1. `minPrimes_card_le_mul_b`: Bézout card bound `(intersectionIdeal f Q).minimalPrimesFinset.card ≤ b(f) * b(Q)`.
2. `w17_extract_24K22_with_200_6976`: exact `∑ W17(fs) + ∑ W17(K_200) ≤ 524` extraction at `layerNeed24000_6976`.
3. `isKeptFactor_prod`, `kept_g230_prod_w17_le` (`≤ 229`), `kept_pr0_prod_w17_le` (`≤ 81`),
   `kept_p8k60_prod_w17_le` (`≤ 156`), and `isPers24B_of_kept_24K1` + `exists_Q_of_not_kept_24K1`.
4. `g230_bvp_out_factor_bound_76` (pure BVP matching `g230BvpOutCost`, returning `S_keep` card bound).
5. `g230_enx_sound_factor_bound_76` (ENX matching `g230EnxSoundCost`, with `Γ_sing`, `Γ_ni`, `Γ_prCut`, `Γ_cont`, `Γ_enx`).
6. Tile dispatchers: `g230_dispatch_p8k60`, `g230_dispatch_pr0`, `g230_dispatch_pnp`, `g230_dispatch_np`.
-/

namespace Koala6978.Jet4.Subcase2bAncillaryCore

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape InBox extend shape atJet OrderAt)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal
  divisorIdeal cycleLength markIdeal)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 bjhLiftedCap)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000 jetColumns24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight MemSymbolicPower
  r7_symbolic_power_weight_bound_K1p)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen shape4_toGen
  height_comap_genToGeo_eq orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mem_symPow
  orderAtPrimeGen_mul)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4 checkFactorFailBox4Weff
  not_isKeptFactor_of_box4Ub_lt)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont bkk_4cut_gen_5D_bvp_cov bkk_4cut_gen_5D_enext_cov)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast cdivNat bvpTerm enxTerm mainSharedCostBvp
  mainSharedCostEnx w17RectLb)
open Koala6978.Jet4.Subcase2bSing (exists_bank_cut_Weff exists_bank_cut_of_not_kept
  not_orderAt_two_of_separant_ne_zero clearDenom_genJets
  pure_sing_bound_77 continued_marks_sing_bound_77)
open Koala6978.Jet4.Subcase2bSingRung (box4Finset_subset_jetColumns24000 not_isGeoKeptSurface_cut_rung
  w17_div_lower_bound)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncAux (isPers24B_of_kept_PR0)
open Koala6978.Jet4.Subcase2bAncillaryDefs
open scoped BigOperators Classical

/-! ### Section 1: Elementary Algebraic & Bézout Helpers -/

private theorem genToGeo_toGen_core (P : Row 4) : genToGeo (toGen P) = toGeneric P :=
  MvPolynomial.map_map _ _ P

private theorem toGen_injective_core : Function.Injective toGen :=
  MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)

private theorem not_dvd_separant_core {F : Row 4} (hF : Irreducible F)
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p) : ¬ F ∣ separant F := by
  intro ⟨Q, hQ⟩
  have hne : separant F ≠ 0 := by
    intro h0
    have hneF : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF.ne_zero
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup F.support hneF (fun u : Fin 4 →₀ ℕ => u 3)
    have ht_eq : m 3 = (shape F).t := by
      change m 3 = F.degreeOf 3; rw [MvPolynomial.degreeOf_eq_sup]; exact hm_eq.symm
    have hcoeff : (separant F).coeff (m - Finsupp.single (3 : Fin 4) 1) = (m 3 : Polynomial Geom) * F.coeff m := by
      change (MvPolynomial.pderiv (3 : Fin 4) F).coeff (m - Finsupp.single (3 : Fin 4) 1) = _
      rw [MvPolynomial.coeff_pderiv]
      have hadd : m - Finsupp.single (3 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 1 = m := by
        ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hi : (3 : Fin 4) = i
        · subst hi; simp only [↓reduceIte]; omega
        · simp only [hi, ↓reduceIte, Nat.sub_zero, add_zero]
      have hval : ((m - Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) + 1 = m 3 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [hadd, ← Nat.cast_add_one, hval, mul_comm]
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
    have hcp : CharP (Polynomial Geom) K1.p :=
      charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
    have hm3_ne : (m 3 : Polynomial Geom) ≠ 0 := by
      intro hc
      have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m 3)).mp hc
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    exact (mul_ne_zero hm3_ne (MvPolynomial.mem_support_iff.mp hm)) hcoeff.symm
  have hQ0 : Q ≠ 0 := fun h0 => hne (by rw [hQ, h0, mul_zero])
  have hsh := shape4_mul_eq (k := GenericField)
    (fun h => hF.ne_zero (toGen_injective_core (h.trans (map_zero _).symm)))
    (fun h => hQ0 (toGen_injective_core (h.trans (map_zero _).symm)))
  rw [← map_mul, ← hQ, shape4_toGen, shape4_toGen, shape4_toGen] at hsh
  have hsep_t : (shape (separant F)).t < (shape F).t := by
    change (MvPolynomial.pderiv (3 : Fin 4) F).degreeOf 3 < F.degreeOf 3
    have hsup_le : (MvPolynomial.pderiv (3 : Fin 4) F).support.sup (fun s => s 3) ≤ F.degreeOf 3 - 1 := by
      refine Finset.sup_le fun m hm => ?_
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ F.support := by
        rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, zero_mul])
      have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm'
      rw [Finsupp.add_apply, Finsupp.single_eq_same, ← MvPolynomial.degreeOf_eq_sup] at hle
      omega
    have ht1' : 0 < F.degreeOf 3 := ht1
    rw [MvPolynomial.degreeOf_eq_sup]
    exact lt_of_le_of_lt hsup_le (Nat.sub_lt ht1' Nat.one_pos)
  omega

private theorem isRelPrime_toGeneric_core {F Q : Row 4} (hF : Irreducible F) (hndvd : ¬ F ∣ Q) :
    IsRelPrime (toGeneric F) (toGeneric Q) := by
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
    (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
  intro r hrf hrq hr
  obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
  have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
    apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
  rcases hF.dvd_iff.mp (had hrf) with hu | hass
  · exact ha.not_isUnit hu
  · exact hndvd (hass.dvd.trans (had hrq))

theorem minPrimes_card_le_mul_b {f Q : Row 4} (hf : Irreducible f)
    (htop : 0 < (shape f).t) (hQ : ¬ f ∣ Q) :
    (intersectionIdeal f Q).minimalPrimesFinset.card ≤ (shape f).b * (shape Q).b := by
  classical
  have hcb := Koala6978.Jet4.Descent.cutCycle_bounds_77 hf htop hQ
  have hsum1 : ((intersectionIdeal f Q).minimalPrimesFinset.card : ℚ) ≤
      ∑ P ∈ (intersectionIdeal f Q).minimalPrimesFinset,
        (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℚ) * affineDegree P := by
    have hcard_eq : ((intersectionIdeal f Q).minimalPrimesFinset.card : ℚ) =
        ∑ _P ∈ (intersectionIdeal f Q).minimalPrimesFinset, (1 : ℚ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum fun P hP => ?_
    have hPm := Ideal.mem_minimalPrimesFinset.mp hP
    have hspec := hcb.1 P hPm
    have hdeg1 : (1 : ℚ) ≤ affineDegree P :=
      K1_13_6_3_6.degree_at_least_one P hPm.isPrime.ne_top hspec.1
    have hlt_top : cycleLength (intersectionIdeal f Q) P hPm.isPrime < ⊤ :=
      lt_of_le_of_lt hspec.2.2 (ENat.natCast_lt_top _)
    have hcw1 : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal f Q) P := by
      have hen : (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℕ∞) =
          cycleLength (intersectionIdeal f Q) P hPm.isPrime := by
        simp only [K1_13_6_3.cycleWeight, dite_eq_left hPm.isPrime]
        exact ENat.natCast_toNat (ne_top_of_lt hlt_top)
      have : (1 : ℕ∞) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℕ∞) := by
        rw [hen]; exact hspec.2.1
      exact_mod_cast this
    have hcw1q : (1 : ℚ) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℚ) := by
      exact_mod_cast hcw1
    simpa using mul_le_mul hcw1q hdeg1 zero_le_one (by positivity)
  exact_mod_cast hsum1.trans hcb.2

theorem orderAt_one_of_atJet_zero_core {P : Row 4} {S : Polynomial Geom}
    (h0 : atJet P S = 0) : OrderAt P S 1 := fun m hm => by
  by_contra hlt
  have hm0 : m = 0 := by
    ext i; by_contra hi
    have : 1 ≤ m.sum fun _ c => c := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact (Nat.pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    omega
  subst hm0
  have hev : atJet P S = (K1_13.shiftJet P S).coeff 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    clear h0 hm hlt
    induction P using MvPolynomial.induction_on with
    | C c => simp [K1_13.shiftJet, atJet]
    | add p q ihp ihq =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢
      rw [ih]
  exact MvPolynomial.mem_support_iff.mp hm (hev ▸ h0)

private theorem inBox_of_supp_eq_core {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {r : ℕ} (hr : r ∈ Finset.Icc 1 B.maxOrder)
    {P : GenJets} (hPU : P ∈ B.U r) {Q : Row 4} (hsupp : Q.support = P.support) :
    InBox (shape Q) B.box := by
  refine ⟨?_, ?_, ?_⟩
  · change Q.totalDegree ≤ B.box.b
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).1
  · change K1_13.indexDegree Q ≤ B.box.j
    unfold K1_13.indexDegree
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).2.1
  · change Q.degreeOf 3 ≤ B.box.t
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).2.2


open Koala6978.Jet4.Subcase2bSound (symPowSubmodule)
open Koala6978.Jet4.Subcase2bSound24k (jetSubmodule24000 jetSubmodule24000_finite jetSubmodule24000_finrank)
open Koala6978.Jet4.Subcase2bBoxUb (box4Ub)

set_option maxHeartbeats 8000000
private theorem foldl_range_add_core (g : ℕ → ℕ) (a0 : ℕ) :
    ∀ n, (List.range n).foldl (fun acc i => acc + g i) a0 = a0 + ∑ i ∈ Finset.range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_range_add_core g a0 n, Finset.sum_range_succ, Nat.add_assoc]

private def w17Radius (B J H : ℕ) : ℕ := (2 * (B + 7 * J)) / (525-H) + 1

private def w17Pay (B J H a : ℕ) : ℕ :=
  let L := w17Radius B J H
  let d := L * (L+1)
  ((d - a * (a+1)) * box4Ub B J 4320) / d

private def w17Blk (b j H t : ℕ) : ℕ :=
  let a := 7*t+1
  let e := a-193
  w17Pay (32160-e*b) (13920-e*j) H a

private def w17Cost (b j H : ℕ) : ℕ :=
  (List.range 87).foldl (fun v t => v + 7 * w17Blk b j H t) (7 * 1911342284634230)

private theorem w17Tiles {x y : ℕ} (hx : 1 ≤ x) (hy : 3 ≤ y) (hm : x + 7*y ≤ 81) :
    ∃ b j H, b ≤ x ∧ j ≤ y ∧ x + 7*y ≤ H ∧ H ≤ 81 ∧ w17Cost b j H < 652347338452745675 := by
  have ht :
      (27 ≤ x ∧ 3 ≤ y ∧ x + 7*y ≤ 80) ∨
      (5 ≤ x ∧ 7 ≤ y ∧ x + 7*y ≤ 81) ∨
      (12 ≤ x ∧ 4 ≤ y ∧ x + 7*y ≤ 60) ∨
      (2 ≤ x ∧ 5 ≤ y ∧ x + 7*y ≤ 52) ∨
      (7 ≤ x ∧ 3 ≤ y ∧ x + 7*y ≤ 40) ∨
      (1 ≤ x ∧ 8 ≤ y ∧ x + 7*y ≤ 81) ∨
      (17 ≤ x ∧ 5 ≤ y ∧ x + 7*y ≤ 81) ∨
      (2 ≤ x ∧ 3 ≤ y ∧ x + 7*y ≤ 32) ∨
      (11 ≤ x ∧ 3 ≤ y ∧ x + 7*y ≤ 48) ∨
      (1 ≤ x ∧ 4 ≤ y ∧ x + 7*y ≤ 36) ∨
      (1 ≤ x ∧ 6 ≤ y ∧ x + 7*y ≤ 56) ∨
      (28 ≤ x ∧ 3 ≤ y ∧ x + 7*y ≤ 81) ∨
      (1 ≤ x ∧ 3 ≤ y ∧ x + 7*y ≤ 22) := by omega
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    exact ⟨_, _, _, h.1, h.2.1, h.2.2, by decide, by decide +kernel⟩

private theorem w17Shadow (B J H a k : ℕ) (hB : B ≤ 32160) (hJ : J ≤ 13920) (hH : H ≤ 81)
    (n : ℕ → ℕ) (hreg : Koala6977.Shadow.Regular n) (hn : Antitone n)
    (hn0 : n 0 ≤ box4Ub B J 4320) (hzero : n (w17Radius B J H) = 0) (ha : a ≤ k) :
    n k ≤ w17Pay B J H a := by
  let L := w17Radius B J H
  have hL : L ≤ 605 := by
    have hu : 2 * (B + 7 * J) / (525-H) < 605 := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 525-H)).mpr
      omega
    dsimp only [L, w17Radius]
    omega
  by_cases hl : L ≤ a
  · exact (hn (hl.trans ha)).trans (hzero.le.trans (Nat.zero_le _))
  have hc : Koala6977.Shadow.Curved (fun i => (n i : ℤ)) 0 L :=
    fun i hi hi' => hreg i hi (by omega)
  have hch := Koala6977.Shadow.chord _ hc a (Nat.zero_le _) (by omega)
  have hz : n L = 0 := hzero
  simp only [Koala6977.Shadow.t, hz, Nat.cast_zero, zero_mul, sub_zero, mul_zero, add_zero] at hch
  have had : a * (a+1) ≤ L * (L+1) := Nat.mul_le_mul (by omega) (by omega)
  have hpos : 0 < L * (L+1) := Nat.mul_pos (by omega) (by omega)
  refine (hn ha).trans ((Nat.le_div_iff_mul_le hpos).mpr ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left _ hn0)
  apply Int.ofNat_le.mp
  rw [mul_comm (n a), Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub had]
  push_cast
  exact hch

private theorem w17_sum_bound (b j H R : ℕ) (d : ℕ → ℕ)
    (hcost : w17Cost b j H < 652347338452745675)
    (hlo_d : ∀ i ∈ Finset.Icc 1 R, d i ≤ 1911342284634230)
    (htail : ∀ i ∈ Finset.Icc 617 R, d i = 0)
    (hblk : ∀ i ∈ Finset.Icc 8 R, ∀ t, 7*t+1 ≤ i-7 → d i ≤ w17Blk b j H t) :
    ∑ i ∈ Finset.Icc 1 R, d i < 652347338452745675 := by
  have hlo : ∑ i ∈ Finset.Icc 1 (min R 7), d i ≤ 7 * 1911342284634230 := by
    calc _ ≤ ∑ _i ∈ Finset.Icc 1 (min R 7), 1911342284634230 := by
            refine Finset.sum_le_sum fun i hi => hlo_d i ?_
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
              (Finset.mem_Icc.mp hi).2.trans (min_le_left _ _)⟩
         _ ≤ 7 * 1911342284634230 := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (by omega)
  have hmid : ∑ i ∈ Finset.Icc 8 (min R 616), d i ≤
      ∑ z ∈ Finset.range 87 ×ˢ Finset.range 7, w17Blk b j H z.1 := by
    refine Finset.sum_le_sum_of_injOn (fun i => ((i-8)/7, (i-8)%7)) ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
    · intro i hi k hk eq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hk
      have h1 : (i-8)/7 = (k-8)/7 := congrArg Prod.fst eq
      have h2 : (i-8)%7 = (k-8)%7 := congrArg Prod.snd eq
      omega
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_Icc, Finset.mem_product, Finset.mem_range] at hi ⊢
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      exact hblk i (Finset.mem_Icc.mpr (by omega)) ((i-8)/7) (by omega)
  rw [Finset.sum_product] at hmid
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hmid
  unfold w17Cost at hcost
  rw [foldl_range_add_core (fun t => 7 * w17Blk b j H t)] at hcost
  have hzero : ∑ i ∈ Finset.Icc 617 R, d i = 0 := Finset.sum_eq_zero htail
  have hhi : ∑ i ∈ Finset.Icc 8 R, d i ≤
      ∑ i ∈ Finset.Icc 8 (min R 616), d i := by
    have hcover : Finset.Icc 8 R ⊆ Finset.Icc 8 (min R 616) ∪ Finset.Icc 617 R := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_Icc] at hi ⊢
      omega
    have hfull : ∑ i ∈ Finset.Icc 8 R, d i ≤
        ∑ i ∈ Finset.Icc 8 (min R 616) ∪ Finset.Icc 617 R, d i := Finset.sum_le_sum_of_subset hcover
    have hsplit := Finset.sum_union_inter (s₁ := Finset.Icc 8 (min R 616)) (s₂ := Finset.Icc 617 R) (f := d)
    omega
  have hcover : Finset.Icc 1 R ⊆ Finset.Icc 1 (min R 7) ∪ Finset.Icc 8 R := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_Icc] at hi ⊢
    omega
  have hfull : ∑ i ∈ Finset.Icc 1 R, d i ≤
      ∑ i ∈ Finset.Icc 1 (min R 7) ∪ Finset.Icc 8 R, d i := Finset.sum_le_sum_of_subset hcover
  have hsplit := Finset.sum_union_inter (s₁ := Finset.Icc 1 (min R 7)) (s₂ := Finset.Icc 8 R) (f := d)
  omega

private theorem w17_rank_cap (R : ℕ) (d n : ℕ → ℕ)
    (hreg : Koala6977.Shadow.Regular n) (hn : Antitone n)
    (hn0 : n 0 ≤ 1911342284634230) (hzero : n 494 = 0)
    (hlo_d : ∀ i ∈ Finset.Icc 1 R, d i ≤ 1911342284634230)
    (hhi_d : ∀ i ∈ Finset.Icc 8 R, d i ≤ n (i - 7)) :
    ∑ i ∈ Finset.Icc 1 R, d i < 652347338452745675 := by
  let xs : List (ℕ × ℕ) := [(494, 0)]
  have hx : ∀ p ∈ xs, n p.1 ≤ p.2 := by
    intro p hp
    have : p = (494, 0) := List.mem_singleton.mp hp
    subst p
    exact hzero.le
  have hc : Koala6977.Shadow.bill 0 1911342284634230 xs < Koala6977.Shadow.limit := by
    unfold xs
    decide
  have hcost : 7 * 1911342284634230 + Koala6977.Shadow.bill 0 1911342284634230 xs <
      652347338452745675 := by
    unfold xs
    decide
  have hsum := Koala6977.Shadow.chain_aux n hreg hn (R+1) xs hn0 hx hc
  rw [Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  have hlo : ∑ i ∈ Finset.Icc 1 (min R 7), d i ≤ 7 * 1911342284634230 := by
    calc _ ≤ ∑ _i ∈ Finset.Icc 1 (min R 7), 1911342284634230 := by
            refine Finset.sum_le_sum fun i hi => hlo_d i ?_
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
              (Finset.mem_Icc.mp hi).2.trans (min_le_left _ _)⟩
         _ ≤ 7 * 1911342284634230 := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (by omega)
  have hhi : ∑ i ∈ Finset.Icc 8 R, d i ≤ ∑ i ∈ Finset.range (R+1), n i := by
    refine Finset.sum_le_sum_of_injOn (fun i => i - 7) ?_ ?_ hhi_d (fun _ _ _ => Nat.zero_le _)
    · intro i hi j hj he
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
      change i - 7 = j - 7 at he
      omega
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨_, hj'⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
  have hcover : Finset.Icc 1 R ⊆ Finset.Icc 1 (min R 7) ∪ Finset.Icc 8 R := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_Icc] at hi ⊢
    omega
  have hfull : ∑ i ∈ Finset.Icc 1 R, d i ≤
      ∑ i ∈ Finset.Icc 1 (min R 7) ∪ Finset.Icc 8 R, d i := Finset.sum_le_sum_of_subset hcover
  have hsplit := Finset.sum_union_inter (s₁ := Finset.Icc 1 (min R 7)) (s₂ := Finset.Icc 8 R) (f := d)
  omega



open Koala6978.Jet4.Subcase2bCore (Box4Submodule mem_box4Submodule_iff Box4Support)
open Koala6978.Jet4.Subcase2bBoxUb (box4Finset mem_box4Finset_of_mem_support
  finrank_box4Submodule_le_box4Ub shape4_pow_eq)

/-- Charge a layer after division by a fixed factor. The coefficient at the
    left endpoint a dominates all later ranks in the same rectangle. -/
private theorem w17BoxTransfer [CharP GenericField K1.p]
    {T : Finset (Ideal GeoJets)} (hZ : ∀ zJet ∈ T, zJet.IsPrime)
    (ht : ∀ zJet ∈ T, zJet.height = 2) (hP : ∀ zJet ∈ T, (zJet.comap genToGeo).IsPrime)
    (B J H a k : ℕ) (hB : B ≤ 32160) (hJ : J ≤ 13920) (hH : H ≤ 81) (ha : a ≤ k)
    (hmin : ∀ g ∈ (⨅ zJet ∈ T, zJet.comap genToGeo), g ≠ 0 →
      525-H ≤ linWeight 1 7 0 (shape4 g))
    (V : Submodule GenericField GenJets) (P : GenJets)
    (hqu : ∀ f ∈ V, f ≠ 0 → ∃ q : GenJets,
      q ∈ Box4Submodule GenericField B J 4320 ∧
      q ∈ symPowSubmodule T (fun zJet => zJet.comap genToGeo) hP k ∧ P * q = f) :
    Module.finrank GenericField V ≤ w17Pay B J H a := by
  classical
  let U := Box4Submodule GenericField B J 4320
  let W : ℕ → Submodule GenericField GenJets := fun i =>
    U ⊓ symPowSubmodule T (fun zJet => zJet.comap genToGeo) hP i
  let n : ℕ → ℕ := fun i => Module.finrank GenericField (W i)
  have hfin : (Box4Support B J 4320).Finite :=
    (box4Finset B J 4320).finite_toSet.subset
      (fun m hm => Finset.mem_coe.mpr (mem_box4Finset_of_mem_support hm))
  haveI : Module.Finite GenericField U := MvPolynomial.restrictSupport_finite hfin
  haveI hWF (i : ℕ) : Module.Finite GenericField (W i) :=
    Submodule.finiteDimensional_of_le (show W i ≤ U from inf_le_left)
  have hmem : ∀ f : GenJets, f ∈ U ↔ f.support ⊆ hfin.toFinset := by
    intro f
    change f ∈ MvPolynomial.restrictSupport GenericField (Box4Support B J 4320) ↔ _
    rw [MvPolynomial.mem_restrictSupport_iff]
    simp only [Set.subset_def, Finset.subset_iff, Finset.mem_coe, hfin.mem_toFinset]
  have hdown : ∀ x ∈ hfin.toFinset, ∀ y, y ≤ x → y ∈ hfin.toFinset := by
    intro x hx y hy
    rw [hfin.mem_toFinset] at hx ⊢
    refine ⟨le_trans ?_ hx.1, le_trans ?_ hx.2.1, (hy 3).trans hx.2.2⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.sum_le_sum fun i _ => hy i
    · rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hy i)
  have hdeg : ∀ f : GenJets, f.support ⊆ hfin.toFinset → f.totalDegree ≤ 32160 :=
    fun f hf => (mem_box4Submodule_iff.mp ((hmem f).mpr hf)).1.trans hB
  have hreg : Koala6977.Shadow.Regular n :=
    Koala6977.JetShadow.regularOnJets hZ ht hP hfin.toFinset hdown hdeg U hmem
  have hn : Antitone n := by
    intro i j hij
    change Module.finrank GenericField (W j) ≤ Module.finrank GenericField (W i)
    apply Submodule.finrank_mono
    unfold W
    refine inf_le_inf_left _ ?_
    intro f hf zJet hZ'
    have ht' := hf zJet hZ'
    unfold MemSymbolicPower at ht' ⊢
    exact Ideal.pow_le_pow_right hij ht'
  have hn0 : n 0 ≤ box4Ub B J 4320 :=
    (Submodule.finrank_mono (show W 0 ≤ U from inf_le_left)).trans
      (finrank_box4Submodule_le_box4Ub _ _ _)
  have hz : n (w17Radius B J H) = 0 := by
    have hbot : W (w17Radius B J H) = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      rw [Submodule.mem_bot]
      by_contra hf0
      have hr7 := r7_symbolic_power_weight_bound_K1p (k := GenericField) T
        (fun zJet => zJet.comap genToGeo) hP
        (fun zJet hZ' => by rw [height_comap_genToGeo_eq (hZ zJet hZ'), ht zJet hZ'])
        (W_b := 1) (W_j := 7) (W_t := 0) (C_W := 525-H) (r := w17Radius B J H)
        hmin hf0 (fun zJet hZ' => hf.2 zJet hZ')
      obtain ⟨hb, hj, _⟩ := mem_box4Submodule_iff.mp hf.1
      have hl : 2 * (B + 7 * J) < w17Radius B J H * (525-H) := by
        rw [mul_comm (w17Radius B J H)]
        exact Nat.lt_mul_div_succ _ (by omega)
      unfold linWeight at hr7
      omega
    change Module.finrank GenericField (W _) = 0
    rw [hbot, finrank_bot]
  let mulP : GenJets →ₗ[GenericField] GenJets := LinearMap.mul GenericField GenJets P
  have hsub : V ≤ (W k).map mulP := by
    intro f hf
    by_cases hf0 : f = 0
    · rw [hf0]
      exact Submodule.zero_mem _
    obtain ⟨q, hq, hq', he⟩ := hqu f hf hf0
    exact ⟨q, ⟨hq, hq'⟩, he⟩
  exact (Submodule.finrank_mono hsub).trans ((Submodule.finrank_map_le mulP (W k)).trans
    (w17Shadow B J H a k hB hJ hH n hreg hn hn0 hz ha))


theorem w17_extract_24K22_with_200_6976 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K22 B_24K200 : Bank4Data Γ s)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩)
    (h22_cols : B_24K22.cols = jetColumns24000)
    (h22_need : B_24K22.layerNeed = layerNeed24000_6976)
    (h22_sh : B_24K22.shift = 7)
    (h200_sh : B_24K200.shift = 200)
    (h_same_U : ∀ r, B_24K22.U r = B_24K200.U r)
    (h_same_max : B_24K22.maxOrder = B_24K200.maxOrder)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K22 ZP)
    (K_200 : List (Row 4))
    (hK_irr : ∀ F ∈ K_200, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_200.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_200, IsKeptFactor B_24K200 (toGen F))
    (hK_disj : ∀ F ∈ K_200, ∀ ZP ∈ T, toGeneric F ∉ ZP)
    (hK_t : ∀ F ∈ K_200, 1 ≤ (shape F).t)
    (hW200_hi : (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 81) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 524 ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  let W_200 := (K_200.map fun F => linWeight 1 7 0 (shape F)).sum
  let K_gen := K_200.map toGen
  have hK_gen_irr : ∀ p ∈ K_gen, Irreducible p := fun p hp => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact (hK_irr F hF).2
  have hK_gen_pw : K_gen.Pairwise fun A B => ¬ Associated A B := List.pairwise_map.mpr hK_pw
  have hK_prod_dvd : ∀ k, ∀ f, (∀ F ∈ K_200, (toGen F) ^ k ∣ f) → (K_gen.map (fun p => p ^ k)).prod ∣ f := by
    intro k f hdvd
    have haux : ∀ l : List GenJets, (∀ p ∈ l, Irreducible p) → l.Pairwise (fun A B => ¬ Associated A B) →
        (∀ p ∈ l, p ^ k ∣ f) → (l.map (fun p => p ^ k)).prod ∣ f := by
      intro l; induction l with
      | nil => intro _ _ _; simp
      | cons a tl ih =>
        intro hi hpw hd
        rw [List.pairwise_cons] at hpw
        rw [List.map_cons, List.prod_cons]
        have ha : Irreducible a := hi a List.mem_cons_self
        have hda : a ^ k ∣ f := hd a List.mem_cons_self
        have hdtl : (tl.map (fun p => p ^ k)).prod ∣ f :=
          ih (fun p hp => hi p (List.mem_cons_of_mem _ hp)) hpw.2 (fun p hp => hd p (List.mem_cons_of_mem _ hp))
        have hcop : IsRelPrime (a ^ k) (tl.map (fun p => p ^ k)).prod := by
          have hrel_list : ∀ ls : List GenJets, (∀ q ∈ ls, IsRelPrime a q) → IsRelPrime a ls.prod := by
            intro ls; induction ls with
            | nil => intro _; exact isRelPrime_one_right
            | cons x xs ihx =>
              intro h; rw [List.prod_cons]
              exact (h x List.mem_cons_self).mul_right (ihx fun y hy => h y (List.mem_cons_of_mem _ hy))
          refine IsRelPrime.pow_left (hrel_list _ fun q hq => ?_)
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
          exact IsRelPrime.pow_right (ha.isRelPrime_iff_not_dvd.mpr fun hab =>
            hpw.1 b hb (associated_of_dvd_dvd hab (ha.dvd_symm (hi b (List.mem_cons_of_mem _ hb)) hab)))
        exact hcop.mul_dvd hda hdtl
    exact haux K_gen hK_gen_irr hK_gen_pw (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hdvd F hF)
  have hshape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen (1 : Row 4) := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
  have hK_prod_w : ∀ k, (K_gen.map (fun p => p ^ k)).prod ≠ 0 ∧
      linWeight 1 7 0 (shape4 (K_gen.map (fun p => p ^ k)).prod) = k * W_200 := fun k => by
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, Irreducible (toGen F)) →
        ((l.map toGen).map (fun p => p ^ k)).prod ≠ 0 ∧
        linWeight 1 7 0 (shape4 ((l.map toGen).map (fun p => p ^ k)).prod) =
          k * (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro l; induction l with
      | nil => intro _; simp [hshape4_one, linWeight]
      | cons F tl ih =>
        intro hi
        have hF_irr := hi F List.mem_cons_self
        have htl := ih (fun G hG => hi G (List.mem_cons_of_mem _ hG))
        rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
        refine ⟨mul_ne_zero (pow_ne_zero k hF_irr.ne_zero) htl.1, ?_⟩
        have hmul := shape4_mul_eq (pow_ne_zero k hF_irr.ne_zero) htl.1
        have hpow : ∀ n, (shape4 ((toGen F) ^ n)).b = n * (shape4 (toGen F)).b ∧
            (shape4 ((toGen F) ^ n)).j = n * (shape4 (toGen F)).j := by
          intro n; induction n with
          | zero => simp [hshape4_one]
          | succ m ihm =>
            rw [pow_succ]; have hm := shape4_mul_eq (pow_ne_zero m hF_irr.ne_zero) hF_irr.ne_zero
            rw [hm.1, hm.2.1, ihm.1, ihm.2]; constructor <;> ring
        have hp := hpow k; have hshF := shape4_toGen F
        unfold linWeight at htl ⊢; rw [hmul.1, hmul.2.1, hp.1, hp.2, hshF]; linarith
    exact haux K_200 (fun F hF => (hK_irr F hF).2)
  have hK_prod_notMem : ∀ k, ∀ ZP ∈ T, (K_gen.map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
    intro k ZP hZP hmem
    have hZp : (ZP.comap genToGeo).IsPrime := by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, toGeneric F ∉ ZP) →
        ((l.map toGen).map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
      intro l; induction l with
      | nil => intro _; simp only [List.map_nil, List.prod_nil]; exact hZp.one_notMem
      | cons F tl ih =>
        intro hnot hm
        rw [List.map_cons, List.map_cons, List.prod_cons] at hm
        rcases hZp.mem_or_mem hm with hF | htl
        · exact hnot F List.mem_cons_self (by simpa [genToGeo_toGen_core] using hZp.mem_of_pow_mem k hF)
        · exact ih (fun G hG => hnot G (List.mem_cons_of_mem _ hG)) htl
    exact haux K_200 (fun F hF => hK_disj F hF ZP hZP) hmem
  let P := K_gen.prod
  have hpow (i : ℕ) : (K_gen.map (fun p => p ^ i)).prod = P ^ i := by
    have haux (xs : List GenJets) : (xs.map (fun p => p ^ i)).prod = xs.prod ^ i := by
      induction xs with
      | nil => simp
      | cons x xs ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, mul_pow]
    exact haux K_gen
  have hPspec : P ≠ 0 ∧ linWeight 1 7 0 (shape4 P) = W_200 := by
    have ht := hK_prod_w 1
    rwa [hpow, pow_one, one_mul] at ht
  have hPsize (hw : W_200 ≠ 0) : 1 ≤ (shape4 P).b ∧ 3 ≤ (shape4 P).j := by
    obtain ⟨F, hF⟩ : ∃ F, F ∈ K_200 := by
      cases h : K_200 with
      | nil => exact (hw (by simp [W_200, h])).elim
      | cons F G => exact ⟨F, List.mem_cons_self⟩
    have hdiv : toGen F ∣ P := by
      have hmem : toGen F ∈ K_gen := List.mem_map.mpr ⟨F, hF, rfl⟩
      exact List.dvd_prod hmem
    obtain ⟨q, hq⟩ := hdiv
    have hq0 : q ≠ 0 := fun h => hPspec.1 (by rw [hq, h, mul_zero])
    have ht : 1 ≤ (shape4 P).t := by
      rw [hq, (shape4_mul_eq (hK_irr F hF).2.ne_zero hq0).2.2, shape4_toGen]
      exact (hK_t F hF).trans (Nat.le_add_right _ _)
    have h1 := shape4_three_t_le_j P
    have h2 := shape4_j_le_two_b_add_t P
    omega
  let cols := jetColumns24000
  have hZ : ∀ zJet ∈ T, zJet.IsPrime := fun zJet hZ => (hT zJet hZ).1
  have hP : ∀ zJet ∈ T, (zJet.comap genToGeo).IsPrime := fun zJet hZ' => by
    haveI := hZ zJet hZ'
    exact Ideal.IsPrime.comap genToGeo
  have ht : ∀ zJet ∈ T, zJet.height = 2 := fun zJet hZ' => (hT zJet hZ').2.1
  let J : ℕ → Submodule GenericField GenJets := fun r =>
    jetSubmodule24000 GenericField ⊓ symPowSubmodule T (fun zJet => zJet.comap genToGeo) hP r
  let n : ℕ → ℕ := fun r => Module.finrank GenericField ↥(J r)
  have hreg : Koala6977.Shadow.Regular n :=
    Koala6977.JetShadow.regularJets hZ ht hP
  have hjet_eq : jetSubmodule24000 GenericField =
      MvPolynomial.restrictSupport GenericField (cols : Set JetExp) := by
    have heq : Koala6978.Jet4.Row4Bank24000.jetExponents24000 = (cols : Set JetExp) := by
      ext m; simp [cols, jetColumns24000]
    unfold jetSubmodule24000
    rw [heq]
  haveI : Module.Finite GenericField (jetSubmodule24000 GenericField) :=
    jetSubmodule24000_finite
  haveI hJF (i : ℕ) : Module.Finite GenericField (J i) :=
    Submodule.finiteDimensional_of_le (show J i ≤ jetSubmodule24000 GenericField from inf_le_left)
  have hn : Antitone n := by
    intro i j hij
    change Module.finrank GenericField (J j) ≤ Module.finrank GenericField (J i)
    apply Submodule.finrank_mono
    unfold J
    refine inf_le_inf_left _ ?_
    intro f hf zJet hZ'
    have ht' := hf zJet hZ'
    unfold MemSymbolicPower at ht' ⊢
    exact Ideal.pow_le_pow_right hij ht'
  have hn0 : n 0 ≤ symCount24000 := by
    calc n 0 ≤ Module.finrank GenericField (jetSubmodule24000 GenericField) :=
          Submodule.finrank_mono (show J 0 ≤ _ from inf_le_left)
      _ = symCount24000 := jetSubmodule24000_finrank
  have hcap (r : ℕ) (hr : r ∈ Finset.Icc 1 B_24K22.maxOrder) :
      B_24K22.U r ≤ jetSubmodule24000 GenericField := by
    rw [hjet_eq]
    intro f hf
    rw [MvPolynomial.mem_restrictSupport_iff]
    intro u hu
    change u ∈ jetColumns24000
    rw [← h22_cols]
    exact B_24K22.hsupp r hr f hf hu
  have hex_g : ∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) + W_200 ≤ 524 := by
    by_contra hno
    push Not at hno
    have hw : W_200 ≤ 81 := hW200_hi
    have hmin (H : ℕ) (hH : W_200 ≤ H) : ∀ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo), g ≠ 0 →
        525-H ≤ linWeight 1 7 0 (shape4 g) := by
      intro g hg hg0
      have := hno g hg0 hg
      omega
    have hz (L H : ℕ) (hH : W_200 ≤ H) (hL : 259200 < L * (525-H)) : n L = 0 := by
      have hbot : J L = ⊥ := by
        rw [eq_bot_iff]
        intro f hf
        by_contra hfail
        have hf0 : f ≠ 0 := by intro he; apply hfail; rw [he]; exact Submodule.zero_mem _
        have hr7 := r7_symbolic_power_weight_bound_K1p (k := GenericField) T
          (fun zJet => zJet.comap genToGeo) hP
          (fun zJet hZ' => by rw [height_comap_genToGeo_eq (hZ zJet hZ'), ht zJet hZ'])
          (W_b := 1) (W_j := 7) (W_t := 0) (C_W := 525-H) (r := L)
          (hmin H hH) hf0 (fun zJet hZ' => hf.2 zJet hZ')
        have hfj : f ∈ MvPolynomial.restrictSupport GenericField (cols : Set JetExp) :=
          by rw [← hjet_eq]; exact hf.1
        have hcols_box : ∀ u ∈ cols, u.weight gradeWeight ≤ 32160 ∧ u.weight oldWeight ≤ 13920 := fun u hu => by
          have hx := Koala6978.Jet4.Row4Bank24000.jetExponents24000_finite.mem_toFinset.mp hu
          exact ⟨hx.1, hx.2.1⟩
        have hfb : (shape4 f).b ≤ 32160 := by
          simp only [shape4, MvPolynomial.totalDegree]
          refine Finset.sup_le fun u hu => ?_
          have h1 := (hcols_box u (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hu))).1
          have hwg : u.weight gradeWeight = u.sum fun _ e => e := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
              Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]; simp [gradeWeight]
          exact hwg ▸ h1
        have hfj' : (shape4 f).j ≤ 13920 := by
          simp only [shape4, MvPolynomial.weightedTotalDegree]
          refine Finset.sup_le fun u hu => ?_
          have h1 := (hcols_box u (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hu))).2
          have hwo : u.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) u := by
            rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
              Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]; simp [oldWeight]
          exact hwo ▸ h1
        have hlw : linWeight 1 7 0 (shape4 f) ≤ 129600 := by
          unfold linWeight; simp only [one_mul, zero_mul, add_zero]; omega
        omega
      change Module.finrank GenericField (J L) = 0
      rw [hbot, finrank_bot]
    have hlo : ∀ i ∈ Finset.Icc 1 B_24K22.maxOrder, B_24K22.d i ≤ symCount24000 := by
      intro i hi
      rw [← B_24K22.hfin i hi]
      exact (Submodule.finrank_mono (hcap i hi)).trans_eq jetSubmodule24000_finrank
    have hhi : ∀ i ∈ Finset.Icc 8 B_24K22.maxOrder, B_24K22.d i ≤ n (i - 7) := by
      intro i hi
      obtain ⟨hil, hir⟩ := Finset.mem_Icc.mp hi
      have hr : i ∈ Finset.Icc 1 B_24K22.maxOrder :=
        Finset.mem_Icc.mpr ⟨by omega, hir⟩
      have hshift : i ∈ Finset.Icc (B_24K22.shift + 1) B_24K22.maxOrder :=
        Finset.mem_Icc.mpr ⟨by omega, hir⟩
      have hu : B_24K22.U i ≤ J (i - 7) := by
        refine le_inf (hcap i hr) ?_
        intro f hf zJet hZ'
        have hv := (hT zJet hZ').2.2 i hshift f hf (hP zJet hZ')
        rw [h22_sh] at hv
        exact hv
      rw [← B_24K22.hfin i hr]
      exact Submodule.finrank_mono hu

    suffices hlow : ∑ i ∈ Finset.Icc 1 B_24K22.maxOrder, B_24K22.d i < 652347338452745675 by
      have hsum := B_24K22.hsum
      rw [h22_need] at hsum
      exact (not_lt_of_ge ((by decide : 652347338452745675 ≤ layerNeed24000_6976).trans hsum)) hlow
    by_cases hw0 : W_200 = 0
    · exact w17_rank_cap B_24K22.maxOrder B_24K22.d n hreg hn hn0 (hz 494 0 hw0.le (by decide)) hlo hhi
    have hzero := hz 605 81 hw (by decide)
    have htail : ∀ i ∈ Finset.Icc 617 B_24K22.maxOrder, B_24K22.d i = 0 := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      exact Nat.eq_zero_of_le_zero ((hhi i (Finset.mem_Icc.mpr (by omega))).trans
        ((hn (by omega : 605 ≤ i-7)).trans hzero.le))
    have hwP : (shape4 P).b + 7 * (shape4 P).j = W_200 := by
      simpa only [linWeight, one_mul, zero_mul, add_zero] using hPspec.2
    obtain ⟨hbP,hjP⟩ := hPsize hw0
    obtain ⟨b,j,H,hb,hj,hm,hH,hcost⟩ := w17Tiles hbP hjP (hwP.trans_le hw)
    refine w17_sum_bound b j H B_24K22.maxOrder B_24K22.d hcost hlo htail ?_
    intro r hr t ha
    let a := 7*t+1
    let e := a-193
    have hr0 : r ∈ Finset.Icc 1 B_24K22.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
    have hr22 : r ∈ Finset.Icc (B_24K22.shift + 1) B_24K22.maxOrder := by
      rw [h22_sh]
      exact hr
    rw [← B_24K22.hfin r hr0]
    refine w17BoxTransfer hZ ht hP (32160-e*b) (13920-e*j) H a (r-7)
      (Nat.sub_le _ _) (Nat.sub_le _ _) hH ha (hmin H (hwP.symm.trans_le hm))
      (B_24K22.U r) (P ^ e) ?_
    intro f hfV hf0
    have hd : P ^ e ∣ f := by
      rw [← hpow]
      apply hK_prod_dvd
      intro F hF
      by_cases hr200 : 201 ≤ r
      · have hr200_mem : r ∈ Finset.Icc (B_24K200.shift + 1) B_24K200.maxOrder :=
          Finset.mem_Icc.mpr ⟨by omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
        have h := hK_kept F hF r hr200_mem f (h_same_U r ▸ hfV)
        rw [h200_sh] at h
        exact (pow_dvd_pow _ (show e ≤ r - 200 by dsimp only [e, a]; omega)).trans h
      · have he : e = 0 := by dsimp only [e, a]; omega
        rw [he, pow_zero]
        exact one_dvd _
    obtain ⟨q,hq⟩ := hd
    have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [hq, h0, mul_zero])
    refine ⟨q, ?_, ?_, hq.symm⟩
    · have hshape : (shape4 f).b ≤ B_24K22.box.b ∧
          (shape4 f).j ≤ B_24K22.box.j ∧ (shape4 f).t ≤ B_24K22.box.t := by
        apply mem_box4Submodule_iff.mp
        rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
        intro u hu
        exact B_24K22.hcols_box u (B_24K22.hsupp r hr0 f hfV hu)
      have hmul := shape4_mul_eq (pow_ne_zero e hPspec.1) hq0
      have hpowsh := shape4_pow_eq hPspec.1 e
      rw [h22_box, hq, hmul.1, hmul.2.1, hmul.2.2, hpowsh.1, hpowsh.2.1] at hshape
      dsimp only at hshape
      have h1 := Nat.mul_le_mul_left e hb
      have h2 := Nat.mul_le_mul_left e hj
      rw [mem_box4Submodule_iff]
      omega
    · intro ZP hZP
      have _ : ZP.IsPrime := (hT ZP hZP).1
      have _ : (ZP.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
      have hht2 : (ZP.comap genToGeo).height = 2 := by
        rw [height_comap_genToGeo_eq (hT ZP hZP).1, (hT ZP hZP).2.1]
      have hsym_f := (hT ZP hZP).2.2 r hr22 f hfV
      rw [h22_sh] at hsym_f
      have hord_f : r - 7 ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) f :=
        orderAtPrimeGen_ge_of_mem_symPow _ (r - 7) f hf0 (hsym_f inferInstance)
      have hord_mul : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) f =
          Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) (P ^ e) +
          Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) q := by
        rw [hq]
        exact orderAtPrimeGen_mul _ hht2 (pow_ne_zero e hPspec.1) hq0
      have hpout := hK_prod_notMem e ZP hZP
      rw [hpow] at hpout
      have hord_P := Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem _ hpout
      exact Ideal.pow_le_pow_right (by omega) (orderAtPrimeGen_mem_symPow (ZP.comap genToGeo) q)

  obtain ⟨g, hg0, hg_mem, hgW⟩ := hex_g
  let facsM := UniqueFactorizationMonoid.factors g
  have hfac_irr : ∀ q ∈ facsM, Irreducible q := fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
  have hprod_ass : Associated facsM.prod g := UniqueFactorizationMonoid.factors_prod hg0
  have hclear_list : ∀ l : List GenJets, (∀ q ∈ l, Irreducible q) →
      ∃ fs : List (Row 4), (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
        (fs.map fun F => linWeight 1 7 0 (shape F)).sum = (l.map fun q => linWeight 1 7 0 (shape4 q)).sum ∧
        ∀ q ∈ l, ∃ F ∈ fs, Associated q (toGen F) := by
    intro l; induction l with
    | nil => intro _; exact ⟨[], by simp, by simp, by simp⟩
    | cons q tl ih =>
      intro hi
      have hq_irr := hi q List.mem_cons_self
      obtain ⟨fs', hfs'_irr, hfs'_sum, hfs'_cov⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
      obtain ⟨F, c, hF_irr, hc0, hF_eq, _, hF_sh⟩ :=
        Koala6978.Jet4.Subcase2b.clearDenom_irred_genToRow4 hq_irr
      have hcu : IsUnit (MvPolynomial.C c : GenJets) := (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      have hF_gen : Irreducible (toGen F) := by
        rw [hF_eq, mul_comm]; exact (associated_mul_unit_right q _ hcu).irreducible hq_irr
      refine ⟨F :: fs', fun G hG => by rcases List.mem_cons.mp hG with rfl | hG'; exact ⟨hF_irr, hF_gen⟩; exact hfs'_irr G hG', ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hF_sh, hfs'_sum]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨F, List.mem_cons_self, ?_⟩
          exact ⟨hcu.unit, by change x * MvPolynomial.C c = toGen F; rw [hF_eq, mul_comm]⟩
        · obtain ⟨G, hG, hA⟩ := hfs'_cov x hx'; exact ⟨G, List.mem_cons_of_mem _ hG, hA⟩
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_cov⟩ := hclear_list facsM.toList (fun q hq => hfac_irr q (Multiset.mem_toList.mp hq))
  have hsum_w : (facsM.toList.map fun q => linWeight 1 7 0 (shape4 q)).sum = linWeight 1 7 0 (shape4 g) := by
    have hprod_ne : facsM.toList.prod ≠ 0 := by
      have h1 : facsM.toList.prod = facsM.prod := by rw [← Multiset.prod_coe, Multiset.coe_toList]
      rw [h1]; intro h0; obtain ⟨u, hu⟩ := hprod_ass; rw [h0, zero_mul] at hu; exact hg0 hu.symm
    have hprod_w : ∀ l : List GenJets, (∀ q ∈ l, q ≠ 0) →
        linWeight 1 7 0 (shape4 l.prod) = (l.map fun q => linWeight 1 7 0 (shape4 q)).sum := by
      intro l; induction l with
      | nil => intro _; simp [hshape4_one, linWeight]
      | cons q tl ih =>
        intro hne
        have hq0 := hne q List.mem_cons_self
        have htl0 : tl.prod ≠ 0 := List.prod_ne_zero fun h0 => hne 0 (List.mem_cons_of_mem _ h0) rfl
        rw [List.prod_cons, List.map_cons, List.sum_cons]
        have hm := shape4_mul_eq hq0 htl0
        have hi := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        unfold linWeight at hi ⊢; rw [hm.1, hm.2.1]; omega
    have h1 := hprod_w facsM.toList (fun q hq => (hfac_irr q (Multiset.mem_toList.mp hq)).ne_zero)
    have h2 : facsM.toList.prod = facsM.prod := by rw [← Multiset.prod_coe, Multiset.coe_toList]
    have hsh_ass : shape4 facsM.prod = shape4 g := Koala6978.Jet4.Subcase2bRoute.shape4_of_associated hprod_ass
    rw [h2, hsh_ass] at h1; exact h1.symm
  refine ⟨fs, hfs_irr, by rw [hfs_sum, hsum_w]; exact hgW, fun ZP hZP => ?_⟩
  have hZp : (ZP.comap genToGeo).IsPrime := by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo
  have hgZ : g ∈ ZP.comap genToGeo := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg_mem ZP) hZP
  obtain ⟨u, hu⟩ := hprod_ass
  have hprodZ : facsM.toList.prod ∈ ZP.comap genToGeo := by
    have h2 : facsM.toList.prod = facsM.prod := by rw [← Multiset.prod_coe, Multiset.coe_toList]
    rw [h2]; have h3 : facsM.prod = g * (u⁻¹ : GenJetsˣ) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h3]; exact (ZP.comap genToGeo).mul_mem_right _ hgZ
  have hex_q : ∃ q ∈ facsM.toList, q ∈ ZP.comap genToGeo := by
    have haux : ∀ l : List GenJets, l.prod ∈ ZP.comap genToGeo → ∃ q ∈ l, q ∈ ZP.comap genToGeo := by
      intro l; induction l with
      | nil => intro h; exact absurd h hZp.one_notMem
      | cons a tl ih =>
        intro h; rw [List.prod_cons] at h
        rcases hZp.mem_or_mem h with ha | htl
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨q, hq, hqZ⟩ := ih htl; exact ⟨q, List.mem_cons_of_mem _ hq, hqZ⟩
    exact haux facsM.toList hprodZ
  obtain ⟨q, hq_mem, hqZ⟩ := hex_q
  obtain ⟨F, hF_mem, ⟨v, hv⟩⟩ := hfs_cov q hq_mem
  refine ⟨F, hF_mem, ?_⟩
  have hFZ : toGen F ∈ ZP.comap genToGeo := by rw [← hv]; exact (ZP.comap genToGeo).mul_mem_right _ hqZ
  simpa [genToGeo_toGen_core] using hFZ

/-! ### Section 3: Kept-Product Envelopes (`G_230@0`, `PR0@0`, `Pers_8K60`, `24K@1`) -/

theorem isKeptFactor_prod {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    IsKeptFactor B (l.map toGen).prod := by
  intro r hr P hPU
  have haux : ∀ ls : List GenJets, (∀ p ∈ ls, Irreducible p) →
      ls.Pairwise (fun A B => ¬ Associated A B) →
      (∀ p ∈ ls, p ^ (r - B.shift) ∣ P) → ls.prod ^ (r - B.shift) ∣ P := by
    intro ls; induction ls with
    | nil => intro _ _ _; simp
    | cons a tl ih =>
      intro hi hpw' hd
      rw [List.pairwise_cons] at hpw'
      rw [List.prod_cons, mul_pow]
      have ha := hi a List.mem_cons_self
      have hda := hd a List.mem_cons_self
      have hdtl := ih (fun p hp => hi p (List.mem_cons_of_mem _ hp)) hpw'.2 (fun p hp => hd p (List.mem_cons_of_mem _ hp))
      have hcop : IsRelPrime (a ^ (r - B.shift)) (tl.prod ^ (r - B.shift)) := by
        refine IsRelPrime.pow_left (IsRelPrime.pow_right ?_)
        have hrel_l : ∀ xs : List GenJets, (∀ q ∈ xs, IsRelPrime a q) → IsRelPrime a xs.prod := by
          intro xs; induction xs with
          | nil => intro _; exact isRelPrime_one_right
          | cons x rest ihr =>
            intro h; rw [List.prod_cons]
            exact (h x List.mem_cons_self).mul_right (ihr fun y hy => h y (List.mem_cons_of_mem _ hy))
        refine hrel_l tl fun q hq => ha.isRelPrime_iff_not_dvd.mpr fun hab =>
          hpw'.1 q hq (associated_of_dvd_dvd hab (ha.dvd_symm (hi q (List.mem_cons_of_mem _ hq)) hab))
      exact hcop.mul_dvd hda hdtl
  exact haux (l.map toGen)
    (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hirr F hF)
    (List.pairwise_map.mpr hpw)
    (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hkept F hF r hr P hPU)

private theorem shape4_prod_eq_sums (l : List (Row 4)) (hne : ∀ F ∈ l, F ≠ 0) :
    (l.map toGen).prod ≠ 0 ∧
    (shape4 (l.map toGen).prod).b = (l.map fun F => (shape F).b).sum ∧
    (shape4 (l.map toGen).prod).j = (l.map fun F => (shape F).j).sum ∧
    (shape4 (l.map toGen).prod).t = (l.map fun F => (shape F).t).sum := by
  have hshape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen (1 : Row 4) := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
  induction l with
  | nil => simp [hshape4_one]
  | cons F tl ih =>
    have hF0 : toGen F ≠ 0 := fun h => hne F List.mem_cons_self (toGen_injective_core (h.trans (map_zero _).symm))
    obtain ⟨htl0, htb, htj, htt⟩ := ih (fun G hG => hne G (List.mem_cons_of_mem _ hG))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have hm := shape4_mul_eq hF0 htl0
    rw [shape4_toGen] at hm
    exact ⟨mul_ne_zero hF0 htl0, by omega, by omega, by omega⟩

theorem kept_g230_factor_shape {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨308, 129, 43⟩) (hBs : B.symCount = 16136054) (hBn : B.layerNeed = 10538935) (hBsh : B.shift = 0)
    {P : GenJets} (hP0 : P ≠ 0) (ht1 : 1 ≤ (shape4 P).t) (hkept : IsKeptFactor B P) :
    3 ≤ (shape4 P).j ∧ (shape4 P).j ≤ 31 ∧ 1 ≤ (shape4 P).b ∧
      (shape4 P).b ≤ g230Sh0MaxB (shape4 P).j ∧ linWeight 1 7 0 (shape4 P) ≤ 229 := by
  have h3t := shape4_three_t_le_j P
  have hjt := shape4_j_le_two_b_add_t P
  have hj3 : 3 ≤ (shape4 P).j := by omega
  have hb1 : 1 ≤ (shape4 P).b := by omega
  have hj31 : (shape4 P).j ≤ 31 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 32) (t := 1) hb1 (by omega) ht1
      (by simp only [hBb, hBs, hBn, hBsh]; exact g230_sh0_j32_kill) hkept
  have hb_le : (shape4 P).b ≤ g230Sh0MaxB (shape4 P).j := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := g230Sh0MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 1)
      (by omega) le_rfl ht1 (by simp only [hBb, hBs, hBn, hBsh]; exact g230_sh0_maxB_kill hj3 hj31) hkept
  have hw := List.all_eq_true.mp g230_sh0_w17_le ((shape4 P).j - 3) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show (shape4 P).j - 3 + 3 = (shape4 P).j by omega] at hw
  exact ⟨hj3, hj31, hb1, hb_le, by unfold linWeight; omega⟩

theorem kept_g230_prod_w17_le {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨308, 129, 43⟩) (hBs : B.symCount = 16136054) (hBn : B.layerNeed = 10538935) (hBsh : B.shift = 0)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (ht1 : ∀ F ∈ l, 1 ≤ (shape F).t) (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    (l.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 229 := by
  cases l with
  | nil => simp
  | cons F tl =>
    have hPkept := isKeptFactor_prod B (F :: tl) hirr hpw hkept
    obtain ⟨hP0, hPb, hPj, hPt⟩ := shape4_prod_eq_sums (F :: tl) (fun G hG h0 => (hirr G hG).ne_zero (by rw [h0, map_zero]))
    have ht1P : 1 ≤ (shape4 ((F :: tl).map toGen).prod).t := by
      rw [hPt, List.map_cons, List.sum_cons]; have := ht1 F List.mem_cons_self; omega
    have hres := (kept_g230_factor_shape B hBb hBs hBn hBsh hP0 ht1P hPkept).2.2.2.2
    have hsum_eq : ((F :: tl).map fun G => linWeight 1 7 0 (shape G)).sum =
        linWeight 1 7 0 (shape4 ((F :: tl).map toGen).prod) := by
      unfold linWeight; simp only [one_mul, zero_mul, add_zero]; rw [hPb, hPj]
      have haux : ∀ ls : List (Row 4), (ls.map fun G => (shape G).b + 7 * (shape G).j).sum =
          (ls.map fun G => (shape G).b).sum + 7 * (ls.map fun G => (shape G).j).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      exact haux (F :: tl)
    rw [hsum_eq]; exact hres

theorem kept_pr0_factor_shape {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨4024, 1679, 500⟩) (hBs : B.symCount = 427286700047) (hBn : B.layerNeed = pr714LayerNeed77) (hBsh : B.shift = 0)
    {P : GenJets} (hP0 : P ≠ 0) (ht1 : 1 ≤ (shape4 P).t) (hkept : IsKeptFactor B P) :
    3 ≤ (shape4 P).j ∧ (shape4 P).j ≤ 10 ∧ 1 ≤ (shape4 P).b ∧
      (shape4 P).b ≤ pr0Sh0MaxB (shape4 P).j ∧ linWeight 1 7 0 (shape4 P) ≤ 81 := by
  have h3t := shape4_three_t_le_j P
  have hjt := shape4_j_le_two_b_add_t P
  have hj3 : 3 ≤ (shape4 P).j := by omega
  have hb1 : 1 ≤ (shape4 P).b := by omega
  have hj9 : (shape4 P).j ≤ 10 := by
    by_contra hgt; push Not at hgt
    have hb4 : 4 ≤ (shape4 P).b := by omega
    exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 4) (j := 11) (t := 1) hb4 (by omega) ht1
      (by simp only [hBb, hBs, hBn, hBsh]; exact pr0_sh0_j10_kill) hkept
  have hb_le : (shape4 P).b ≤ pr0Sh0MaxB (shape4 P).j := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := pr0Sh0MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 1)
      (by omega) le_rfl ht1 (by simp only [hBb, hBs, hBn, hBsh]; exact pr0_sh0_maxB_kill hj3 hj9) hkept
  have hw : pr0Sh0MaxB (shape4 P).j + 7 * (shape4 P).j ≤ 81 := by
    have hc : (shape4 P).j = 3 ∨ (shape4 P).j = 4 ∨ (shape4 P).j = 5 ∨ (shape4 P).j = 6 ∨
        (shape4 P).j = 7 ∨ (shape4 P).j = 8 ∨ (shape4 P).j = 9 ∨ (shape4 P).j = 10 := by omega
    rcases hc with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  exact ⟨hj3, hj9, hb1, hb_le, by unfold linWeight; omega⟩

theorem kept_pr0_prod_w17_le {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨4024, 1679, 500⟩) (hBs : B.symCount = 427286700047) (hBn : B.layerNeed = pr714LayerNeed77) (hBsh : B.shift = 0)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (ht1 : ∀ F ∈ l, 1 ≤ (shape F).t) (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    (l.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 81 := by
  cases l with
  | nil => simp
  | cons F tl =>
    have hPkept := isKeptFactor_prod B (F :: tl) hirr hpw hkept
    obtain ⟨hP0, hPb, hPj, hPt⟩ := shape4_prod_eq_sums (F :: tl) (fun G hG h0 => (hirr G hG).ne_zero (by rw [h0, map_zero]))
    have ht1P : 1 ≤ (shape4 ((F :: tl).map toGen).prod).t := by
      rw [hPt, List.map_cons, List.sum_cons]; have := ht1 F List.mem_cons_self; omega
    have hres := (kept_pr0_factor_shape B hBb hBs hBn hBsh hP0 ht1P hPkept).2.2.2.2
    have hsum_eq : ((F :: tl).map fun G => linWeight 1 7 0 (shape G)).sum =
        linWeight 1 7 0 (shape4 ((F :: tl).map toGen).prod) := by
      unfold linWeight; simp only [one_mul, zero_mul, add_zero]; rw [hPb, hPj]
      have haux : ∀ ls : List (Row 4), (ls.map fun G => (shape G).b + 7 * (shape G).j).sum =
          (ls.map fun G => (shape G).b).sum + 7 * (ls.map fun G => (shape G).j).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      exact haux (F :: tl)
    rw [hsum_eq]; exact hres

theorem kept_p8k60_factor_shape {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨10667, 4667, 1390⟩) (hBs : B.symCount = symCount8000) (hBn : B.layerNeed = layerNeed8000) (hBsh : B.shift = 55)
    {P : GenJets} (hP0 : P ≠ 0) (hb1 : 1 ≤ (shape4 P).b) (hkept : IsKeptFactor B P) :
    linWeight 1 7 0 (shape4 P) ≤ 156 ∧
    (1 ≤ (shape4 P).t → 3 ≤ (shape4 P).j ∧ (shape4 P).j ≤ 21 ∧ (shape4 P).b ≤ p8k60MaxB (shape4 P).j) := by
  by_cases ht1 : 1 ≤ (shape4 P).t
  · have h3t := shape4_three_t_le_j P
    have hj3 : 3 ≤ (shape4 P).j := by omega
    have hj20 : (shape4 P).j ≤ 21 := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 22) (t := 1) hb1 (by omega) ht1
        (by simp only [hBb, hBs, hBn, hBsh]; exact p8k60_j21_kill) hkept
    have hb_le : (shape4 P).b ≤ p8k60MaxB (shape4 P).j := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := p8k60MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 1)
        (by omega) le_rfl ht1 (by simp only [hBb, hBs, hBn, hBsh]; exact p8k60_maxB_kill hj3 hj20) hkept
    have hw := List.all_eq_true.mp p8k60_w17_le ((shape4 P).j - 3) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, show (shape4 P).j - 3 + 3 = (shape4 P).j by omega] at hw
    exact ⟨by unfold linWeight; omega, fun _ => ⟨hj3, hj20, hb_le⟩⟩
  · have hj20 : (shape4 P).j ≤ 21 := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 22) (t := 0) hb1 (by omega) (Nat.zero_le _)
        (by simp only [hBb, hBs, hBn, hBsh]; exact p8k60_t0_j21_kill) hkept
    have hb_le : (shape4 P).b ≤ p8k60T0MaxB (shape4 P).j := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := p8k60T0MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 0)
        (by omega) le_rfl (Nat.zero_le _) (by simp only [hBb, hBs, hBn, hBsh]; exact p8k60_t0_maxB_kill hj20) hkept
    have hw := List.all_eq_true.mp p8k60_t0_w17_le (shape4 P).j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hw
    exact ⟨by unfold linWeight; omega, fun h => absurd h ht1⟩

theorem kept_p8k60_prod_w17_le {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨10667, 4667, 1390⟩) (hBs : B.symCount = symCount8000) (hBn : B.layerNeed = layerNeed8000) (hBsh : B.shift = 55)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    (l.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 156 := by
  cases l with
  | nil => simp
  | cons F tl =>
    have hPkept := isKeptFactor_prod B (F :: tl) hirr hpw hkept
    obtain ⟨hP0, hPb, hPj, _⟩ := shape4_prod_eq_sums (F :: tl) (fun G hG h0 => (hirr G hG).ne_zero (by rw [h0, map_zero]))
    have hFb1 : 1 ≤ (shape F).b := by
      by_contra h0; push Not at h0
      have htd : (toGen F).totalDegree = 0 := by change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => (hirr F List.mem_cons_self).ne_zero (by rw [hC, h, map_zero])
      exact (hirr F List.mem_cons_self).not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hb1P : 1 ≤ (shape4 ((F :: tl).map toGen).prod).b := by
      rw [hPb, List.map_cons, List.sum_cons]; omega
    have hres := (kept_p8k60_factor_shape B hBb hBs hBn hBsh hP0 hb1P hPkept).1
    have hsum_eq : ((F :: tl).map fun G => linWeight 1 7 0 (shape G)).sum =
        linWeight 1 7 0 (shape4 ((F :: tl).map toGen).prod) := by
      unfold linWeight; simp only [one_mul, zero_mul, add_zero]; rw [hPb, hPj]
      have haux : ∀ ls : List (Row 4), (ls.map fun G => (shape G).b + 7 * (shape G).j).sum =
          (ls.map fun G => (shape G).b).sum + 7 * (ls.map fun G => (shape G).j).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      exact haux (F :: tl)
    rw [hsum_eq]; exact hres

private theorem k24_1_j10_kill :
    checkFactorFailBox4 32160 13920 4320 3 11 1 symCount24000 layerNeed24000_6976 1 = true := by decide +kernel

private theorem k24_1_maxB_ok :
    (List.range 8).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 32160 13920 4320
        (Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j + 1) j 1 symCount24000 layerNeed24000_6976 1) = true := by
  decide +kernel

theorem isPers24B_of_kept_24K1 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K1 B_24K60 : Bank4Data Γ s)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sym : B_24K1.symCount = symCount24000)
    (h1_need : B_24K1.layerNeed = layerNeed24000_6976) (h1_sh : B_24K1.shift = 1)
    (h60_sh : B_24K60.shift = 60) (h_same_U : ∀ r, B_24K60.U r = B_24K1.U r)
    (h_same_max : B_24K60.maxOrder = B_24K1.maxOrder)
    {F : Row 4} (hF : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    (hkept1 : IsKeptFactor B_24K1 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hj3 : 3 ≤ (shape F).j := by omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hj9 : (shape F).j ≤ 10 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B_24K1 (toGen F) hF.ne_zero (b := 3) (j := 11) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]; omega) (by rw [hsh]; exact ht1)
      (by simp only [h1_box, h1_sym, h1_need, h1_sh]; exact k24_1_j10_kill) hkept1
  have hb_le : (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j := by
    by_contra hgt; push Not at hgt
    have hchk := List.all_eq_true.mp k24_1_maxB_ok ((shape F).j - 3) (List.mem_range.mpr (by omega))
    simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hchk
    exact not_isKeptFactor_of_box4Ub_lt B_24K1 (toGen F) hF.ne_zero
      (b := Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j + 1) (j := (shape F).j) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]) (by rw [hsh]; exact ht1)
      (by simp only [h1_box, h1_sym, h1_need, h1_sh]; exact hchk) hkept1
  refine ⟨?_, ?_⟩
  · unfold isPers24BShape2b
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, by omega⟩, hb_le⟩
  · intro r hr P hPU
    have hr1 : r ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
    have hd := hkept1 r hr1 P (h_same_U r ▸ hPU)
    exact (pow_dvd_pow (toGen F) (by omega : r - B_24K60.shift ≤ r - B_24K1.shift)).trans hd

theorem exists_Q_of_not_kept_24K1 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K1 : Bank4Data Γ s) (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p)
    (hnot : ¬ IsKeptFactor B_24K1 (toGen F)) :
    ∃ Q' : Row 4, ¬ F ∣ Q' ∧ (shape Q').b ≤ 32160 ∧
      ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsKeptSurface B_24K1 W →
        toGeneric F ∈ W →
        W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset ∪
            (intersectionIdeal F Q').minimalPrimesFinset := by
  classical
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_core hF ht1 ht_lt
  have hrel_sep := isRelPrime_toGeneric_core hF hproper_sep
  unfold IsKeptFactor at hnot; push Not at hnot
  obtain ⟨r, hr, P, hPU, hndvd⟩ := hnot
  have hP0 : P ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hr1 : r ∈ Finset.Icc 1 B_24K1.maxOrder :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  obtain ⟨Q_orig, hQ0, hQsupp, ⟨c, hc0, hQgen⟩, _⟩ := B_24K1.hclear r hr1 P hPU hP0
  have hnot_dvdQ : ¬ toGen F ^ (r - B_24K1.shift) ∣ toGen Q_orig := fun hd => by
    rw [hQgen] at hd
    have hcu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
      (isUnit_iff_ne_zero.mpr (by
        intro h0; exact hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (h0.trans (map_zero _).symm)))).map MvPolynomial.C
    exact hndvd (hcu.dvd_mul_left.mp hd)
  have hstrip : ∀ n, ¬ toGen F ^ n ∣ toGen Q_orig →
      ∃ (k : ℕ) (P' : GenJets), k < n ∧ ¬ toGen F ∣ P' ∧ toGen Q_orig = toGen F ^ k * P' := by
    intro n; induction n with
    | zero => intro h; exact absurd (by simp) h
    | succ m ih =>
      intro hnd
      by_cases hm : toGen F ^ m ∣ toGen Q_orig
      · obtain ⟨P', hP'⟩ := hm
        exact ⟨m, P', Nat.lt_succ_self m, fun ⟨R', hR'⟩ => hnd ⟨R', by rw [hP', hR', pow_succ]; ring⟩, hP'⟩
      · obtain ⟨k, P', hkm, hnd', heq⟩ := ih hm; exact ⟨k, P', by omega, hnd', heq⟩
  obtain ⟨k, P', hk_lt, hF_not_P', hQ_eq⟩ := hstrip (r - B_24K1.shift) hnot_dvdQ
  have hP'0 : P' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hQ_eq
    exact hQ0 (toGen_injective_core (hQ_eq.trans (map_zero _).symm))
  obtain ⟨Q', d, hQ'0, hd0, hQ'gen⟩ := clearDenom_genJets P' hP'0
  have hdu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) : GenJets) :=
    (isUnit_iff_ne_zero.mpr (by
      intro h0; exact hd0 (IsFractionRing.injective (Polynomial Geom) GenericField (h0.trans (map_zero _).symm)))).map MvPolynomial.C
  have hF_not_Q' : ¬ toGen F ∣ toGen Q' := fun hd => hF_not_P' (hdu.dvd_mul_left.mp (hQ'gen ▸ hd))
  have hF_not_row : ¬ F ∣ Q' := fun ⟨R, hR⟩ => hF_not_Q' ⟨toGen R, by rw [hR, map_mul]⟩
  have hrel_Q' := isRelPrime_toGeneric_core hF hF_not_row
  have hQb : (shape Q').b ≤ 32160 := by
    have hQbox := inBox_of_supp_eq_core B_24K1 hr1 hPU hQsupp
    have hm1 := shape4_mul_eq (pow_ne_zero k hF_gen.ne_zero) hP'0
    have hm2 := shape4_mul_eq (show (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) : GenJets) ≠ 0 from hdu.ne_zero) hP'0
    rw [← hQ_eq, shape4_toGen] at hm1
    rw [← hQ'gen, shape4_toGen] at hm2
    have hd_b : (shape4 (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) : GenJets)).b = 0 := by
      simp [shape4, MvPolynomial.totalDegree_C]
    have h1 := hQbox.1; rw [h1_box] at h1; dsimp only at h1; have hm1b := hm1.1; have hm2b := hm2.1; omega
  have hmin_of_le (Q : Row 4) (hrelQ : IsRelPrime (toGeneric F) (toGeneric Q))
      (W : Ideal GeoJets) (hWp : W.IsPrime) (hWht : W.height = 2)
      (hFW : toGeneric F ∈ W) (hQW : toGeneric Q ∈ W) :
      W ∈ (intersectionIdeal F Q).minimalPrimesFinset := by
    have hle : intersectionIdeal F Q ≤ W := by
      rw [intersectionIdeal, Ideal.span_le]; intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact hFW
      · rw [Set.mem_singleton_iff.mp hx']; exact hQW
    have _ : W.IsPrime := hWp
    obtain ⟨W0, hW0m, hW0le⟩ := Ideal.exists_minimalPrimes_le hle
    have hW0ht : W0.height = 2 :=
      K1_13_6_1_2.pair_height (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrelQ hW0m
    have hEq : W0 = W := by
      by_contra hne
      have hlt : W0 < W := lt_of_le_of_ne hW0le hne
      have _ : W0.IsPrime := hW0m.isPrime
      have hle_ht := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [hW0ht, hWht] at hle_ht
      exact absurd hle_ht (by decide)
    rw [← hEq]; exact Ideal.mem_minimalPrimesFinset.mpr hW0m
  refine ⟨Q', hF_not_row, hQb, fun W hWp hWht hWkept hFW => ?_⟩
  have _ : W.IsPrime := hWp
  have hWcP : (W.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
  have _ : (W.comap genToGeo).IsPrime := hWcP
  have hht2 : (W.comap genToGeo).height = 2 := by rw [height_comap_genToGeo_eq hWp, hWht]
  by_cases hP'mem : P' ∈ W.comap genToGeo
  · have hQ'W : toGeneric Q' ∈ W := by
      have h1 : toGen Q' ∈ W.comap genToGeo := by rw [hQ'gen]; exact Ideal.mul_mem_left _ _ hP'mem
      simpa [genToGeo_toGen_core] using h1
    exact Finset.mem_union_right _ (hmin_of_le Q' hrel_Q' W hWp hWht hFW hQ'W)
  · have hsym := hWkept r hr P hPU
    have hordP : r - B_24K1.shift ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) P :=
      orderAtPrimeGen_ge_of_mem_symPow _ (r - B_24K1.shift) P hP0 (hsym hWcP)
    have hcu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
      (isUnit_iff_ne_zero.mpr (by
        intro h0; exact hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (h0.trans (map_zero _).symm)))).map MvPolynomial.C
    have hordQ : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen Q_orig) =
        Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) P := by
      rw [hQgen, orderAtPrimeGen_mul _ hht2 hcu.ne_zero hP0,
        Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem _ (fun h =>
          hWcP.ne_top ((Ideal.eq_top_iff_one _).mpr
            (by obtain ⟨v, hv⟩ := hcu.exists_right_inv; rw [← hv]; exact Ideal.mul_mem_right _ _ h))), zero_add]
    have hord_pow : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen Q_orig) =
        Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F ^ k) +
        Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) P' := by
      rw [hQ_eq]; exact orderAtPrimeGen_mul _ hht2 (pow_ne_zero k hF_gen.ne_zero) hP'0
    have hord_Fk : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F ^ k) =
        k * Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) := by
      have haux : ∀ m : ℕ, Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F ^ m) =
          m * Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) := by
        intro m; induction m with
        | zero =>
          simp only [pow_zero, zero_mul]
          exact Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem _ hWcP.one_notMem
        | succ m ihm =>
          rw [pow_succ, orderAtPrimeGen_mul _ hht2 (pow_ne_zero m hF_gen.ne_zero) hF_gen.ne_zero, ihm]; ring
      exact haux k
    have hord_P' : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) P' = 0 :=
      Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem _ hP'mem
    have hordF2 : 2 ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) := by
      have hge : k < k * Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) := by omega
      by_contra hlt; push Not at hlt
      have hle1 : k * Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) ≤ k * 1 :=
        Nat.mul_le_mul_left k (by omega)
      omega
    have hpd_eq : MvPolynomial.pderiv (3 : Fin 4) (toGen F) = toGen (separant F) := by
      ext m; simp [toGen, separant, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
    have hsep_ne : toGen (separant F) ≠ 0 := by
      intro h0; exact hproper_sep (by
        have hs0 : separant F = 0 := toGen_injective_core (h0.trans (map_zero _).symm)
        rw [hs0]; exact dvd_zero F)
    have hpd_ne : MvPolynomial.pderiv (3 : Fin 4) (toGen F) ≠ 0 := by rwa [hpd_eq]
    have hord_sep : 1 ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen (separant F)) := by
      have h1 := Koala6978.Jet4.Subcase2b.orderAtPrimeGen_pderiv_ge (W.comap genToGeo) 3 hF_gen.ne_zero hpd_ne
      rw [hpd_eq] at h1; omega
    have hsepW : toGeneric (separant F) ∈ W := by
      have hmem : toGen (separant F) ∈ W.comap genToGeo := by
        by_contra hnotm
        have h0 := Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem (W.comap genToGeo) hnotm
        omega
      simpa [genToGeo_toGen_core] using hmem
    exact Finset.mem_union_left _ (hmin_of_le (separant F) hrel_sep W hWp hWht hFW hsepW)

/-! ### Section 4: `g230_bvp_out_factor_bound_76` & `g230_enx_sound_factor_bound_76` -/

private theorem pureSing_j3t1_ccut_ge :
    (List.range 309).all (fun b1 =>
      let pb := max b1 3
      let bf := max pb 5
      let c0 : BJHCap := (bf, 4, 0)
      let c0_sep : BJHCap := (max (pb - 1) 4, 4, 0)
      let c2_s : BJHCap := (max bf 6, 6, 1)
      decide (b1 ≤ cdivNat (bjhMixFast c0 c0_sep c2_s (10667, 4667, 0) (10667, 4667, 0)) 13824) &&
      decide (b1 ≤ cdivNat (bjhMixFast c0 c0_sep c2_s (10667, 13920, 0) (10667, 13920, 0)) 13824) &&
      decide (b1 ≤ cdivNat (bjhMixFast c0 c0_sep c2_s (32160, 4667, 0) (32160, 4667, 0)) 13824) &&
      decide (b1 ≤ cdivNat (bjhMixFast c0 c0_sep c2_s (32160, 13920, 0) (32160, 13920, 0)) 13824)) = true := by
  decide +kernel

private theorem pureSingCost_le_pureSingCostGen {b1 j1 t1 lZ : ℕ} {c_out : BJHCap}
    (hb1 : b1 ≤ 308) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_std : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920)) :
    Koala6978.Jet4.Subcase2bBudgets.pureSingCost b1 j1 t1
        (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out lZ 1 ≤
      pureSingCostGen b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out lZ 1 := by
  unfold Koala6978.Jet4.Subcase2bBudgets.pureSingCost
  by_cases h31 : (j1 == 3 && t1 == 1) = true
  · rw [ite_eq_left h31]
    simp only [Bool.and_eq_true, beq_iff_eq] at h31
    rcases h31 with ⟨rfl, rfl⟩
    have hchk := List.all_eq_true.mp pureSing_j3t1_ccut_ge b1 (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases c_out with ⟨a, b, c⟩; dsimp only at hc_out_t0 hc_out_std; subst hc_out_t0
    unfold pureSingCostGen; dsimp only
    rcases hc_out_std.1 with rfl | rfl <;> rcases hc_out_std.2 with rfl | rfl
    · exact hchk.1.1.1.trans (Nat.le_add_left _ _)
    · exact hchk.1.1.2.trans (Nat.le_add_left _ _)
    · exact hchk.1.2.trans (Nat.le_add_left _ _)
    · exact hchk.2.trans (Nat.le_add_left _ _)
  · rw [ite_eq_right h31]; rfl

theorem g230_bvp_out_factor_bound_76_pair {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_out : Bank4Data Γ s)
    {c1 c_out : BJHCap} {l1 lZ : ℕ}
    (hc1_t0 : c1.2.2 = 0) (hc1_ch : c1.2.1 ≤ c1.1) (hc1_pos : 1 ≤ c1.1 ∧ 1 ≤ c1.2.1)
    (hc1_bcap : c1.1 ≤ 35000) (hl1 : 1 ≤ l1)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920))
    (hBout_sh : B_out.shift + 1 = lZ)
    {F : Row 4} (hF : Irreducible F)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁b : (shape Q₁).b ≤ c1.1) (hQ₁j : (shape Q₁).j ≤ c1.2.1)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 308) (hj1_cap : j1 ≤ 129) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 ∧
      (Γ_F \ Γ_keep).card ≤ g230BvpOutCost b1 j1 t1 c1 l1 c_out lZ c_out lZ ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_out W ∧
        (intersectionIdeal F (separant F) ≤ W ∨ intersectionIdeal F Q₁ ≤ W)) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  classical
  have hc_out_pos1 : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1 :=
    ⟨by rcases hc_out_pos.1 with h | h <;> omega, by rcases hc_out_pos.2 with h | h <;> omega⟩
  have hshF := shape4_toGen F
  have h3tF : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjtF : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have hFb1 : 1 ≤ (shape F).b := by omega
  have hb1 : 1 ≤ b1 := hFb1.trans hF_box.1
  have hj3 : 3 ≤ j1 := by omega
  have hK1p : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_core hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hrel_sep := isRelPrime_toGeneric_core hF hproper_sep
  have hrel₁ := isRelPrime_toGeneric_core hF hproper₁
  let S_keep_sep := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => IsGeoKeptSurface B_out W
  let S_keep_Q₁ := (intersectionIdeal F Q₁).minimalPrimesFinset.filter fun W => IsGeoKeptSurface B_out W
  let S_keep := S_keep_sep ∪ S_keep_Q₁
  let Γ_keep := Γ_F.filter fun γ => ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ))
  let Γ_rem := Γ_F \ Γ_keep
  have hrem_sub : Γ_rem ⊆ Γ_F := Finset.sdiff_subset
  let Γ_sing := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) = 0
  let Γ_reg := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) ≠ 0
  let S_sing := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_out W
  have hsing_card : Γ_sing.card ≤
      pureSingCostGen b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out lZ 1 := by
    have h1 := pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)) hF hF_box
      ht1 hj_lt hb1 hj3 ht1_ge h3t1
      (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      hch_out hc_out_t0 (l_cut := lZ) (multW := 1) (by omega) le_rfl S_sing (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγR := (Finset.mem_filter.mp hγ).1
        have hγF := hrem_sub hγR
        have hnotK : γ ∉ Γ_keep := (Finset.mem_sdiff.mp hγR).2
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F (separant F) ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (Finset.mem_filter.mp hγ).2
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, fun hk =>
          hnotK (Finset.mem_filter.mpr ⟨hγF, W, Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hk⟩), hWle⟩)⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hWf.2
        have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
        have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
        rw [hBout_sh] at hQord
        exact ⟨((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
          Q_Z, hQb1, hQb2, hQnot, fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp hγ).1))⟩)
    exact h1.trans (pureSingCost_le_pureSingCostGen (hb1_cap.trans (by decide)) hc_out_t0 hc_out_pos)
  let p_f : Shape := ⟨max b1 j1, j1, t1⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨le_max_right _ _, h3t1⟩
  have hreg_card := Koala6978.Jet4.Subcase2b5D.bkk_4cut_gen_5D_bvp
    (hm.mono ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)))
    F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge ⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩
    (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp hγ).1))
    Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
    false true false
    (fun γ hγ => hQ₁ord γ (hrem_sub (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2)
    (by dsimp [p_f]; have h1 : max b1 j1 ≤ 308 := by omega
        have h2 : 308 * 35000 < K1.p := by decide
        exact lt_of_le_of_lt (Nat.mul_le_mul h1 hc1_bcap) h2)
    c_out hch_out hc_out_t0 hc_out_pos1 (lZ := lZ) (by omega)
    S_keep_Q₁ (by simp) (by simp)
    (fun γ hγ W hW hWle => by
      have hγR := (Finset.mem_filter.mp hγ).1
      exact (Finset.mem_sdiff.mp hγR).2 (Finset.mem_filter.mpr ⟨hrem_sub hγR, W, Finset.mem_union_right _ hW, hWle⟩))
    (fun _ => F)
    (fun W hWm _ ⟨γ, hγ, hWle⟩ => by
      have hγf := Finset.mem_filter.mp hγ
      refine ⟨⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩,
        (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
        fun hsepW => hγf.2 (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
        fun γ' hγ' _ => ⟨hon γ' (hrem_sub (Finset.mem_filter.mp hγ').1), (Finset.mem_filter.mp hγ').2⟩⟩)
    (fun W hWm hWnot _ _ => by
      have hnot_geo : ¬ IsGeoKeptSurface B_out W := fun hk => hWnot (Finset.mem_filter.mpr ⟨hWm, hk⟩)
      obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hnot_geo
      have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
      have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
      rw [hBout_sh] at hQord
      exact Or.inl ⟨rfl, Q_Z, hQb1, hQb2, hQnot, fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp hγ).1))⟩)
  dsimp only [p_f] at hreg_card
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by
    rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0; subst hc1_t0; rfl
  have hcov_rem : Γ_rem ⊆ Γ_sing ∪ Γ_reg := fun γ hγ => by
    by_cases hs : atJet (separant F) (extend (s γ)) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
  have htot := (Finset.card_le_card hcov_rem).trans (Finset.card_union_le _ _)
  have hS_card : S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 := by
    have h1 := (Finset.card_le_card (Finset.filter_subset (fun W => IsGeoKeptSurface B_out W) _)).trans
      (minPrimes_card_le_mul_b hF ht1 hproper_sep)
    have h2 := (Finset.card_le_card (Finset.filter_subset (fun W => IsGeoKeptSurface B_out W) _)).trans
      (minPrimes_card_le_mul_b hF ht1 hproper₁)
    have hsep_b : (shape (separant F)).b ≤ (shape F).b := by
      have := (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).1
      exact this.trans (Nat.sub_le _ _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _ hsep_b)) (h2.trans (Nat.mul_le_mul_left _ hQ₁b)))
  refine ⟨Γ_keep, S_keep, Finset.filter_subset _ _, hS_card, ?_, ?_, fun γ hγ => (Finset.mem_filter.mp hγ).2⟩
  · unfold g230BvpOutCost
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, add_zero, decide_eq_true_eq] at hreg_card ⊢
    rw [hc1_eq] at hreg_card
    rw [add_comm]
    exact htot.trans (Nat.add_le_add hsing_card hreg_card)
  · intro W hW
    rcases Finset.mem_union.mp hW with hWs | hWq
    · have hWf := Finset.mem_filter.mp hWs
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel_sep hmin, hWf.2, Or.inl hmin.le⟩
    · have hWf := Finset.mem_filter.mp hWq
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hmin, hWf.2, Or.inr hmin.le⟩

theorem g230_bvp_out_factor_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_out : Bank4Data Γ s)
    {c1 c_out : BJHCap} {l1 lZ : ℕ}
    (hc1_t0 : c1.2.2 = 0) (hc1_ch : c1.2.1 ≤ c1.1) (hc1_pos : 1 ≤ c1.1 ∧ 1 ≤ c1.2.1)
    (hc1_bcap : c1.1 ≤ 35000) (hl1 : 1 ≤ l1)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920))
    (hBout_sh : B_out.shift + 1 = lZ)
    {F : Row 4} (hF : Irreducible F)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁b : (shape Q₁).b ≤ c1.1) (hQ₁j : (shape Q₁).j ≤ c1.2.1)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 308) (hj1_cap : j1 ≤ 129) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 ∧
      (Γ_F \ Γ_keep).card ≤ g230BvpOutCost b1 j1 t1 c1 l1 c_out lZ c_out lZ ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_out W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  obtain ⟨Γ_k, S_k, h1, h2, h3, h4, h5⟩ := g230_bvp_out_factor_bound_76_pair hm hsub B_out
    hc1_t0 hc1_ch hc1_pos hc1_bcap hl1 hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hBout_sh
    hF hproper₁ hQ₁b hQ₁j hQ₁ord hF_box ht1 hb1_cap hj1_cap ht1_ge h3t1 hon
  exact ⟨Γ_k, S_k, h1, h2, h3, fun W hW => let h := h4 W hW; ⟨h.1, h.2.1, h.2.2.1⟩, h5⟩

theorem g230_enx_sound_factor_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_out : Bank4Data Γ s)
    {c1 c_out : BJHCap} {l1 lZ : ℕ} (addPr : Bool)
    (hc1_t0 : c1.2.2 = 0) (hc1_ch : c1.2.1 ≤ c1.1) (hc1_pos : 1 ≤ c1.1 ∧ 1 ≤ c1.2.1)
    (hc1_bcap : c1.1 ≤ 35000) (hc1_jcap : c1.2.1 ≤ 15000) (hl1 : 1 ≤ l1) (hl1_cap : l1 ≤ 500)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920))
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000)
    (hBout_sh : B_out.shift + 1 = lZ) (hlZ_cap : lZ ≤ 500)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F)
    {Q₁ Q_PR : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁b : (shape Q₁).b ≤ c1.1) (hQ₁j : (shape Q₁).j ≤ c1.2.1)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (haddPr_eq : addPr = false → Q₁ = Q_PR)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 120) (hj1_cap : j1 ≤ 45) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 ∧
      (Γ_F \ Γ_keep).card ≤ g230EnxSoundCost b1 j1 t1 c1 l1 c_out lZ c_out lZ addPr ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_out W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  classical
  have hc_out_pos1 : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1 :=
    ⟨by rcases hc_out_pos.1 with h | h <;> omega, by rcases hc_out_pos.2 with h | h <;> omega⟩
  have hshF := shape4_toGen F
  have h3tF : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjtF : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have hFb1 : 1 ≤ (shape F).b := by omega
  have hb1 : 1 ≤ b1 := hFb1.trans hF_box.1
  have hj3 : 3 ≤ j1 := by omega
  have hK1p : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_core hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hrel_sep := isRelPrime_toGeneric_core hF hproper_sep
  have hrel₁ := isRelPrime_toGeneric_core hF hproper₁
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by
    rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0; subst hc1_t0; rfl
  let pb := max b1 j1
  let bf := max pb (max (j1 + 1) 5)
  let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let c4E : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133669
  let c4B : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133444
  let p_f : Shape := ⟨pb, j1, t1⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨le_max_right _ _, h3t1⟩
  have hF_pf : InBox (shape F) p_f := ⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩
  have hprod_lt : p_f.b * c1.1 < K1.p := by
    have h1 : p_f.b ≤ 120 := by dsimp [p_f, pb]; omega
    have h2 : 120 * 35000 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 hc1_bcap) h2
  let AllQ1 := (intersectionIdeal F Q₁).minimalPrimesFinset
  let S_keep_sep := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => IsGeoKeptSurface B_out W
  let S_keep_Q₁ := AllQ1.filter fun W => IsGeoKeptSurface B_out W
  let S_keep := S_keep_sep ∪ S_keep_Q₁
  let Γ_keep := Γ_F.filter fun γ => ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ))
  let Γ_rem := Γ_F \ Γ_keep
  have hrem_sub : Γ_rem ⊆ Γ_F := Finset.sdiff_subset
  let Γ_sing := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) = 0
  let Γ_reg := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) ≠ 0
  let S_rem := AllQ1 \ S_keep_Q₁
  let S_ni := S_rem.filter fun W => ¬ Invariant F W
  let S_pr := S_rem.filter fun W => Invariant F W ∧ addPr = true ∧ toGeneric Q_PR ∉ W
  let S_good := S_rem.filter fun W => Invariant F W ∧ (addPr = false ∨ toGeneric Q_PR ∈ W)
  let Γ_ni := Γ_reg.filter fun γ => ∃ W ∈ S_ni, W ≤ markIdeal (extend (s γ))
  let Γ_pr := Γ_reg.filter fun γ => ∃ W ∈ S_pr, W ≤ markIdeal (extend (s γ))
  let Γ_cont := Γ_reg.filter fun γ => ∃ W ∈ S_good, W ≤ markIdeal (extend (s γ)) ∧
    (toGeneric (K1_13_6.membershipTest F) ∈ W ∨
      ∃ C4 : Ideal GeoJets, toGeneric (K1_13_6.membershipTest F) ∉ W ∧
        (divisorIdeal W (K1_13_6.membershipTest F)).IsMinimalPrime C4 ∧ Invariant F C4 ∧ C4 ≤ markIdeal (extend (s γ)))
  let Γ_enx := Γ_reg \ (Γ_ni ∪ Γ_pr ∪ Γ_cont)
  -- 1. `Γ_sing` via `pure_sing_bound_77`!
  let S_sing := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_out W
  have hsing_card : Γ_sing.card ≤ pureSingCostGen b1 j1 t1 c0 c_out lZ 1 := by
    have h1 := pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)) hF hF_box
      ht1 hj_lt hb1 hj3 ht1_ge h3t1
      (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      hch_out hc_out_t0 (l_cut := lZ) (multW := 1) (by omega) le_rfl S_sing (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγR := (Finset.mem_filter.mp hγ).1
        have hγF := hrem_sub hγR
        have hnotK : γ ∉ Γ_keep := (Finset.mem_sdiff.mp hγR).2
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F (separant F) ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (Finset.mem_filter.mp hγ).2
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, fun hk =>
          hnotK (Finset.mem_filter.mpr ⟨hγF, W, Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hk⟩), hWle⟩)⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hWf.2
        have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
        have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
        rw [hBout_sh] at hQord
        exact ⟨((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
          Q_Z, hQb1, hQb2, hQnot, fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp hγ).1))⟩)
    exact h1.trans (pureSingCost_le_pureSingCostGen (hb1_cap.trans (by decide)) hc_out_t0 hc_out_pos)
  -- 2. `Γ_ni` via `bkk_4cut_gen_5D_bvp_cov` (`includeInv = true, hasS0 = false, noS2 = false`)!
  have hni_sub : Γ_ni ⊆ Γ := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub))
  have hni_card : Γ_ni.card ≤ mainSharedCostBvp c0 c1 c2 c1 c4B l1 1 + bvpTerm c0 c1 c2 c3p c4B 1 +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) := by
    have h1 := bkk_4cut_gen_5D_bvp_cov (hm.mono hni_sub)
      F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
      (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))
      Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
      true false false
      (fun γ hγ => hQ₁ord γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
      (fun _ => hprod_lt) (c1.1, c1.2.1, 0) ⟨by simp, hc1_ch⟩ rfl hc1_pos (lZ := 1) le_rfl
      (AllQ1 \ S_ni) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (by simp)
      (fun γ hγ => by
        obtain ⟨W, hWni, hWle⟩ := (Finset.mem_filter.mp hγ).2
        have hWAll := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hWni).1).1
        exact ⟨W, hWAll, fun h => (Finset.mem_sdiff.mp h).2 hWni, hWle⟩)
      (fun _ => F)
      (fun W hWm _ ⟨γ, hγ, hWle⟩ => by
        have hγreg := Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1
        refine ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
          fun hsepW => hγreg.2 (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
          fun γ' hγ' _ => ⟨hon γ' (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).1),
            (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).2⟩⟩)
      (fun W hWm hnot _ _ => by
        have hWni : W ∈ S_ni := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
        exact Or.inr ⟨rfl, rfl, (Finset.mem_filter.mp hWni).2⟩)
    dsimp only [p_f] at h1
    rw [hc1_eq] at h1
    simpa only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, add_zero, decide_eq_true_eq] using h1
  -- 3. `Γ_pr` via `bkk_4cut_gen_5D_bvp_cov` (`includeInv = false, hasS0 = true, noS2 = false`) when `addPr = true`!
  have hpr_sub : Γ_pr ⊆ Γ := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub))
  have hpr_card : Γ_pr.card ≤ if addPr then
      mainSharedCostBvp c0 c1 c2 (4024, 1679, 0) c4B l1 1 +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 (4024, 1679, 0) (4024, 1679, 0)) (13824 * l1)
    else 0 := by
    cases hadd : addPr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hemp : Γ_pr = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
        obtain ⟨W, hWpr, _⟩ := (Finset.mem_filter.mp hγ).2
        have := (Finset.mem_filter.mp hWpr).2.2.1; rw [hadd] at this; exact absurd this (by decide)
      rw [hemp]; simp
    · simp only [↓reduceIte]
      have h1 := bkk_4cut_gen_5D_bvp_cov (hm.mono hpr_sub)
        F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
        (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))
        Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
        false true false
        (fun γ hγ => hQ₁ord γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
          (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
        (fun h => absurd h (by decide)) (4024, 1679, 0) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (lZ := 1) le_rfl
        (AllQ1 \ S_pr) (by simp) (by simp)
        (fun γ hγ => by
          obtain ⟨W, hWpr, hWle⟩ := (Finset.mem_filter.mp hγ).2
          have hWAll := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hWpr).1).1
          exact ⟨W, hWAll, fun h => (Finset.mem_sdiff.mp h).2 hWpr, hWle⟩)
        (fun _ => F)
        (fun W hWm _ ⟨γ, hγ, hWle⟩ => by
          have hγreg := Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1
          refine ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
            fun hsepW => hγreg.2 (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
            fun γ' hγ' _ => ⟨hon γ' (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).1),
              (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).2⟩⟩)
        (fun W hWm hnot _ _ => by
          have hWpr : W ∈ S_pr := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
          exact Or.inl ⟨rfl, Q_PR, hQPR_box.1, hQPR_box.2, (Finset.mem_filter.mp hWpr).2.2.2,
            fun γ hγ _ => hQPR_ord γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2⟩)
      dsimp only [p_f] at h1
      rw [hc1_eq] at h1
      simpa only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, add_zero, mul_one,
        Nat.sub_self, max_eq_left (Nat.zero_le 1), decide_eq_true_eq] using h1
  -- 4. `Γ_cont` via `continued_marks_sing_bound_77` (since `toGeneric Q_PR ∈ W → intersectionIdeal F Q_PR ≤ W`!)
  have hcont_card : Γ_cont.card ≤ 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * c1.1) + 2 * 133671 * (bf * c1.1) := by
    refine continued_marks_sing_bound_77 (Γc := Γ_cont) hm
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)))
      BadPairs hBad (fun γ hγ => hnot_g2 γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))
      F Q₁ hF ht1 hproper₁ (bF := bf) (bQ1 := c1.1)
      (hF_box.1.trans ((le_max_left b1 j1).trans (le_max_left _ _))) hQ₁b
      (fun _ => F) (fun _ _ => hF_box.1.trans ((le_max_left b1 j1).trans (le_max_left _ _)))
      (fun γ hγ => by
        obtain ⟨W, hWgood, hWle, hcont⟩ := (Finset.mem_filter.mp hγ).2
        have hWspec := (Finset.mem_filter.mp hWgood).2
        have hWAll := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hWgood).1).1
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWAll
        have hγreg := Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1
        have hFW : toGeneric F ∈ W := hWm.1.2 (Ideal.subset_span (Set.mem_insert _ _))
        have hQPRW : toGeneric Q_PR ∈ W := by
          rcases hWspec.2 with haddF | hmem
          · rw [← haddPr_eq haddF]; exact hWm.1.2 (Ideal.subset_span (Or.inr rfl))
          · exact hmem
        have hsepW : toGeneric (separant F) ∉ W := fun hs => hγreg.2 (K1_13_6_1.mem_markIdeal.mp (hWle hs))
        refine ⟨W, hWm, hFW, hsepW, hWspec.1, hWle, hγreg.2, ⟨(F, Q_PR), hQPR_pair, ?_⟩, hcont⟩
        rw [intersectionIdeal, Ideal.span_le]; intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact hFW
        · rw [Set.mem_singleton_iff.mp hx']; exact hQPRW)
  -- 5. `Γ_enx` via `bkk_4cut_gen_5D_enext_cov` (`noS2 = false`)!
  have henx_sub : Γ_enx ⊆ Γ := (Finset.sdiff_subset.trans (Finset.filter_subset _ _)).trans (hrem_sub.trans hsub)
  have hen_card : Γ_enx.card ≤
      mainSharedCostEnx c0 c1 c2 c_out c4E l1 lZ +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (lZ - 1)) := by
    have h1 := bkk_4cut_gen_5D_enext_cov (hm.mono henx_sub)
      F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
      (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1))
      Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩
      hc1_bcap hc1_jcap hl1 false
      (fun γ hγ => hQ₁ord γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1)
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2)
      c_out hch_out hc_out_t0 hc_out_pos1 hc_out_b hc_out_j (lZ := lZ) (by omega)
      (by omega : 2 * max l1 lZ ≤ 1000) (AllQ1 \ S_good)
      (fun W hWm _ _ => by
        have hWmin := Ideal.mem_minimalPrimesFinset.mp hWm
        have hle1 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper₁).1 W hWmin).2.2
        have hle2 : (shape F).b * (shape Q₁).b < K1.p :=
          (Nat.mul_le_mul hF_pf.1 hQ₁b).trans_lt hprod_lt
        exact K1_13_6_3_1_1.proof F Q₁ W hWmin (hle1.trans_lt (by exact_mod_cast hle2)))
      (by simp)
      (fun γ hγ => by
        have hγs := Finset.mem_sdiff.mp hγ
        have hγreg := Finset.mem_filter.mp hγs.1
        have hγF := hrem_sub hγreg.1
        have hnotK := (Finset.mem_sdiff.mp hγreg.1).2
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F Q₁ ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']
            exact K1_13_6_1.mem_markIdeal.mpr (Koala6978.Jet4.Subcase2b5D.atJet_eq_zero_of_orderAt_5d (hQ₁ord γ hγF hγreg.2) hl1)
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        have hWAll : W ∈ AllQ1 := Ideal.mem_minimalPrimesFinset.mpr hWm
        have hWrem : W ∈ S_rem := Finset.mem_sdiff.mpr ⟨hWAll, fun hk =>
          hnotK (Finset.mem_filter.mpr ⟨hγF, W, Finset.mem_union_right _ hk, hWle⟩)⟩
        have hInv : Invariant F W := by
          by_contra hni
          exact hγs.2 (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hγs.1, W, Finset.mem_filter.mpr ⟨hWrem, hni⟩, hWle⟩)))
        have hPR : addPr = false ∨ toGeneric Q_PR ∈ W := by
          by_cases hadd : addPr = true
          · by_cases hmem : toGeneric Q_PR ∈ W
            · exact Or.inr hmem
            · exfalso; exact hγs.2 (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hγs.1, W, Finset.mem_filter.mpr ⟨hWrem, hInv, hadd, hmem⟩, hWle⟩)))
          · exact Or.inl (Bool.eq_false_iff.mpr hadd)
        have hWgood : W ∈ S_good := Finset.mem_filter.mpr ⟨hWrem, hInv, hPR⟩
        exact ⟨W, hWAll, fun h => (Finset.mem_sdiff.mp h).2 hWgood, hWle⟩)
      (fun _ => F)
      (fun W hWm hnot ⟨γ₀, hγ₀, hWle₀⟩ => by
        have hWgood : W ∈ S_good := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
        have hγ₀s := Finset.mem_sdiff.mp hγ₀
        have hγ₀reg := Finset.mem_filter.mp hγ₀s.1
        have hsepW : toGeneric (separant F) ∉ W := fun hs => hγ₀reg.2 (K1_13_6_1.mem_markIdeal.mp (hWle₀ hs))
        have hmem_not : toGeneric (K1_13_6.membershipTest F) ∉ W := fun hm' => by
          have hmc : γ₀ ∈ Γ_cont := Finset.mem_filter.mpr ⟨hγ₀s.1, W, hWgood, hWle₀, Or.inl hm'⟩
          exact hγ₀s.2 (Finset.mem_union_right _ hmc)
        refine ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
          hsepW, (Finset.mem_filter.mp hWgood).2.1, hmem_not,
          fun γ hγ _ => ⟨hon γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1),
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2⟩,
          fun C4 hC4m hC4inv γ hγ hC4le =>
            (Finset.mem_sdiff.mp hγ).2 (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, W, hWgood,
                (le_sup_left.trans hC4m.le).trans hC4le, Or.inr ⟨C4, hmem_not, hC4m, hC4inv, hC4le⟩⟩))⟩)
      (fun W hWm hnot _ _ => by
        have hWgood : W ∈ S_good := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
        have hnot_geo : ¬ IsGeoKeptSurface B_out W := fun hk =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hWgood).1).2 (Finset.mem_filter.mpr ⟨hWm, hk⟩)
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hnot_geo
        have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
        have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
        rw [hBout_sh] at hQord
        exact ⟨Q_Z, hQb1, hQb2, hQnot,
          fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1))⟩)
    dsimp only [p_f] at h1
    rw [hc1_eq] at h1
    simpa only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, decide_eq_true_eq] using h1
  -- Combine all 5 pieces!
  have hcov : Γ_rem ⊆ Γ_sing ∪ (Γ_ni ∪ Γ_pr ∪ Γ_cont ∪ Γ_enx) := fun γ hγ => by
    by_cases hs : atJet (separant F) (extend (s γ)) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
    · have hr : γ ∈ Γ_reg := Finset.mem_filter.mpr ⟨hγ, hs⟩
      by_cases hu : γ ∈ Γ_ni ∪ Γ_pr ∪ Γ_cont
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hu)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hu⟩))
  have hS_card : S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 := by
    have h1 := (Finset.card_le_card (Finset.filter_subset (fun W => IsGeoKeptSurface B_out W) _)).trans
      (minPrimes_card_le_mul_b hF ht1 hproper_sep)
    have h2 := (Finset.card_le_card (Finset.filter_subset (fun W => IsGeoKeptSurface B_out W) _)).trans
      (minPrimes_card_le_mul_b hF ht1 hproper₁)
    have hsep_b : (shape (separant F)).b ≤ (shape F).b := by
      have := (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).1
      exact this.trans (Nat.sub_le _ _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _ hsep_b)) (h2.trans (Nat.mul_le_mul_left _ hQ₁b)))
  refine ⟨Γ_keep, S_keep, Finset.filter_subset _ _, hS_card, ?_, ?_, fun γ hγ => (Finset.mem_filter.mp hγ).2⟩
  · have htot1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have htot2 := Finset.card_union_le (Γ_ni ∪ Γ_pr ∪ Γ_cont) Γ_enx
    have htot3 := Finset.card_union_le (Γ_ni ∪ Γ_pr) Γ_cont
    have htot4 := Finset.card_union_le Γ_ni Γ_pr
    have hsum : Γ_rem.card ≤ Γ_enx.card + Γ_ni.card + Γ_pr.card + Γ_cont.card + Γ_sing.card := by omega
    unfold g230EnxSoundCost
    dsimp only [pb, bf, jf, c0, c2, c3p, c4E, c4B] at hen_card hni_card hpr_card hcont_card hsing_card ⊢
    exact hsum.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hen_card hni_card) hpr_card) hcont_card) hsing_card)
  · intro W hW
    rcases Finset.mem_union.mp hW with hWs | hWq
    · have hWf := Finset.mem_filter.mp hWs
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel_sep hmin, hWf.2⟩
    · have hWf := Finset.mem_filter.mp hWq
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hmin, hWf.2⟩

/-! ### Section 5: Tile Dispatchers (`P8k60`, `PR0`, `Pers24B \ PR0`, `G_230 \ Pers24B`) -/

theorem exists_cut_of_bank_weff1 {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (hBsh : B.shift = 0)
    {F : Row 4} (hF_gen : Irreducible (toGen F))
    {b0 j0 t0 l1 : ℕ} (hl1 : 1 ≤ l1)
    (hb : b0 ≤ (shape F).b) (hj : j0 ≤ (shape F).j) (ht : t0 ≤ (shape F).t)
    (hchk : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b0 j0 t0 B.symCount B.layerNeed 1 l1 = true) :
    ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ B.box.b ∧ (shape Q₁).j ≤ B.box.j ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1 := by
  have hsh := shape4_toGen F
  have hchk' : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b0 j0 t0 B.symCount
      (B.layerNeed - B.shift * B.symCount) 1 l1 = true := by
    rw [hBsh, zero_mul, Nat.sub_zero]; exact hchk
  obtain ⟨_, _, Q', _, _, _, hQ'box, _, hF_ndvd, hQ'ord, _, _, _⟩ :=
    exists_bank_cut_Weff B F hF_gen le_rfl hl1 (by rwa [hsh]) (by rwa [hsh]) (by rwa [hsh]) hchk'
  refine ⟨Q', hF_ndvd, hQ'box.1, hQ'box.2.1, fun γ hγ hsep => ?_⟩
  have h1 := hQ'ord γ hγ (not_orderAt_two_of_separant_ne_zero hsep)
  rwa [hBsh, zero_add] at h1

theorem exists_cut_of_not_kept_bank {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {F : Row 4} (hF_gen : Irreducible (toGen F))
    (hnot : ¬ IsKeptFactor B (toGen F)) :
    ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ B.box.b ∧ (shape Q₁).j ≤ B.box.j ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) (B.shift + 1) := by
  obtain ⟨_, _, Q', _, _, _, hQ'box, hndvd, hQ'ord, _, _⟩ :=
    exists_bank_cut_of_not_kept B F hF_gen hnot
  exact ⟨Q', fun ⟨R, hR⟩ => hndvd ⟨toGen R, by rw [hR, map_mul]⟩, hQ'box.1, hQ'box.2.1, hQ'ord⟩

theorem exists_cut_of_not_kept_bank_shrunk {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {F : Row 4} (hF_gen : Irreducible (toGen F))
    (hall : ∀ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, ∀ P ∈ B.U r, toGen F ∣ P)
    (hnot : ¬ IsKeptFactor B (toGen F)) :
    ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ B.box.b - (shape F).b ∧ (shape Q₁).j ≤ B.box.j - (shape F).j ∧
      InBox (shape Q₁) B.box ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) (B.shift + 1) := by
  obtain ⟨r, k, Q', hr, _, hQ0, hQ'box, hndvd, hQ'ord, _, ⟨u, hu0, huU⟩⟩ :=
    exists_bank_cut_of_not_kept B F hF_gen hnot
  have hdvd_u : toGen F ∣ u • toGen (F ^ k * Q') := hall r hr _ huU
  have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
  have hdvd_prod : toGen F ∣ toGen (F ^ k * Q') := by
    have h1 : u • toGen (F ^ k * Q') = MvPolynomial.C u * toGen (F ^ k * Q') := by
      rw [MvPolynomial.C_mul']
    rw [h1] at hdvd_u; exact hCu.dvd_mul_left.mp hdvd_u
  have hk1 : 1 ≤ k := by
    by_contra hk0; push Not at hk0
    have hke : k = 0 := by omega
    rw [hke, pow_zero, one_mul] at hdvd_prod
    exact hndvd hdvd_prod
  have hr1 : r ∈ Finset.Icc 1 B.maxOrder :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  have hsupp_P : (u • toGen (F ^ k * Q')).support ⊆ B.cols := B.hsupp r hr1 _ huU
  have hsupp_eq : (toGen (F ^ k * Q')).support = (u • toGen (F ^ k * Q')).support := by
    ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul, mul_ne_zero_iff,
      hu0, ne_eq, not_false_eq_true, true_and]
  have hprod_box : InBox (shape (F ^ k * Q')) B.box := by
    have h1 : (F ^ k * Q').support = (toGen (F ^ k * Q')).support := by
      ext m; simp only [MvPolynomial.mem_support_iff, toGen, MvPolynomial.coeff_map, ne_eq,
        map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)]
    exact Koala6978.Jet4.Subcase2bRow4.inBox_of_support_subset_cols B (h1.symm ▸ hsupp_eq.symm ▸ hsupp_P)
  have hQ'gen0 : toGen Q' ≠ 0 := fun h => hQ0 (toGen_injective_core (h.trans (map_zero _).symm))
  have hmul := shape4_mul_eq (k := GenericField) (pow_ne_zero k hF_gen.ne_zero) hQ'gen0
  have hpow_le : (shape4 (toGen F)).b ≤ (shape4 (toGen F ^ k)).b ∧ (shape4 (toGen F)).j ≤ (shape4 (toGen F ^ k)).j := by
    have hsp := pow_succ (toGen F) (k - 1)
    have hkeq : k - 1 + 1 = k := by omega
    rw [hkeq] at hsp
    have hm2 := shape4_mul_eq (k := GenericField) (pow_ne_zero (k - 1) hF_gen.ne_zero) hF_gen.ne_zero
    rw [← hsp] at hm2; exact ⟨by omega, by omega⟩
  rw [← map_pow, ← map_mul, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
  rw [← map_pow, shape4_toGen, shape4_toGen] at hpow_le
  have hpb := hprod_box.1; have hpj := hprod_box.2.1
  rcases hmul with ⟨hmb, hmj, _⟩
  exact ⟨Q', fun ⟨R, hR⟩ => hndvd ⟨toGen R, by rw [hR, map_mul]⟩, by omega, by omega, hQ'box, hQ'ord⟩

theorem exists_cut_of_rg_weff1_tw {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (hBsh : B.shift = 0)
    (rg : ∀ r ∈ Finset.Icc 1 B.maxOrder, Fin (B.d r) → Row 4)
    (hspan : ∀ r (hr : r ∈ Finset.Icc 1 B.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg r hr i))) = B.U r)
    (hrg_props : ∀ r (hr : r ∈ Finset.Icc 1 B.maxOrder) (i : Fin (B.d r)),
      rg r hr i ≠ 0 ∧ InBox (shape (rg r hr i)) B.box ∧ K1_13.TrueWeightLE (rg r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg r hr i) (extend (s γ)) r)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    {b0 j0 t0 l1 : ℕ} (hl1 : 1 ≤ l1)
    (hb : b0 ≤ (shape F).b) (hj : j0 ≤ (shape F).j) (ht : t0 ≤ (shape F).t)
    (hchk : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b0 j0 t0 B.symCount B.layerNeed 1 l1 = true) :
    ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ B.box.b ∧ (shape Q₁).j ≤ B.box.j ∧
      K1_13.TrueWeightLE Q₁ 2000000000 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1 := by
  have hsh := shape4_toGen F
  have hchk' : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b0 j0 t0 B.symCount
      (B.layerNeed - B.shift * B.symCount) 1 l1 = true := by
    rw [hBsh, zero_mul, Nat.sub_zero]; exact hchk
  obtain ⟨r, k, Q', hr, hrReq, _, _, hndvd, _, _, _, ⟨u, hu0, huU⟩, _⟩ :=
    exists_bank_cut_Weff B F hF_gen le_rfl hl1 (by rwa [hsh]) (by rwa [hsh]) (by rwa [hsh]) hchk'
  have hr1 : r ∈ Finset.Icc 1 B.maxOrder :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  have hnot_k1 : ¬ toGen F ^ (k + 1) ∣ u • toGen (F ^ k * Q') := by
    intro hd
    have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
    have h1 : u • toGen (F ^ k * Q') = MvPolynomial.C u * (toGen F ^ k * toGen Q') := by
      rw [MvPolynomial.C_mul', map_mul, map_pow]
    rw [h1] at hd
    have hd2 : toGen F ^ (k + 1) ∣ toGen F ^ k * toGen Q' := hCu.dvd_mul_left.mp hd
    rw [pow_succ] at hd2
    exact hndvd ((mul_dvd_mul_iff_left (pow_ne_zero k hF_gen.ne_zero)).mp hd2)
  have hex_i : ∃ i : Fin (B.d r), ¬ toGen F ^ (k + 1) ∣ toGen (rg r hr1 i) := by
    by_contra hall; push Not at hall
    rw [← hspan r hr1] at huU
    have hd_all : ∀ P ∈ Submodule.span GenericField (Set.range (fun i => toGen (rg r hr1 i))), toGen F ^ (k + 1) ∣ P := fun P hP =>
      Submodule.span_induction (p := fun q _ => toGen F ^ (k + 1) ∣ q)
        (fun _ hx => by obtain ⟨i, rfl⟩ := hx; exact hall i)
        (dvd_zero _)
        (fun _ _ _ _ ih1 ih2 => dvd_add ih1 ih2)
        (fun a _ _ ih => by rw [← MvPolynomial.C_mul']; exact dvd_mul_of_dvd_right ih _) hP
    exact hnot_k1 (hd_all _ huU)
  obtain ⟨i, hi_ndvd⟩ := hex_i
  have hsp := hrg_props r hr1 i
  obtain ⟨k', Q₁, hmul_eq, hQ₁_ndvd⟩ :=
    Koala6978.Jet4.Subcase2bRoute.exists_pow_mul_not_dvd_row4 hF ht1 hsp.1
  have hQ₁0 : Q₁ ≠ 0 := fun h0 => hsp.1 (by rw [hmul_eq, h0, mul_zero])
  have hk'_le : k' ≤ k := by
    by_contra hgt; push Not at hgt
    exact hi_ndvd (by rw [hmul_eq, map_mul, map_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have hF0 : F ≠ 0 := hF.ne_zero
  have hQ₁box : InBox (shape Q₁) B.box := by
    have hm := shape4_mul_eq (k := GenericField) (pow_ne_zero k' hF_gen.ne_zero)
      (fun h => hQ₁0 (toGen_injective_core (h.trans (map_zero _).symm)))
    rw [← map_pow, ← map_mul, ← hmul_eq, shape4_toGen, shape4_toGen, shape4_toGen] at hm
    have h1 := hsp.2.1.1; have h2 := hsp.2.1.2.1; have h3 := hsp.2.1.2.2
    rcases hm with ⟨hmb, hmj, hmt⟩
    exact ⟨by omega, by omega, by omega⟩
  have hQ₁_tw : K1_13.TrueWeightLE Q₁ 2000000000 :=
    Koala6978.Jet4.Subcase2b5D.trueWeight_of_dvd hsp.1 (mul_comm Q₁ (F ^ k') ▸ hmul_eq) hsp.2.2.1
  have hr_ge : k + l1 ≤ r := by
    have h1 := Koala6978.Jet4.Subcase2bBoxUb.rReq_ge (M := 1) (W_eff := l1) (k := k) (m := 1) le_rfl le_rfl
    rw [hBsh, Nat.sub_zero] at hrReq; omega
  refine ⟨Q₁, hQ₁_ndvd, hQ₁box.1, hQ₁box.2.1, hQ₁_tw,
    fun γ hγ hsep => ?_⟩
  have hord_R := hsp.2.2.2 γ hγ
  rw [hmul_eq] at hord_R
  have hord_F2 : ¬ OrderAt F (extend (s γ)) 2 := not_orderAt_two_of_separant_ne_zero hsep
  have hord_Q := Koala6978.Jet4.Subcase2bSing.orderAt_div_pow_ge (M := 1) hord_R hord_F2
  exact fun m hm => (by omega : l1 ≤ r - 1 * k').trans (hord_Q m hm)

private theorem exists_p8k60_tile {b j t : ℕ} (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j)
    (hj3 : 3 ≤ j) (hj20 : j ≤ 21) (hb_lo : max 1 ((j - t + 1) / 2) ≤ b) (hb_hi : b ≤ p8k60MaxB j) :
    ∃ T ∈ p8k60Tiles, T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1 := by
  have h1 := List.all_eq_true.mp p8k60Tiles_cover (j - 3) (List.mem_range.mpr (by omega))
  simp only [show j - 3 + 3 = j by omega] at h1
  have h2 := List.all_eq_true.mp h1 (t - 1) (List.mem_range.mpr (by omega))
  simp only [show t - 1 + 1 = t by omega] at h2
  have h3 := List.all_eq_true.mp h2 (b - max 1 ((j - t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show b - max 1 ((j - t + 1) / 2) + max 1 ((j - t + 1) / 2) = b by omega] at h3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp h3
  exact ⟨T, hTm, by simpa only [decide_eq_true_eq] using hTb⟩

private theorem exists_pr0_tile {b j t : ℕ} (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j)
    (hj3 : 3 ≤ j) (hj9 : j ≤ 10) (hb_lo : max 1 ((j - t + 1) / 2) ≤ b) (hb_hi : b ≤ pr0Sh0MaxB j) :
    ∃ T ∈ persPr0Tiles, T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1 := by
  have h1 := List.all_eq_true.mp persPr0Tiles_cover (j - 3) (List.mem_range.mpr (by omega))
  simp only [show j - 3 + 3 = j by omega] at h1
  have h2 := List.all_eq_true.mp h1 (t - 1) (List.mem_range.mpr (by omega))
  simp only [show t - 1 + 1 = t by omega] at h2
  have h3 := List.all_eq_true.mp h2 (b - max 1 ((j - t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show b - max 1 ((j - t + 1) / 2) + max 1 ((j - t + 1) / 2) = b by omega] at h3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp h3
  exact ⟨T, hTm, by simpa only [decide_eq_true_eq] using hTb⟩

private theorem exists_pnp_tile {b j t : ℕ} (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j)
    (hb_lo : max 1 ((j - t + 1) / 2) ≤ b) (hpers : isPers24BShape2b b j t = true) :
    ∃ T ∈ persNotPr0Tiles, T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1 := by
  have hp := hpers
  unfold isPers24BShape2b at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have hj3 : 3 ≤ j := by omega
  have hj10 : j ≤ 10 := hp.1.2
  have hb38 : b ≤ 38 := by
    have hmb : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j ≤ 38 := by
      have hc : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hp.2.trans hmb
  have h1 := List.all_eq_true.mp persNotPr0Tiles_cover (j - 3) (List.mem_range.mpr (by omega))
  simp only [show j - 3 + 3 = j by omega] at h1
  have h2 := List.all_eq_true.mp h1 (t - 1) (List.mem_range.mpr (by omega))
  simp only [show t - 1 + 1 = t by omega] at h2
  have h3 := List.all_eq_true.mp h2 (b - max 1 ((j - t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show b - max 1 ((j - t + 1) / 2) + max 1 ((j - t + 1) / 2) = b by omega, hpers,
    Bool.not_true, Bool.false_or] at h3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp h3
  exact ⟨T, hTm, by simpa only [decide_eq_true_eq] using hTb⟩

private theorem exists_np_tile {b j t : ℕ} (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j)
    (hj3 : 3 ≤ j) (hj31 : j ≤ 31) (hb_lo : max 1 ((j - t + 1) / 2) ≤ b) (hb_hi : b ≤ g230Sh0MaxB j)
    (hnp : isPers24BShape2b b j t = false) :
    ∃ T ∈ g230NpTiles, T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1 := by
  have h1 := List.all_eq_true.mp g230NpTiles_cover (j - 3) (List.mem_range.mpr (by omega))
  simp only [show j - 3 + 3 = j by omega] at h1
  have h2 := List.all_eq_true.mp h1 (t - 1) (List.mem_range.mpr (by omega))
  simp only [show t - 1 + 1 = t by omega] at h2
  have h3 := List.all_eq_true.mp h2 (b - max 1 ((j - t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show b - max 1 ((j - t + 1) / 2) + max 1 ((j - t + 1) / 2) = b by omega, hnp,
    Bool.false_or] at h3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp h3
  exact ⟨T, hTm, by simpa only [decide_eq_true_eq] using hTb⟩

theorem g230_dispatch_p8k60 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K60 B_8K30 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sym : B_8K60.symCount = symCount8000)
    (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 55)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 25)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept60 : IsKeptFactor B_8K60 (toGen F))
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 235000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_8K30 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh60 := (kept_p8k60_factor_shape B_8K60 h60_box h60_sym h60_need h60_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept60).2 (by rwa [hsh])
  rw [hsh] at hsh60
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_p8k60_tile ht1 h3t hsh60.1 hsh60.2.1 (by omega) hsh60.2.2
  have hchk := List.all_eq_true.mp p8k60Tiles_all_ok T hTm
  unfold checkP8k60Tile at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTb_cap : T.b1 ≤ 120 := by
    have : T.b1 ≤ 72 := by
      have h1 : p8k60Tiles.all (fun t => decide (t.b1 ≤ 72 ∧ t.j1 ≤ 21 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
      exact (by simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm : T.b1 ≤ 72 ∧ _).1
    omega
  have hTj_cap : T.j1 ≤ 35 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p8k60Tiles.all (fun t => decide (t.j1 ≤ 21 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    have h2 : T.j1 ≤ 21 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
    omega
  have hw_mono : T.b0 + 7 * T.j0 ≤ (shape F).b + 7 * (shape F).j := by omega
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by
        have := hchk.1.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho
      exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj
      exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K30
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.l1) (lZ := 26)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1.1
    (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h30_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (hTb_cap.trans (by decide)) (hTj_cap.1.trans (by decide)) hTj_cap.2.1 hTj_cap.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hchk.1.2.trans (Nat.mul_le_mul_left _ hw_mono)), hS, hcov⟩

theorem g230_dispatch_pr0 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_24K200 B_24K1 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h200_box : B_24K200.box = ⟨32160, 13920, 4320⟩) (h200_sh : B_24K200.shift = 200)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkeptPR : IsKeptFactor B_PR0 (toGen F))
    (hnot200 : ¬ IsKeptFactor B_24K200 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 500000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hshPR := kept_pr0_factor_shape B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen.ne_zero (by rwa [hsh]) hkeptPR
  rw [hsh] at hshPR
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_pr0_tile ht1 h3t hshPR.1 hshPR.2.1 (by omega) hshPR.2.2.2.1
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) 201 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤
      500000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp persPr0Tiles_all_ok T hTm
    unfold checkPr0Tile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 36 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : persPr0Tiles.all (fun t => decide (t.b1 ≤ 36 ∧ t.j1 ≤ 10 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_24K200 hF_gen hnot200
  rw [h200_box] at hQb hQj; dsimp only at hQb hQj; rw [h200_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
    (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := 201) (lZ := 2)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
    (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hSc' : S_keep.card ≤ 1500000 := by
    have hFb : (shape F).b ≤ 36 := hb1T.trans hTspec.1
    calc S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * 32160 := hSc
      _ ≤ 36 * 36 + 36 * 32160 := Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)
      _ ≤ 1500000 := by decide
  exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_pnp_R1 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K30 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 25)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 180000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_8K30 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ := exists_pnp_tile ht1 h3t (by omega) hpers
  have hchk := List.all_eq_true.mp persNotPr0Tiles_all_ok T hTm
  unfold checkPersNotPr0Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hok1 := hchk.1.1
  have hTspec : T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : persNotPr0Tiles.all (fun t => decide (t.b1 ≤ 38 ∧ t.j1 ≤ 10 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r1l := by
    by_cases hm0 : T.r1m = 0
    · have hl1_eq : T.r1l = 1 := by have := hok1.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r1l = true := by
        have := hok1.1.2; simp [show (T.r1m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hok1.1.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K30
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.r1l) (lZ := 26)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok1.1.1.1
    (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h30_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hok1.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_pnp_R2 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K0 B_8K60 B_24K22 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 55)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 7)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F)) (hnot60 : ¬ IsKeptFactor B_8K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 765000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ := exists_pnp_tile ht1 h3t (by omega) hpers
  have hchk := List.all_eq_true.mp persNotPr0Tiles_all_ok T hTm
  unfold checkPersNotPr0Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hok2 := hchk.1.2
  have hTspec : T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : persNotPr0Tiles.all (fun t => decide (t.b1 ≤ 38 ∧ t.j1 ≤ 10 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  have hcutPR (h : T.r2l = 1 ∨ checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r2l = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r2l := by
    rcases h with h1 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, h1 ▸ ho⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hok2.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hw)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hcut8K (h : T.r2l ≤ 56 ∨ checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r2l = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 10667 ∧ (shape Q₁).j ≤ 4667 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r2l := by
    rcases h with h61 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_8K60 hF_gen hnot60
      rw [h60_box] at hb hj; dsimp only at hb hj; rw [h60_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h61.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hok2.1.1 hb0 hj0 ht0
        (by simp only [h80_box, h80_sym, h80_need]; exact hw)
      rw [h80_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  by_cases hm0 : T.r2m = 0
  · have hbr := hok2.2; rw [hm0] at hbr; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR hbr.1
    obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
      (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 8)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok2.1.1
      (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · by_cases hm1 : T.r2m = 1
    · have hbr := hok2.2; rw [hm1] at hbr
      simp only [show ((1 : ℕ) == 0) = false by decide, show ((1 : ℕ) == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
      obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
      obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
        (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 8)
        rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok2.1.1
        (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
        hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
        (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
      exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
    · by_cases hm2 : T.r2m = 2
      · have hbr := hok2.2; rw [hm2] at hbr
        simp only [show ((2 : ℕ) == 0) = false by decide, show ((2 : ℕ) == 1) = false by decide,
          show ((2 : ℕ) == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR (Or.inr hbr.1.2)
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 8) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok2.1.1 hok2.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
      · have hbr := hok2.2
        simp only [show (T.r2m == 0) = false from beq_false_of_ne hm0,
          show (T.r2m == 1) = false from beq_false_of_ne hm1,
          show (T.r2m == 2) = false from beq_false_of_ne hm2,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 8) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok2.1.1 hok2.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_pnp_R3 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_24K0 B_24K60 B_24K1 : Bank4Data Γ s)
    (h0_box : B_24K0.box = ⟨32160, 13920, 4320⟩) (h0_sym : B_24K0.symCount = symCount24000)
    (h0_need : B_24K0.layerNeed = layerNeed24000_6976) (h0_sh : B_24K0.shift = 0)
    (h60_box : B_24K60.box = ⟨32160, 13920, 4320⟩) (h60_sh : B_24K60.shift = 60)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hnot60 : ¬ IsKeptFactor B_24K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1600000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ := exists_pnp_tile ht1 h3t (by omega) hpers
  have hchk := List.all_eq_true.mp persNotPr0Tiles_all_ok T hTm
  unfold checkPersNotPr0Tile at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  have hok3 := hchk.2
  have hTspec : T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : persNotPr0Tiles.all (fun t => decide (t.b1 ≤ 38 ∧ t.j1 ≤ 10 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 32160 ∧ (shape Q₁).j ≤ 13920 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r3l := by
    rcases hok3.1.2 with h61 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_24K60 hF_gen hnot60
      rw [h60_box] at hb hj; dsimp only at hb hj; rw [h60_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h61.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_24K0 h0_sh hF_gen hok3.1.1.1 hb0 hj0 ht0
        (by simp only [h0_box, h0_sym, h0_need]; exact hw)
      rw [h0_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hFb : (shape F).b ≤ 38 := hb1T.trans hTspec.1
  by_cases hm1 : T.r3m = 1
  · have hbr := hok3.2; simp only [hm1, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
      (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r3l) (lZ := 2)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok3.1.1.1
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · have hbr := hok3.2; simp only [show (T.r3m == 1) = false from beq_false_of_ne hm1,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K1
      (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r3l) (lZ := 2) true
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok3.1.1.1 hok3.1.1.2
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
      (by decide) (by decide) (by rw [h1_sh]) (by decide) BadPairs hBad hnot_g2
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_np_R1 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_PR0 B_8K30 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10538935) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 25)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept230 : IsKeptFactor B_230 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 225000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_8K30 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rwa [hsh]) hkept230
  rw [hsh] at hsh230
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_np_tile ht1 h3t hsh230.1 hsh230.2.1 (by omega) hsh230.2.2.2.1 hnp
  have hchk := List.all_eq_true.mp g230NpTiles_all_ok T hTm
  unfold checkNpTile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hok1 := hchk.1.1
  have hTspec : T.b1 ≤ 110 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : g230NpTiles.all (fun t => decide (t.b1 ≤ 110 ∧ t.j1 ≤ 31 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r1l := by
    by_cases hm0 : T.r1m = 0
    · have hl1_eq : T.r1l = 1 := by have := hok1.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r1l = true := by
        have := hok1.1.2; simp [show (T.r1m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hok1.1.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K30
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.r1l) (lZ := 26)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok1.1.1.1
    (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h30_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hok1.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_np_R2 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_PR0 B_8K0 B_8K60 B_24K22 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10538935) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 55)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 7)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hkept230 : IsKeptFactor B_230 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F)) (hnot60 : ¬ IsKeptFactor B_8K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 765000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rwa [hsh]) hkept230
  rw [hsh] at hsh230
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_np_tile ht1 h3t hsh230.1 hsh230.2.1 (by omega) hsh230.2.2.2.1 hnp
  have hchk := List.all_eq_true.mp g230NpTiles_all_ok T hTm
  unfold checkNpTile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hok2 := hchk.1.2
  have hTspec : T.b1 ≤ 110 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : g230NpTiles.all (fun t => decide (t.b1 ≤ 110 ∧ t.j1 ≤ 31 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  have hcutPR (h : T.r2l = 1 ∨ checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r2l = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r2l := by
    rcases h with h1 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, h1 ▸ ho⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hok2.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hw)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hcut8K (h : T.r2l ≤ 56 ∨ checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r2l = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 10667 ∧ (shape Q₁).j ≤ 4667 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r2l := by
    rcases h with h61 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_8K60 hF_gen hnot60
      rw [h60_box] at hb hj; dsimp only at hb hj; rw [h60_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h61.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hok2.1.1 hb0 hj0 ht0
        (by simp only [h80_box, h80_sym, h80_need]; exact hw)
      rw [h80_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  by_cases hm0 : T.r2m = 0
  · have hbr := hok2.2; rw [hm0] at hbr; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR hbr.1
    obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
      (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 8)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok2.1.1
      (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · by_cases hm1 : T.r2m = 1
    · have hbr := hok2.2; rw [hm1] at hbr
      simp only [show ((1 : ℕ) == 0) = false by decide, show ((1 : ℕ) == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
      obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
      obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
        (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 8)
        rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok2.1.1
        (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
        hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
        (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
      exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
    · by_cases hm2 : T.r2m = 2
      · have hbr := hok2.2; rw [hm2] at hbr
        simp only [show ((2 : ℕ) == 0) = false by decide, show ((2 : ℕ) == 1) = false by decide,
          show ((2 : ℕ) == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR (Or.inr hbr.1.2)
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 8) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok2.1.1 hok2.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
      · have hbr := hok2.2
        simp only [show (T.r2m == 0) = false from beq_false_of_ne hm0,
          show (T.r2m == 1) = false from beq_false_of_ne hm1,
          show (T.r2m == 2) = false from beq_false_of_ne hm2,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 8) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok2.1.1 hok2.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_np_R3 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K0 B_8K30 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10538935) (h230_sh : B_230.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 25)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hkept230 : IsKeptFactor B_230 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnot30 : ¬ IsKeptFactor B_8K30 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1273000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rwa [hsh]) hkept230
  rw [hsh] at hsh230
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_np_tile ht1 h3t hsh230.1 hsh230.2.1 (by omega) hsh230.2.2.2.1 hnp
  have hchk := List.all_eq_true.mp g230NpTiles_all_ok T hTm
  unfold checkNpTile at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  have hok3 := hchk.2
  have hTspec : T.b1 ≤ 110 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : g230NpTiles.all (fun t => decide (t.b1 ≤ 110 ∧ t.j1 ≤ 31 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 10667 ∧ (shape Q₁).j ≤ 4667 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r3l := by
    rcases hok3.1.2 with h31 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_8K30 hF_gen hnot30
      rw [h30_box] at hb hj; dsimp only at hb hj; rw [h30_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h31.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hok3.1.1.1 hb0 hj0 ht0
        (by simp only [h80_box, h80_sym, h80_need]; exact hw)
      rw [h80_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hFb : (shape F).b ≤ 110 := hb1T.trans hTspec.1
  by_cases hm1 : T.r3m = 1
  · have hbr := hok3.2; simp only [hm1, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
      (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r3l) (lZ := 2)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok3.1.1.1
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · have hbr := hok3.2; simp only [show (T.r3m == 1) = false from beq_false_of_ne hm1,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K1
      (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r3l) (lZ := 2) true
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok3.1.1.1 hok3.1.1.2
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
      (by decide) (by decide) (by rw [h1_sh]) (by decide) BadPairs hBad hnot_g2
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

end
end Koala6978.Jet4.Subcase2bAncillaryCore
