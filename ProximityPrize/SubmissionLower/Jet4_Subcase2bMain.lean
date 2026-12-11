import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillary
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCertCover24k
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24B
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRoute

set_option Elab.async true
-- merged module: Jet4_Subcase2bPool24k
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

/-!
# Global `U_24000` Pool Bound for Operation Mog-6976 (`h ≤ 2350`, `Jet4_Subcase2bPool24k`)

Combines:
- `Jet4_Subcase2bCertCover24k` (`W_KILL = 535`, `capW8000 534 ≤ 27356`, `subcase2b_kill_nonpers_24k_6976`),
- `Jet4_Subcase2bPers24` (Case A: `T1 = ∅`, `shift = 1`, `PERS_TARGET_24 = 27356`),
- `Jet4_Subcase2bPers24B` (Case B: `T1 ≠ []`, mixed shift `s_1 = 60, Δ = 59, s_2 = 1`, `PERS_TARGET_24_B = 27356`),
into the two final global pool bounds:
1. `subcase2b_global_pool_bound_24k_caseA` (`T1 = ∅`, `≤ 27356 * CAP_UNIT`),
2. `subcase2b_global_pool_bound_24k_caseB` (`T1 ≠ []`, ANY nonempty list `T1`, `≤ 27356 * CAP_UNIT`).
-/

namespace Koala6978.Jet4.Subcase2bPool24k

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape InBox extend)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant)
open Koala6978.Jet4.Descent (Messages6977)
open Koala6978.Jet4.Case2C (maxPersistentB totalPrice78)
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000 layerNeed24000 symCount24000 jetExponents24000)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq Box4Submodule mem_box4Submodule_iff
  grassmann_inf_finrank linWeight MemSymbolicPower r7_symbolic_power_weight_bound_K1p B_A)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT capW8000 capW8000_mono capW8000_superadd chShape
  WSubTable wSubGet)
open Koala6978.Jet4.Subcase2bCertBase24k (S4_24000 B_MAX24000 J_MAX24000 T_MAX24000 WSUB_STEP24000
  wCapCountN24k)
open Koala6978.Jet4.Subcase2bSound (Subcase2bCtx symPowSubmodule shape4_three_t_le_j)
open Koala6978.Jet4.Subcase2bSound24k (jetSubmodule24000 jetSubmodule24000_finite
  jetSubmodule24000_finrank jetBoxSubmodule24k jetBoxSubmodule24k_le_jetSubmodule24000
  jetBoxSubmodule24k_le_box4 jetBoxSubmodule24k_finrank WSubValid24k)
open Koala6978.Jet4.Subcase2bSound24k_V2 (wCapCountN24kF checkBranch1Kill24kLoopF
  mkWSubTable_valid wCapCountN24kF_eq)
open Koala6978.Jet4.Subcase2bSound24k_V4 (NEED_SHIFT1_6976 NEED_EFF_SHIFT1 W_KILL_SHIFT1
  W_MAX_COVER_SHIFT1 CAP_W24K_MAX capW24k checkBranch1Kill24kV4)
open Koala6978.Jet4.Subcase2bTables24k (wSubTree24k wSubTree24k_valid)
open Koala6978.Jet4.Subcase2bCertCover24k (branch1_kill_535 isPersPR714Shape
  subcase2b_kill_nonpers_24k_6976)
open Koala6978.Jet4.Subcase2bPers24 (PERS_TARGET_24 PERS_W_KILL_24 pers_bad_total_mass_le_24_shift1)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Subcase2bPers24B (PERS_TARGET_24_B PERS_W_KILL_24_B pers_bad_total_mass_le_24_mixed)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen GoodSurface2b orderAtPrimeGen orderAtPrimeGen0
  orderAtPrimeGen0_of_isPrime orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_pos_of_mem
  orderAtPrimeGen_mem_symPow orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mul
  orderAtPrimeGen_row3_le_one orderAtPrimeGen_pderiv_ge height_comap_genToGeo_eq
  hnoncyl_of_invariant bent_mixed_weighted_77 clearDenom_irred_genToRow4 pers_pair_ba_le
  row3_g0_bound_560 isPersPR714Shape2b hlayers_mono_subset case2C_persistent_R_totalPrice78)
open Koala6978.Jet4.Subcase2bRoute (orderAtPrimeGen_mul_span_irred height_span_irred_le_one
  shape4_of_associated)
open scoped BigOperators

private instance instInfiniteGenericField24k : Infinite GenericField :=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

private theorem capW8000_534_le : capW8000 534 ≤ 27356 := by decide
private theorem layerNeed24000_shift1_le_6976 :
    layerNeed24000 - 1 * symCount24000 ≤ NEED_SHIFT1_6976 := by decide

private theorem isPers_eq_24k (b j t : ℕ) :
    isPersPR714Shape b j t = isPersPR714Shape2b b j t := by
  unfold isPersPR714Shape isPersPR714Shape2b maxPersistentB
  by_cases h1 : 1 ≤ t ∧ t ≤ 3 ∧ 3 * t ≤ j ∧ j ≤ 10
  · rcases h1 with ⟨ht1, ht3, h3t, hj10⟩
    have hj : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ht1, ht3, h3t]
  · have hf : (1 ≤ t && t ≤ 3 && 3 * t ≤ j && j ≤ 10) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [hf]

private theorem finset_sum_union_le_nat_24k {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

/-- General finrank cap for any submodule `V ≤ jetSubmodule24000 k` whose nonzero elements
    all have `L ≤ linWeight 1 5 9 (shape4 f)`. -/
private theorem finrank_sub_le_wCapCountN24k {k : Type*} [Field k]
    {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    (V : Submodule k (MvPolynomial (Fin 4) k))
    (hV_le : V ≤ jetSubmodule24000 k)
    {r W_lo : ℕ} (hr2 : 2 ≤ r)
    (hno_small : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → f ∈ V →
      (r * W_lo + 1) / 2 ≤ linWeight 1 5 9 (shape4 f)) :
    Module.finrank k ↥V ≤ wCapCountN24k wSub r W_lo := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  set L := (r * W_lo + 1) / 2
  have hL_eq : (if r == 1 then W_lo else (r * W_lo + 1) / 2) = L := by
    have : (r == 1) = false := beq_false_of_ne (by omega)
    rw [this]; rfl
  unfold wCapCountN24k; dsimp only; rw [hL_eq]
  by_cases hDw : B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < L
  · rw [ite_eq_left hDw]
    have hbot : V = ⊥ := by
      rw [eq_bot_iff]
      intro f hfV
      by_contra hf0
      have hLf := hno_small f hf0 hfV
      have hfj := hV_le hfV
      have hfb : (shape4 f).b ≤ B_MAX24000 := by
        simp only [shape4, MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).1
        have hg : (m.sum fun _ e => e) = m.weight gradeWeight := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four,
            Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
          simp [gradeWeight]
        rw [hg]; exact h1
      have hfj' : (shape4 f).j ≤ J_MAX24000 := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).2.1
        have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
          rw [Finsupp.weight_apply, Finsupp.weight_apply,
            Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp),
            Fin.sum_univ_four, Fin.sum_univ_four]
          simp only [oldWeight, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [ho]; exact h1
      have hft : (shape4 f).t ≤ T_MAX24000 := by
        simp only [shape4, MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).2.2.1
      unfold linWeight at hLf
      omega
    rw [hbot]; simp
  · rw [ite_eq_right hDw]
    set idx := min (L / WSUB_STEP24000) 11720
    set entry := wSubGet wSub idx
    by_cases hbox : entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L
    · rw [ite_eq_left hbox]
      have hdisj : V ⊓ jetBoxSubmodule24k k entry.1 entry.2.1 entry.2.2.1 = ⊥ := by
        rw [eq_bot_iff]
        intro f ⟨hfV, hfb⟩
        by_contra hf0
        have hLf := hno_small f hf0 hfV
        have hbox_f := mem_box4Submodule_iff.mp
          (jetBoxSubmodule24k_le_box4 entry.1 entry.2.1 entry.2.2.1 hfb)
        have hb_f := hbox_f.1; have hj_f := hbox_f.2.1; have ht_f := hbox_f.2.2
        unfold linWeight at hLf; omega
      have hgr := grassmann_inf_finrank
        (B₀ := jetSubmodule24000 k) (W := V)
        (B₂ := jetBoxSubmodule24k k entry.1 entry.2.1 entry.2.2.1)
        hV_le (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
      rw [hdisj, finrank_bot, add_zero, jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank] at hgr
      have hcard := hwSub idx (min_le_right _ _)
      have hS4 : S4_24000 = symCount24000 := by decide
      dsimp only [entry] at hgr hcard ⊢
      omega
    · rw [ite_eq_right hbox]
      exact (Submodule.finrank_mono hV_le).trans (le_of_eq jetSubmodule24000_finrank)

/-- Generic `checkBranch1Kill24kLoopF` accumulator soundness for any antitone family `f : ℕ → ℕ`. -/
private theorem checkBranch1Kill24kLoopF_antitone_le {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} {CW_kill : ℕ}
    (f : ℕ → ℕ) (hanti : ∀ a b, a ≤ b → f b ≤ f a)
    (hcap : ∀ r, 2 ≤ r → f r ≤ wCapCountN24kF wSubF r CW_kill) :
    ∀ fuel r0 acc, 2 ≤ r0 →
      (checkBranch1Kill24kLoopF wSubF CW_kill fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000, f r ≤
        (checkBranch1Kill24kLoopF wSubF CW_kill fuel r0 acc).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkBranch1Kill24kLoopF] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold checkBranch1Kill24kLoopF at hstop ⊢
    dsimp only at hstop ⊢
    have hwc := hcap r0 hr0
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN24kF wSubF r0 CW_kill = 0 := beq_iff_eq.mp hwc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000, f r = 0 :=
        Finset.sum_eq_zero fun r hr => by have := hanti r0 r (Finset.mem_Icc.mp hr).1; omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (acc + wCapCountN24kF wSubF r0 CW_kill) (by omega) hstop
      by_cases hleM : r0 ≤ maxOrder24000
      · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        omega
      · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        rw [hemp2, Finset.sum_empty, add_zero] at hrec
        omega

/-- Branch 1 kill on `U_24000` (`shift = 1`, 69.76): if every nonzero `g ∈ ⋂_{i ∈ T} P i` has
    `535 ≤ linWeight 1 5 9 (shape4 g)`, then `∑_{r ∈ Icc 1 (M-1)} finrank < NEED_SHIFT1_6976`. -/
theorem branch1_kill_of_minW24k_shift1 {k ι : Type*} [Field k] [CharP k K1.p]
    (T : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k))
    (hP : ∀ i ∈ T, (P i).IsPrime) (hht : ∀ i ∈ T, (P i).height ≤ 2)
    (hmin : ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 → (∀ i ∈ T, g ∈ P i) →
      535 ≤ linWeight 1 5 9 (shape4 g)) :
    ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r) <
      NEED_SHIFT1_6976 := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  let f : ℕ → ℕ := fun r => Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r)
  have hanti : ∀ a b, a ≤ b → f b ≤ f a := fun a b hab => by
    refine Submodule.finrank_mono (inf_le_inf_left _ fun q hq i hi => ?_)
    haveI := hP i hi
    exact Ideal.pow_le_pow_right hab (hq i hi)
  have hcap : ∀ r, 2 ≤ r → f r ≤ wCapCountN24kF wSubTree24k r 535 := fun r hr2 => by
    rw [wCapCountN24kF_eq]
    refine finrank_sub_le_wCapCountN24k (mkWSubTable_valid wSubTree24k_valid) _ inf_le_left hr2
      fun q hq0 hqmem => ?_
    have hr7 := r7_symbolic_power_weight_bound_K1p T P hP hht
      (W_b := 1) (W_j := 5) (W_t := 9) (C_W := 535) (r := r)
      (fun g hg hg0 => hmin g hg0 (fun i hi => Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg i) hi))
      hq0 hqmem.2
    omega
  have hchk := branch1_kill_535
  unfold checkBranch1Kill24kV4 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum3 := checkBranch1Kill24kLoopF_antitone_le f hanti hcap 1500 3 0 (by omega) hchk.1
  rw [zero_add] at hsum3
  have hlt3 : ∑ r ∈ Finset.Icc 3 maxOrder24000, f r < NEED_EFF_SHIFT1 := hsum3.trans_lt hchk.2
  have h1 : f 1 ≤ S4_24000 := (Submodule.finrank_mono inf_le_left).trans (le_of_eq jetSubmodule24000_finrank)
  have h2 : f 2 ≤ S4_24000 := (Submodule.finrank_mono inf_le_left).trans (le_of_eq jetSubmodule24000_finrank)
  have hsp : Finset.Icc 1 maxOrder24000 = insert 1 (insert 2 (Finset.Icc 3 maxOrder24000)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp only [maxOrder24000]; omega
  have hlt1 : ∑ r ∈ Finset.Icc 1 maxOrder24000, f r < NEED_SHIFT1_6976 := by
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hneed : NEED_EFF_SHIFT1 + 2 * S4_24000 = NEED_SHIFT1_6976 := by decide
    omega
  exact (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))).trans_lt hlt1

/-- Monotonicity of `jetSubmodule24000 ⊓ symPowSubmodule` under subsetting `T' ⊆ T`. -/
private theorem hlayers24k_mono_subset {k ι : Type*} [Field k]
    {T' T : Finset ι} (hsub : T' ⊆ T)
    (P : ι → Ideal (MvPolynomial (Fin 4) k)) (hP : ∀ i ∈ T, (P i).IsPrime)
    {M N : ℕ}
    (hlayers : N ≤ ∑ r ∈ Finset.Icc 1 M,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r)) :
    N ≤ ∑ r ∈ Finset.Icc 1 M,
      Module.finrank k ↥(jetSubmodule24000 k ⊓
        symPowSubmodule T' P (fun i hi => hP i (hsub hi)) r) := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  refine hlayers.trans (Finset.sum_le_sum fun r _ => Submodule.finrank_mono ?_)
  exact inf_le_inf_left _ fun f hf i hi => hf i (hsub hi)

open scoped Classical in
/-- **Mixed Non-Persistent Induction on `U_24000` (`C_W ≤ 554`, `capW8000 554 = 27404`):**
    Works for ANY `T ⊆ T1.disjSum T2` as long as `T2` satisfies the `shift = 2` layer bound
    `hlayers_T2` (so it applies identically in BOTH Case A `T1 = ∅` AND Case B `T1 ≠ ∅`!). -/
theorem subcase2b_nonpers_cap_24k_mixed
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (T1 : Finset GenJets) (Γ₁ : GenJets → Finset K1.K)
    (hT1_irred : ∀ F ∈ T1, Irreducible F)
    (hT1_pers : ∀ F ∈ T1,
      let sh := shape4 F
      1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (hcard2 : ∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card)
    (T : Finset (GenJets ⊕ Ideal GeoJets))
    (hT_sub : T ⊆ T1.disjSum T2)
    (hno_bad_pers : ∀ R : GenJets, Irreducible R →
      1 ≤ (shape4 R).t → (shape4 R).t ≤ 3 → 3 * (shape4 R).t ≤ (shape4 R).j →
      (shape4 R).j ≤ 10 → 1 ≤ (shape4 R).b → (shape4 R).b ≤ maxPersistentB (shape4 R).j →
      (∑ i ∈ T.filter (fun i => R ∈ Sum.elim (fun F => Ideal.span ({F} : Set GenJets))
          (fun ZP => ZP.comap genToGeo) i), (Sum.elim Γ₁ Γ₂ i).card) ≤
        capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT)
    (hlayers_T2 : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
        symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
          (fun ZP hZP => by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r)) :
    ∀ C_W : ℕ, C_W ≤ 534 → ∀ T' : Finset (GenJets ⊕ Ideal GeoJets), T' ⊆ T →
      (∃ f : GenJets, f ≠ 0 ∧
        (∀ i ∈ T', f ∈ Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo) i) ∧
        linWeight 1 5 9 (shape4 f) ≤ C_W) →
      (∑ i ∈ T', (Sum.elim Γ₁ Γ₂ i).card) ≤ capW8000 C_W * CAP_UNIT := by
  classical
  let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁ Γ₂
  have hP_all : ∀ i ∈ T, (P i).IsPrime := fun i hi => by
    rcases Finset.mem_disjSum.mp (hT_sub hi) with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
    · exact (Ideal.span_singleton_prime (hT1_irred F hF).ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hT1_irred F hF))
    · haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  have hP2_full : ∀ ZP ∈ T2, (ZP.comap genToGeo).IsPrime := fun ZP hZP => by
    haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  intro C_W
  induction C_W using Nat.strong_induction_on with
  | ind C_W ih =>
    intro hCW554 T' hT'sub hEx
    by_cases hT'emp : T' = ∅
    · subst hT'emp; simp
    have hT'ne : T'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT'emp
    let hasW (W : ℕ) : Prop :=
      ∃ f : GenJets, f ≠ 0 ∧ (∀ i ∈ T', f ∈ P i) ∧ linWeight 1 5 9 (shape4 f) = W
    have hexW : ∃ W, hasW W := by
      obtain ⟨f, hf0, hfmem, hfW⟩ := hEx; exact ⟨linWeight 1 5 9 (shape4 f), f, hf0, hfmem, rfl⟩
    set W_min := Nat.find hexW
    have hWmin_le : W_min ≤ C_W := by
      obtain ⟨f, hf0, hfmem, hfW⟩ := hEx
      exact (Nat.find_min' hexW ⟨f, hf0, hfmem, rfl⟩).trans hfW
    have hWmin_534 : W_min ≤ 534 := hWmin_le.trans hCW554
    obtain ⟨g0, hg0_ne, hg0_mem, hg0_W⟩ := Nat.find_spec hexW
    have hg0_W' : linWeight 1 5 9 (shape4 g0) = W_min := hg0_W
    have hg0_min : ∀ f : GenJets, f ≠ 0 → (∀ i ∈ T', f ∈ P i) →
        linWeight 1 5 9 (shape4 g0) ≤ linWeight 1 5 9 (shape4 f) := by
      intro f hf0 hfmem; rw [hg0_W']; exact Nat.find_min' hexW ⟨f, hf0, hfmem, rfl⟩
    have hg0_nu : ¬ IsUnit g0 := by
      intro hu
      obtain ⟨i₀, hi₀⟩ := hT'ne
      exact (hP_all i₀ (hT'sub hi₀)).ne_top ((P i₀).eq_top_of_isUnit_mem (hg0_mem i₀ hi₀) hu)
    by_cases hg0_irr : Irreducible g0
    · have hcap_mono : capW8000 W_min * CAP_UNIT ≤ capW8000 C_W * CAP_UNIT :=
        Nat.mul_le_mul_right _ (capW8000_mono hWmin_le)
      by_cases hhas1 : ∃ F : GenJets, Sum.inl F ∈ T'
      · obtain ⟨F, hFT'⟩ := hhas1
        have hFT1 : F ∈ T1 := by
          rcases Finset.mem_disjSum.mp (hT_sub (hT'sub hFT')) with ⟨F', hF', hEq⟩ | ⟨_, _, hEq⟩
          · cases hEq; exact hF'
          · cases hEq
        have hFdvd : F ∣ g0 := Ideal.mem_span_singleton.mp (hg0_mem (Sum.inl F) hFT')
        have hass : Associated F g0 := associated_of_dvd_dvd hFdvd ((hT1_irred F hFT1).dvd_symm hg0_irr hFdvd)
        have hsh : shape4 F = shape4 g0 := shape4_of_associated hass
        have hFp := hT1_pers F hFT1
        rw [hsh] at hFp
        have hnb := hno_bad_pers g0 hg0_irr hFp.1 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 hFp.2.2.2.2.1 hFp.2.2.2.2.2
        have hfilt_sub : T' ⊆ T.filter (fun i => g0 ∈ P i) := fun i hi =>
          Finset.mem_filter.mpr ⟨hT'sub hi, hg0_mem i hi⟩
        rw [hg0_W'] at hnb
        exact ((Finset.sum_le_sum_of_subset hfilt_sub).trans hnb).trans hcap_mono
      · push_neg at hhas1
        let T'2 : Finset (Ideal GeoJets) := T2.filter fun ZP => Sum.inr ZP ∈ T'
        have hT'2_bij : (∑ i ∈ T', (Γ_of i).card) = ∑ ZP ∈ T'2, (Γ₂ ZP).card := by
          symm
          refine Finset.sum_nbij Sum.inr (fun ZP hZ => (Finset.mem_filter.mp hZ).2)
            (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
          intro i hi
          rcases Finset.mem_disjSum.mp (hT_sub (hT'sub hi)) with ⟨F, _, rfl⟩ | ⟨ZP, hZP, rfl⟩
          · exact absurd hi (hhas1 F)
          · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, hi⟩, rfl⟩
        have hmem2 : ∀ ZP ∈ T'2, g0 ∈ ZP.comap genToGeo := fun ZP hZ =>
          hg0_mem (Sum.inr ZP) (Finset.mem_filter.mp hZ).2
        have hT'2_sub : T'2 ⊆ T2 := Finset.filter_subset _ _
        by_cases ht0 : (shape4 g0).t = 0
        · have hr3 := row3_g0_bound_560 hm T'2 Γ₂ (fun ZP hZ => hgood ZP (hT'2_sub hZ))
            (fun ZP hZ => hcard2 ZP (hT'2_sub hZ)) g0 hg0_irr ht0 hmem2 (by omega)
          rw [hT'2_bij]
          rw [hg0_W'] at hr3
          exact hr3.trans hcap_mono
        · have ht1 : 1 ≤ (shape4 g0).t := Nat.pos_of_ne_zero ht0
          have ht_lt : (shape4 g0).t < K1.p := by
            have : 9 * (shape4 g0).t ≤ W_min := by have := hg0_W'; unfold linWeight at this; omega
            have : 560 < K1.p := by decide
            omega
          have hnoncyl_T' : ∀ i ∈ T', ∀ f ∈ P i, f ≠ 0 → 2 ≤ (shape4 f).j ∧ 1 ≤ (shape4 f).b := by
            intro i hi f hf hf0
            rcases Finset.mem_disjSum.mp (hT_sub (hT'sub hi)) with ⟨F, _, rfl⟩ | ⟨ZP, hZP, rfl⟩
            · exact absurd hi (hhas1 F)
            · have gs := hgood ZP hZP
              haveI := gs.hZ_prime
              obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp
                (show 1 < (Γ₂ ZP).card by have := hcard2 ZP hZP; omega)
              exact hnoncyl_of_invariant hm gs.hZ_ht gs.hF_mem gs.hF_sep gs.hF_inv
                ⟨γ₁, gs.hΓ_sub hγ₁, γ₂, gs.hΓ_sub hγ₂, hne, gs.hΓ_on γ₁ hγ₁, gs.hΓ_on γ₂ hγ₂⟩ f hf hf0
          by_cases hpers_b : isPersPR714Shape2b (shape4 g0).b (shape4 g0).j (shape4 g0).t = true
          · have h3tj : 3 * (shape4 g0).t ≤ (shape4 g0).j := shape4_three_t_le_j g0
            have hb1 : 1 ≤ (shape4 g0).b := by
              obtain ⟨i₀, hi₀⟩ := hT'ne
              exact (hnoncyl_T' i₀ hi₀ g0 (hg0_mem i₀ hi₀) hg0_ne).2
            have hp_parts : (shape4 g0).t ≤ 3 ∧ (shape4 g0).j ≤ 10 ∧
                (shape4 g0).b ≤ maxPersistentB (shape4 g0).j := by
              unfold isPersPR714Shape2b at hpers_b
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpers_b
              exact ⟨hpers_b.1.1.1.2, hpers_b.1.2, hpers_b.2⟩
            have hnb := hno_bad_pers g0 hg0_irr ht1 hp_parts.1 h3tj hp_parts.2.1 hb1 hp_parts.2.2
            have hfilt_sub : T' ⊆ T.filter (fun i => g0 ∈ P i) := fun i hi =>
              Finset.mem_filter.mpr ⟨hT'sub hi, hg0_mem i hi⟩
            rw [hg0_W'] at hnb
            exact ((Finset.sum_le_sum_of_subset hfilt_sub).trans hnb).trans hcap_mono
          · have hnotpers : isPersPR714Shape (shape4 g0).b (shape4 g0).j (shape4 g0).t = false := by
              rw [isPers_eq_24k]; exact Bool.eq_false_iff.mpr hpers_b
            by_contra hgt; push_neg at hgt
            have hM : capW8000 (linWeight 1 5 9 (shape4 g0)) * CAP_UNIT ≤ ∑ ZP ∈ T'2, (Γ₂ ZP).card := by
              rw [← hT'2_bij, hg0_W]; exact hcap_mono.trans hgt.le
            have hP2_all : ∀ ZP ∈ T'2, (ZP.comap genToGeo).IsPrime := fun ZP hZ => hP2_full ZP (hT'2_sub hZ)
            have hht2_eq : ∀ ZP ∈ T'2, (ZP.comap genToGeo).height = 2 := fun ZP hZ =>
              (height_comap_genToGeo_eq (hgood ZP (hT'2_sub hZ)).hZ_prime).trans (hgood ZP (hT'2_sub hZ)).hZ_ht
            have hg0_min2 : ∀ f : GenJets, f ≠ 0 → (∀ ZP ∈ T'2, f ∈ ZP.comap genToGeo) →
                linWeight 1 5 9 (shape4 g0) ≤ linWeight 1 5 9 (shape4 f) := by
              intro f hf0 hfmem
              refine hg0_min f hf0 fun i hi => ?_
              rcases Finset.mem_disjSum.mp (hT_sub (hT'sub hi)) with ⟨F, _, rfl⟩ | ⟨ZP, hZP, rfl⟩
              · exact absurd hi (hhas1 F)
              · exact hfmem ZP (Finset.mem_filter.mpr ⟨hZP, hi⟩)
            let ctx : Subcase2bCtx GenericField (Ideal GeoJets) := {
              T := T'2
              P := fun ZP => ZP.comap genToGeo
              w := fun ZP => (Γ₂ ZP).card
              vP := fun ZP f => orderAtPrimeGen0 (ZP.comap genToGeo) f
              hP := hP2_all
              hht := fun ZP hZ => (hht2_eq ZP hZ).le
              hnoncyl := fun ZP hZ f hf hf0 =>
                hnoncyl_T' (Sum.inr ZP) (Finset.mem_filter.mp hZ).2 f hf hf0
              vP_zero_of_not_mem := fun ZP hZ f hf => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_zero_of_not_mem _ hf
              vP_pos_of_mem := fun ZP hZ f hf hf0 => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hf hf0
              vP_mem_symPow := fun ZP hZ f => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_mem_symPow _ f
              vP_ge_of_mem_symPow := fun ZP hZ r f hf0 hsym => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_ge_of_mem_symPow _ r f hf0 hsym
              vP_mul := fun ZP hZ f₁ f₂ hf₁ hf₂ => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
                exact orderAtPrimeGen_mul _ (hht2_eq ZP hZ) hf₁ hf₂
              vP_row3_le_one := fun ZP hZ q hq hqt => by
                haveI := hP2_all ZP hZ
                have gs := hgood ZP (hT'2_sub hZ)
                rw [orderAtPrimeGen0_of_isPrime]
                have hFP : toGen gs.F ∈ ZP.comap genToGeo := by
                  change genToGeo (toGen gs.F) ∈ ZP
                  rw [show genToGeo (toGen gs.F) = toGeneric gs.F from MvPolynomial.map_map _ _ gs.F]
                  exact gs.hF_mem
                have hsepFP : toGen (separant gs.F) ∉ ZP.comap genToGeo := by
                  change genToGeo (toGen (separant gs.F)) ∉ ZP
                  rw [show genToGeo (toGen (separant gs.F)) = toGeneric (separant gs.F) from
                    MvPolynomial.map_map _ _ (separant gs.F)]
                  exact gs.hF_sep
                exact orderAtPrimeGen_row3_le_one (hht2_eq ZP hZ) hFP hsepFP hq hqt
              vP_deriv3 := fun ZP hZ f hf0 hpd => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
                exact orderAtPrimeGen_pderiv_ge _ 3 hf0 hpd
              bent_bound := fun g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel =>
                bent_mixed_weighted_77 hm T'2 Γ₂ (fun ZP hZ => hgood ZP (hT'2_sub hZ))
                  g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
              g0 := g0
              hg0_irred := hg0_irr
              hg0_t_pos := ht1
              hg0_t_lt := ht_lt
              hg0_mem := hmem2
              hg0_min := hg0_min2
              ih_cap := fun T'' hT'' C_W' hlt hEx' => by
                have hlt' : C_W' < C_W := by omega
                let T''_sum : Finset (GenJets ⊕ Ideal GeoJets) := T''.image Sum.inr
                have hsub_sum : T''_sum ⊆ T := by
                  intro i hi
                  obtain ⟨ZP, hZP, rfl⟩ := Finset.mem_image.mp hi
                  exact hT'sub (Finset.mem_filter.mp (hT'' hZP)).2
                have hEx_sum : ∃ f : GenJets, f ≠ 0 ∧ (∀ i ∈ T''_sum, f ∈ P i) ∧
                    linWeight 1 5 9 (shape4 f) ≤ C_W' := by
                  obtain ⟨f, hf0, hfmem, hfW⟩ := hEx'
                  refine ⟨f, hf0, fun i hi => ?_, hfW⟩
                  obtain ⟨ZP, hZP, rfl⟩ := Finset.mem_image.mp hi
                  exact hfmem ZP hZP
                have hle := ih C_W' hlt' (hlt'.le.trans hCW554) T''_sum hsub_sum hEx_sum
                have hsum_eq : (∑ i ∈ T''_sum, (Γ_of i).card) = ∑ ZP ∈ T'', (Γ₂ ZP).card := by
                  rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]; rfl
                exact hsum_eq ▸ hle
            }
            have hbent_sub : ∀ (T'' : Finset (Ideal GeoJets)), T'' ⊆ ctx.T →
                ∀ (g0_box : Shape) (g : GenJets),
                Irreducible g → 1 ≤ (shape4 g).t → (shape4 g).t < K1.p →
                (∀ i ∈ T'', g ∈ ctx.P i) → InBox (shape4 g) g0_box →
                g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
                ∀ f₁ f₂ : GenJets, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
                  1920 * (∑ i ∈ T'', ctx.vP i f₁ * ctx.vP i f₂ * ctx.w i) ≤
                    B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)) :=
              fun T'' hT'' g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel =>
                bent_mixed_weighted_77 hm T'' Γ₂ (fun ZP hZ => hgood ZP (hT'2_sub (hT'' hZ)))
                  g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
            have hM24k : capW24k ctx.CW * CAP_UNIT ≤ ctx.M :=
              (Nat.mul_le_mul_right _ (min_le_left _ _)).trans hM
            have hlt_lay := subcase2b_kill_nonpers_24k_6976 ctx hbent_sub ht1 hnotpers hM24k
              (Nat.sub_le maxOrder24000 1)
            have hge_lay := hlayers24k_mono_subset hT'2_sub (fun ZP => ZP.comap genToGeo) hP2_full hlayers_T2
            exact absurd hlt_lay (not_lt.mpr hge_lay)
    · -- Reducible `g0 = a * b` → split `T' ⊆ Ta ∪ Tb` + `capW8000_superadd`!
      rw [irreducible_iff] at hg0_irr; push_neg at hg0_irr
      obtain ⟨a, b, hgab, ha_nu, hb_nu⟩ := hg0_irr hg0_nu
      have ha0 : a ≠ 0 := fun h => hg0_ne (by rw [hgab, h, zero_mul])
      have hb0 : b ≠ 0 := fun h => hg0_ne (by rw [hgab, h, mul_zero])
      have hba_pos : 1 ≤ (shape4 a).b := by
        by_contra h0; push_neg at h0
        have htd0 : a.totalDegree = 0 := by change (shape4 a).b = 0; omega
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at htd0
        apply ha_nu; rw [htd0]
        have hc0 : a.coeff 0 ≠ 0 := fun hc => ha0 (by rw [htd0, hc, map_zero])
        exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      have hbb_pos : 1 ≤ (shape4 b).b := by
        by_contra h0; push_neg at h0
        have htd0 : b.totalDegree = 0 := by change (shape4 b).b = 0; omega
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at htd0
        apply hb_nu; rw [htd0]
        have hc0 : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [htd0, hc, map_zero])
        exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      set Wa := linWeight 1 5 9 (shape4 a)
      set Wb := linWeight 1 5 9 (shape4 b)
      have hWa_pos : 1 ≤ Wa := by unfold Wa linWeight; omega
      have hWb_pos : 1 ≤ Wb := by unfold Wb linWeight; omega
      have hWsum : Wa + Wb = W_min := by
        have hmul := shape4_mul_eq (k := GenericField) ha0 hb0
        have hW0 : linWeight 1 5 9 (shape4 (a * b)) = W_min := hgab ▸ hg0_W'
        unfold Wa Wb linWeight; unfold linWeight at hW0; omega
      let Ta := T'.filter fun i => a ∈ P i
      let Tb := T'.filter fun i => b ∈ P i
      have hcov : T' ⊆ Ta ∪ Tb := by
        intro i hi
        have habi : a * b ∈ P i := hgab ▸ hg0_mem i hi
        rcases (hP_all i (hT'sub hi)).mem_or_mem habi with haP | hbP
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, haP⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hbP⟩)
      have hTa_le := ih Wa (by omega) (by omega) Ta ((Finset.filter_subset _ _).trans hT'sub)
        ⟨a, ha0, fun i hi => (Finset.mem_filter.mp hi).2, le_rfl⟩
      have hTb_le := ih Wb (by omega) (by omega) Tb ((Finset.filter_subset _ _).trans hT'sub)
        ⟨b, hb0, fun i hi => (Finset.mem_filter.mp hi).2, le_rfl⟩
      have hsum_le : (∑ i ∈ T', (Γ_of i).card) ≤ (∑ i ∈ Ta, (Γ_of i).card) + ∑ i ∈ Tb, (Γ_of i).card :=
        (Finset.sum_le_sum_of_subset hcov).trans (finset_sum_union_le_nat_24k Ta Tb _)
      have hsup := capW8000_superadd Wa Wb (by omega)
      have hmono : capW8000 (Wa + Wb) * CAP_UNIT ≤ capW8000 C_W * CAP_UNIT :=
        Nat.mul_le_mul_right _ (capW8000_mono (by omega))
      calc (∑ i ∈ T', (Γ_of i).card)
          ≤ capW8000 Wa * CAP_UNIT + capW8000 Wb * CAP_UNIT := hsum_le.trans (Nat.add_le_add hTa_le hTb_le)
        _ = (capW8000 Wa + capW8000 Wb) * CAP_UNIT := (Nat.add_mul _ _ _).symm
        _ ≤ capW8000 (Wa + Wb) * CAP_UNIT := Nat.mul_le_mul_right _ hsup
        _ ≤ capW8000 C_W * CAP_UNIT := hmono

open scoped Classical in
/-- Shared `badR` construction and `pers_bad` infrastructure for `T = T1.disjSum T2`. -/
private theorem mixed_pool_24k_core
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873)
    (T1 : Finset GenJets) (Γ₁ : GenJets → Finset K1.K)
    (hT1_irred : ∀ F ∈ T1, Irreducible F)
    (hT1_pers : ∀ F ∈ T1,
      let sh := shape4 F
      1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j)
    (hT1_sub : ∀ F ∈ T1, Γ₁ F ⊆ Γ)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (hcard2 : ∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card)
    (hdisj : ((T1.disjSum T2 : Finset (GenJets ⊕ Ideal GeoJets)) :
      Set (GenJets ⊕ Ideal GeoJets)).PairwiseDisjoint (Sum.elim Γ₁ Γ₂))
    (hbad_pers_on : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ i ∈ (T1.disjSum T2).filter (fun i => toGen R_row ∈ Sum.elim
          (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo) i),
          (Sum.elim Γ₁ Γ₂ i).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ i ∈ T1.disjSum T2,
          toGen R_row ∈ Sum.elim (fun F => Ideal.span ({F} : Set GenJets))
            (fun ZP => ZP.comap genToGeo) i →
          ∀ γ ∈ Sum.elim Γ₁ Γ₂ i, K1_13.OnFactor R_row (extend (s γ)))
    (hlayers_T2 : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
        symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
          (fun ZP hZP => by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r)) :
    let T := T1.disjSum T2
    let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
      Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
    let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁ Γ₂
    (∀ R : GenJets, Irreducible R →
      1 ≤ (shape4 R).t → (shape4 R).t ≤ 3 → 3 * (shape4 R).t ≤ (shape4 R).j →
      (shape4 R).j ≤ 10 → 1 ≤ (shape4 R).b → (shape4 R).b ≤ maxPersistentB (shape4 R).j →
      (∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card) ≤
        capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT) ∨
    (∃ (badR : List GenJets),
      badR ≠ [] ∧
      (∀ R ∈ badR, Irreducible R) ∧
      badR.Pairwise (fun R₁ R₂ => ¬ Associated R₁ R₂) ∧
      (∀ R ∈ badR,
        let sh := shape4 R
        1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j) ∧
      (∀ R ∈ badR, capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT <
        ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card) ∧
      (∀ R ∈ badR, ∃ kf : Fin 4,
        ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card ≤
          totalPrice78 kf (shape4 R).b (shape4 R).j (shape4 R).t) ∧
      (∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ 535 →
        capW8000 (W_cut - 1) * CAP_UNIT <
          ∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (Γ_of i).card →
        ∀ g : GenJets, g ≠ 0 →
          (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), g ∈ P i) →
          W_cut ≤ linWeight 1 5 9 (shape4 g)) ∧
      (∑ i ∈ T, (Γ_of i).card) ≤
        (∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (Γ_of i).card) +
          (badR.map fun R => ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card).sum) := by
  classical
  dsimp only
  let T := T1.disjSum T2
  let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁ Γ₂
  have hP : ∀ i ∈ T, (P i).IsPrime := fun i hi => by
    rcases Finset.mem_disjSum.mp hi with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
    · exact (Ideal.span_singleton_prime (hT1_irred F hF).ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hT1_irred F hF))
    · haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  have hbent_mixed : ∀ (T' : Finset (GenJets ⊕ Ideal GeoJets)), T' ⊆ T →
      ∀ (g0_box : Shape) (g : GenJets),
      Irreducible g → 1 ≤ (shape4 g).t → (shape4 g).t < K1.p →
      (∀ i ∈ T', g ∈ P i) → InBox (shape4 g) g0_box →
      g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
      ∀ f₁ f₂ : GenJets, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
        1920 * (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) ≤
          B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)) := by
    intro T' hT' g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
    let S2 : Finset (Ideal GeoJets) := T2.filter fun ZP => Sum.inr ZP ∈ T'
    have hsum_eq : (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) =
        ∑ ZP ∈ S2, orderAtPrimeGen0 (ZP.comap genToGeo) f₁ *
          orderAtPrimeGen0 (ZP.comap genToGeo) f₂ * (Γ₂ ZP).card := by
      have hfilt : (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) =
          ∑ i ∈ T'.filter (fun i => ∃ ZP, i = Sum.inr ZP),
            orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
        rcases Finset.mem_disjSum.mp (hT' hi) with ⟨F, hF, rfl⟩ | ⟨ZP, _, rfl⟩
        · haveI hPF : (Ideal.span ({F} : Set GenJets)).IsPrime := hP (Sum.inl F) (hT' hi)
          by_cases h1 : f₁ ∈ Ideal.span ({F} : Set GenJets)
          · have h2 : f₂ ∉ Ideal.span ({F} : Set GenJets) := fun h2 =>
              (hT1_irred F hF).not_isUnit (hrel (Ideal.mem_span_singleton.mp h1) (Ideal.mem_span_singleton.mp h2))
            change orderAtPrimeGen0 (Ideal.span ({F} : Set GenJets)) f₁ *
              orderAtPrimeGen0 (Ideal.span ({F} : Set GenJets)) f₂ * _ = 0
            rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime,
              orderAtPrimeGen_zero_of_not_mem _ h2, mul_zero, zero_mul]
          · change orderAtPrimeGen0 (Ideal.span ({F} : Set GenJets)) f₁ *
              orderAtPrimeGen0 (Ideal.span ({F} : Set GenJets)) f₂ * _ = 0
            rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime,
              orderAtPrimeGen_zero_of_not_mem _ h1, zero_mul, zero_mul]
        · exact absurd (Finset.mem_filter.mpr ⟨hi, ZP, rfl⟩) hnot
      rw [hfilt]; symm
      refine Finset.sum_nbij Sum.inr (fun ZP hZ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hZ).2, ZP, rfl⟩)
        (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
      intro i hi
      obtain ⟨hiT', ZP, rfl⟩ := Finset.mem_filter.mp hi
      have hZP2 : ZP ∈ T2 := by
        rcases Finset.mem_disjSum.mp (hT' hiT') with ⟨_, _, hEq⟩ | ⟨ZP', hZP', hEq⟩
        · cases hEq
        · cases hEq; exact hZP'
      exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP2, hiT'⟩, rfl⟩
    rw [hsum_eq]
    exact bent_mixed_weighted_77 hm S2 Γ₂ (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ hZ))
      g0_box g hg_irr hg_t1 hg_tlt (fun ZP hZ => hg_mem (Sum.inr ZP) (Finset.mem_filter.mp hZ).2)
      hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
  let IsBadPers (R : GenJets) : Prop :=
    Irreducible R ∧
    (let sh := shape4 R;
      1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j) ∧
    capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT <
      ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card
  have huniq : ∀ R₁ R₂ : GenJets, IsBadPers R₁ → IsBadPers R₂ →
      T.filter (fun i => R₁ ∈ P i) = T.filter (fun i => R₂ ∈ P i) → Associated R₁ R₂ := by
    intro R₁ R₂ ⟨hI1, hS1, hM1⟩ ⟨hI2, hS2, hM2⟩ hEq
    by_contra hna
    have hrel : IsRelPrime R₁ R₂ := hI1.isRelPrime_iff_not_dvd.mpr fun hdvd =>
      hna (associated_of_dvd_dvd hdvd (hI1.dvd_symm hI2 hdvd))
    set S := T.filter fun i => R₁ ∈ P i
    have hR1_S : ∀ i ∈ S, R₁ ∈ P i := fun i hi => (Finset.mem_filter.mp hi).2
    have hR2_S : ∀ i ∈ S, R₂ ∈ P i := fun i hi =>
      (Finset.mem_filter.mp (show i ∈ T.filter (fun i => R₂ ∈ P i) from hEq ▸ hi)).2
    have hge_of : ∀ (A B : GenJets) (hIA : Irreducible A) (hIB : Irreducible B)
        (hSA : 1 ≤ (shape4 A).t ∧ (shape4 A).t ≤ 3 ∧ 3 * (shape4 A).t ≤ (shape4 A).j ∧
          (shape4 A).j ≤ 10 ∧ 1 ≤ (shape4 A).b ∧ (shape4 A).b ≤ maxPersistentB (shape4 A).j)
        (hSB : 1 ≤ (shape4 B).t ∧ (shape4 B).t ≤ 3 ∧ 3 * (shape4 B).t ≤ (shape4 B).j ∧
          (shape4 B).j ≤ 10 ∧ 1 ≤ (shape4 B).b ∧ (shape4 B).b ≤ maxPersistentB (shape4 B).j)
        (hA_S : ∀ i ∈ S, A ∈ P i) (hB_S : ∀ i ∈ S, B ∈ P i) (hrelAB : IsRelPrime A B)
        (hMB : capW8000 (linWeight 1 5 9 (shape4 B)) * CAP_UNIT < ∑ i ∈ S, (Γ_of i).card)
        (hle : linWeight 1 5 9 (shape4 A) ≤ linWeight 1 5 9 (shape4 B)), False := by
      intro A B hIA hIB hSA hSB hA_S hB_S hrelAB hMB hle
      have hba := pers_pair_ba_le hSA hSB hle
      have hsum_le (f₁ f₂ : GenJets) (hf₁0 : f₁ ≠ 0) (hf₂0 : f₂ ≠ 0)
          (hf₁ : ∀ i ∈ S, f₁ ∈ P i) (hf₂ : ∀ i ∈ S, f₂ ∈ P i) :
          (∑ i ∈ S, (Γ_of i).card) ≤
            ∑ i ∈ S, orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card := by
        refine Finset.sum_le_sum fun i hi => ?_
        haveI := hP i (Finset.filter_subset _ _ hi)
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        have hm1 : 1 ≤ orderAtPrimeGen (P i) f₁ * orderAtPrimeGen (P i) f₂ :=
          Nat.mul_pos (orderAtPrimeGen_pos_of_mem (P i) (hf₁ i hi) hf₁0)
            (orderAtPrimeGen_pos_of_mem (P i) (hf₂ i hi) hf₂0)
        calc (Γ_of i).card = 1 * (Γ_of i).card := (one_mul _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ hm1
      rcases hba with ⟨gB, hbox, hjb, ht1, h3t, hle_ba⟩ | ⟨gB, hbox, hjb, ht1, h3t, hle_ba⟩
      · have hbent := hbent_mixed S (Finset.filter_subset _ _) gB A hIA hSA.1
          (hSA.2.1.trans_lt (by decide)) hA_S hbox hjb ht1 h3t A B hIA.ne_zero hIB.ne_zero hrelAB
        have htot := ((Nat.mul_le_mul_left 1920 (hsum_le A B hIA.ne_zero hIB.ne_zero hA_S hB_S)).trans hbent).trans hle_ba
        have hfin : (∑ i ∈ S, (Γ_of i).card) ≤ capW8000 (linWeight 1 5 9 (shape4 B)) * CAP_UNIT :=
          Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using htot) (by decide : 0 < 1920)
        omega
      · have hbent := hbent_mixed S (Finset.filter_subset _ _) gB B hIB hSB.1
          (hSB.2.1.trans_lt (by decide)) hB_S hbox hjb ht1 h3t B A hIB.ne_zero hIA.ne_zero hrelAB.symm
        have htot := ((Nat.mul_le_mul_left 1920 (hsum_le B A hIB.ne_zero hIA.ne_zero hB_S hA_S)).trans hbent).trans hle_ba
        have hfin : (∑ i ∈ S, (Γ_of i).card) ≤ capW8000 (linWeight 1 5 9 (shape4 B)) * CAP_UNIT :=
          Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using htot) (by decide : 0 < 1920)
        omega
    by_cases hle : linWeight 1 5 9 (shape4 R₁) ≤ linWeight 1 5 9 (shape4 R₂)
    · exact hge_of R₁ R₂ hI1 hI2 hS1 hS2 hR1_S hR2_S hrel (hEq ▸ hM2) hle
    · exact hge_of R₂ R₁ hI2 hI1 hS2 hS1 hR2_S hR1_S hrel.symm hM1 (by omega)
  let activeSets : Finset (Finset (GenJets ⊕ Ideal GeoJets)) :=
    T.powerset.filter fun S => ∃ R : GenJets, IsBadPers R ∧ T.filter (fun i => R ∈ P i) = S
  let pickR (S : Finset (GenJets ⊕ Ideal GeoJets)) : GenJets :=
    if h : ∃ R : GenJets, IsBadPers R ∧ T.filter (fun i => R ∈ P i) = S then Classical.choose h else 0
  let badR : List GenJets := activeSets.toList.map pickR
  have hbad_mem_spec : ∀ R ∈ badR, IsBadPers R := by
    intro R hR
    obtain ⟨S, hS_mem, rfl⟩ := List.mem_map.mp hR
    have hex := (Finset.mem_filter.mp (Finset.mem_toList.mp hS_mem)).2
    simp only [pickR, dif_pos hex]; exact (Classical.choose_spec hex).1
  have hbad_cover : ∀ R : GenJets, IsBadPers R → ∃ R' ∈ badR, Associated R R' := by
    intro R hR
    let S := T.filter fun i => R ∈ P i
    have hS_act : S ∈ activeSets := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), R, hR, rfl⟩
    have hex : ∃ R' : GenJets, IsBadPers R' ∧ T.filter (fun i => R' ∈ P i) = S := ⟨R, hR, rfl⟩
    refine ⟨pickR S, List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS_act, rfl⟩, ?_⟩
    have hspec := Classical.choose_spec hex
    simp only [pickR, dif_pos hex]
    exact huniq R (Classical.choose hex) hR hspec.1 hspec.2.symm
  have hbad_pw : badR.Pairwise (fun R₁ R₂ => ¬ Associated R₁ R₂) := by
    rw [List.pairwise_map]
    refine (activeSets.nodup_toList).imp_of_mem fun {S₁ S₂} hS₁ hS₂ hne hass => ?_
    have hex₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hS₁)).2
    have hex₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hS₂)).2
    simp only [pickR, dif_pos hex₁, dif_pos hex₂] at hass
    have hS_eq : T.filter (fun i => Classical.choose hex₁ ∈ P i) =
        T.filter (fun i => Classical.choose hex₂ ∈ P i) := by
      ext i; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
      obtain ⟨u, hu⟩ := hass
      constructor
      · intro h1; rw [← hu]; exact (P i).mul_mem_right _ h1
      · intro h2
        have h3 : Classical.choose hex₁ = Classical.choose hex₂ * (u⁻¹ : GenJetsˣ) := by
          rw [← hu, mul_assoc, Units.mul_inv, mul_one]
        rw [h3]; exact (P i).mul_mem_right _ h2
    rw [(Classical.choose_spec hex₁).2, (Classical.choose_spec hex₂).2] at hS_eq
    exact hne hS_eq
  by_cases hbad_empty : badR = []
  · left
    intro R hI ht1 ht3 h3t hj10 hb1 hbm
    by_contra hgt; push_neg at hgt
    obtain ⟨R', hR', _⟩ := hbad_cover R ⟨hI, ⟨ht1, ht3, h3t, hj10, hb1, hbm⟩, hgt⟩
    rw [hbad_empty] at hR'; simp at hR'
  · right
    let T_good := T.filter fun i => ∀ R ∈ badR, R ∉ P i
    have hno_bad_good : ∀ R : GenJets, Irreducible R →
        1 ≤ (shape4 R).t → (shape4 R).t ≤ 3 → 3 * (shape4 R).t ≤ (shape4 R).j →
        (shape4 R).j ≤ 10 → 1 ≤ (shape4 R).b → (shape4 R).b ≤ maxPersistentB (shape4 R).j →
        (∑ i ∈ T_good.filter (fun i => R ∈ P i), (Γ_of i).card) ≤
          capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT := by
      intro R hI ht1 ht3 h3t hj10 hb1 hbm
      by_contra hgt; push_neg at hgt
      have hsub_f : T_good.filter (fun i => R ∈ P i) ⊆ T.filter (fun i => R ∈ P i) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have hgt_T : capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT <
          ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card :=
        lt_of_lt_of_le hgt (Finset.sum_le_sum_of_subset hsub_f)
      obtain ⟨R', hR'_mem, ⟨u, hu⟩⟩ := hbad_cover R ⟨hI, ⟨ht1, ht3, h3t, hj10, hb1, hbm⟩, hgt_T⟩
      have hemp : T_good.filter (fun i => R ∈ P i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have h1 := Finset.mem_filter.mp hi
        have h2 := Finset.mem_filter.mp h1.1
        exact h2.2 R' hR'_mem (by rw [← hu]; exact (P i).mul_mem_right _ h1.2)
      rw [hemp, Finset.sum_empty] at hgt; omega
    have hgood_cap : ∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ 535 →
        capW8000 (W_cut - 1) * CAP_UNIT < ∑ i ∈ T_good, (Γ_of i).card →
        ∀ g : GenJets, g ≠ 0 → (∀ i ∈ T_good, g ∈ P i) → W_cut ≤ linWeight 1 5 9 (shape4 g) := by
      intro W_cut hW1 hW535 hgt g hg0 hgmem
      by_contra hlt; push_neg at hlt
      have hle := subcase2b_nonpers_cap_24k_mixed hm T1 Γ₁ hT1_irred hT1_pers T2 Γ₂ hgood hcard2
        T_good (Finset.filter_subset _ _) hno_bad_good hlayers_T2
        (W_cut - 1) (by omega) T_good Subset.rfl ⟨g, hg0, hgmem, by omega⟩
      exact absurd hle (not_le.mpr hgt)
    have hbad_tp : ∀ R ∈ badR, ∃ kf : Fin 4,
        ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card ≤
          totalPrice78 kf (shape4 R).b (shape4 R).j (shape4 R).t := by
      intro R hR
      obtain ⟨hI, hS, hM_gt⟩ := hbad_mem_spec R hR
      obtain ⟨R_row, c, hR_irr, hc0, hR_map, _, hsh_eq⟩ := clearDenom_irred_genToRow4 hI
      let T_R := T.filter fun i => R ∈ P i
      let Γ_R := T_R.biUnion Γ_of
      have hΓR_sub : Γ_R ⊆ Γ := by
        intro γ hγ
        obtain ⟨i, hi, hγi⟩ := Finset.mem_biUnion.mp hγ
        rcases Finset.mem_disjSum.mp (Finset.filter_subset _ _ hi) with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
        · exact hT1_sub F hF hγi
        · exact (hgood ZP hZP).hΓ_sub hγi
      have hΓR_card : Γ_R.card = ∑ i ∈ T_R, (Γ_of i).card :=
        Finset.card_biUnion (fun i₁ h₁ i₂ h₂ hne =>
          hdisj (Finset.filter_subset _ _ h₁) (Finset.filter_subset _ _ h₂) hne)
      have hTR_eq : T.filter (fun i => toGen R_row ∈ P i) = T_R := by
        ext i; simp only [T_R, Finset.mem_filter, and_congr_right_iff]; intro hi
        haveI := hP i hi; rw [hR_map]
        constructor
        · intro hmem
          rcases (hP i hi).mem_or_mem hmem with hc | hRmem
          · exfalso
            have h1 : (1 : GenJets) ∈ P i := by
              rw [show (1 : GenJets) = MvPolynomial.C c⁻¹ * MvPolynomial.C c by
                rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hc0, map_one]]
              exact (P i).mul_mem_left _ hc
            exact (hP i hi).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
          · exact hRmem
        · intro hRmem; exact (P i).mul_mem_left _ hRmem
      have hpers_b : isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true := by
        rw [hsh_eq]; unfold isPersPR714Shape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hS.1, hS.2.1⟩, hS.2.2.1⟩, hS.2.2.2.1⟩, hS.2.2.2.2.2⟩
      have hM_gt' : capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
          ∑ i ∈ T.filter (fun i => toGen R_row ∈ P i), (Γ_of i).card := by
        rw [hsh_eq]; simpa only [P, hTR_eq] using hM_gt
      obtain ⟨hdeg_le, hon_R⟩ := hbad_pers_on R_row hR_irr hpers_b hM_gt'
      have hΓR_on : ∀ γ ∈ Γ_R, K1_13.OnFactor R_row (extend (s γ)) := by
        intro γ hγ
        obtain ⟨i, hi, hγi⟩ := Finset.mem_biUnion.mp hγ
        have hRrowP : toGen R_row ∈ P i := by
          rw [hR_map]; exact (P i).mul_mem_left _ (Finset.mem_filter.mp hi).2
        exact hon_R i (Finset.filter_subset _ _ hi) hRrowP γ hγi
      have hpers_row : Koala6978.Jet4.Case2C.IsPersistentPR714 R_row := by
        unfold Koala6978.Jet4.Case2C.IsPersistentPR714
        refine ⟨by rw [hsh_eq]; exact hS.1, by rw [hsh_eq]; exact hS.2.1,
          by rw [hsh_eq]; exact hS.2.2.1, by rw [hsh_eq]; exact hS.2.2.2.1,
          by rw [hsh_eq]; exact hS.2.2.2.2.2, hdeg_le⟩
      obtain ⟨kf, hkf⟩ := case2C_persistent_R_totalPrice78 (hm.mono hΓR_sub).to6978 R_row hR_irr
        (by rw [hsh_eq]; exact hS.1) hpers_row hΓR_on E (fun γ hγ => hE γ (hΓR_sub hγ))
      rw [hΓR_card, hsh_eq] at hkf
      exact ⟨kf, hkf⟩
    have hcov_sum : (∑ i ∈ T, (Γ_of i).card) ≤
        (∑ i ∈ T_good, (Γ_of i).card) +
          (badR.map fun R => ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card).sum := by
      have hlist_sum : ∀ (L : List GenJets) (A : Finset (GenJets ⊕ Ideal GeoJets)),
          (∑ i ∈ A.filter (fun i => ∃ R ∈ L, R ∈ P i), (Γ_of i).card) ≤
            (L.map fun R => ∑ i ∈ A.filter (fun i => R ∈ P i), (Γ_of i).card).sum := by
        intro L; induction L with
        | nil => intro A; simp
        | cons R rest ih =>
          intro A; simp only [List.map_cons, List.sum_cons]
          have hsub : A.filter (fun i => ∃ R' ∈ R :: rest, R' ∈ P i) ⊆
              A.filter (fun i => R ∈ P i) ∪ A.filter (fun i => ∃ R' ∈ rest, R' ∈ P i) := by
            intro i hi
            obtain ⟨hA, R', hmem, hR'P⟩ := Finset.mem_filter.mp hi
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hR'P⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, R', hrest, hR'P⟩)
          calc _ ≤ ∑ i ∈ A.filter (fun i => R ∈ P i) ∪ A.filter (fun i => ∃ R' ∈ rest, R' ∈ P i), (Γ_of i).card :=
                Finset.sum_le_sum_of_subset hsub
            _ ≤ (∑ i ∈ A.filter (fun i => R ∈ P i), (Γ_of i).card) +
                (∑ i ∈ A.filter (fun i => ∃ R' ∈ rest, R' ∈ P i), (Γ_of i).card) :=
                finset_sum_union_le_nat_24k _ _ _
            _ ≤ _ := Nat.add_le_add_left (ih A) _
      have hT_split : T ⊆ T_good ∪ T.filter (fun i => ∃ R ∈ badR, R ∈ P i) := by
        intro i hi
        by_cases h : ∀ R ∈ badR, R ∉ P i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
        · push_neg at h; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
      exact ((Finset.sum_le_sum_of_subset hT_split).trans (finset_sum_union_le_nat_24k _ _ _)).trans
        (Nat.add_le_add_left (hlist_sum badR T) _)
    exact ⟨badR, hbad_empty, fun R hR => (hbad_mem_spec R hR).1, hbad_pw,
      fun R hR => (hbad_mem_spec R hR).2.1, fun R hR => (hbad_mem_spec R hR).2.2,
      hbad_tp, hgood_cap, hcov_sum⟩

/-- Shared `vP` axioms and `hgood_r7` helper for `T = T1.disjSum T2`. -/
private theorem mixed_r7_helper
    {T1 : Finset GenJets} (hT1_irred : ∀ F ∈ T1, Irreducible F)
    {T2 : Finset (Ideal GeoJets)}
    {hZ_prime : ∀ ZP ∈ T2, ZP.IsPrime} {hZ_ht : ∀ ZP ∈ T2, ZP.height = 2}
    (T_good : Finset (GenJets ⊕ Ideal GeoJets)) (hTg_sub : T_good ⊆ T1.disjSum T2) :
    let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
      Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
    have hP : ∀ i ∈ T_good, (P i).IsPrime := fun i hi => by
      rcases Finset.mem_disjSum.mp (hTg_sub hi) with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
      · exact (Ideal.span_singleton_prime (hT1_irred F hF).ne_zero).mpr
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hT1_irred F hF))
      · haveI := hZ_prime ZP hZP; exact Ideal.comap_isPrime genToGeo ZP
    ∀ (r W_cut : ℕ), 1 ≤ r → 1 ≤ W_cut →
      (∀ g : GenJets, g ≠ 0 → (∀ i ∈ T_good, g ∈ P i) → W_cut ≤ linWeight 1 5 9 (shape4 g)) →
      ∀ q : GenJets, q ≠ 0 → q ∈ symPowSubmodule T_good P hP r →
        (if r = 1 then W_cut else (r * W_cut + 1) / 2) ≤ linWeight 1 5 9 (shape4 q) := by
  intro P hP r W_cut hr1 _ hmin q hq0 hqmem
  have hht : ∀ i ∈ T_good, (P i).height ≤ 2 := fun i hi => by
    rcases Finset.mem_disjSum.mp (hTg_sub hi) with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
    · exact (height_span_irred_le_one (hT1_irred F hF)).trans (by decide : (1 : ℕ∞) ≤ 2)
    · exact ((height_comap_genToGeo_eq (hZ_prime ZP hZP)).trans (hZ_ht ZP hZP)).le
  by_cases hr_eq : r = 1
  · subst hr_eq; rw [if_pos rfl]
    refine hmin q hq0 fun i hi => ?_
    haveI := hP i hi
    have h0 := hqmem i hi
    unfold MemSymbolicPower at h0; rw [pow_one] at h0
    have hnu : ¬ IsUnit (algebraMap GenJets (Localization.AtPrime (P i)) q) :=
      (IsLocalRing.mem_maximalIdeal _).mp h0
    by_contra hq_not
    exact hnu (IsLocalization.map_units (Localization.AtPrime (P i)) (⟨q, hq_not⟩ : (P i).primeCompl))
  · rw [if_neg hr_eq]
    have hr7 := r7_symbolic_power_weight_bound_K1p T_good P hP hht
      (W_b := 1) (W_j := 5) (W_t := 9) (C_W := W_cut) (r := r)
      (fun g hg hg0 => hmin g hg0 (fun i hi => Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg i) hi))
      hq0 hqmem
    omega

open scoped Classical in
/-- **Case A (`T1 = ∅`, `shift = 1`) Global Pool Bound on `U_24000` (`≤ 27356 * CAP_UNIT`):**
    Combines `subcase2b_nonpers_cap_24k_mixed` (`badR = [] → ≤ 27356 * CAP_UNIT`) and
    `Jet4_Subcase2bPers24.pers_bad_total_mass_le_24_shift1` (`badR ≠ [] → ≤ 27356 * CAP_UNIT`). -/
theorem subcase2b_global_pool_bound_24k_caseA
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (hcard2 : ∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card)
    (hdisj : (T2 : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂)
    (hbad_pers_on : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ ZP ∈ T2, toGen R_row ∈ ZP.comap genToGeo →
          ∀ γ ∈ Γ₂ ZP, K1_13.OnFactor R_row (extend (s γ)))
    (hlayers_T2 : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
        symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
          (fun ZP hZP => by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r)) :
    (∑ ZP ∈ T2, (Γ₂ ZP).card) ≤ 27356 * CAP_UNIT := by
  classical
  let T1 : Finset GenJets := ∅
  let Γ₁ : GenJets → Finset K1.K := fun _ => ∅
  let T := T1.disjSum T2
  let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁ Γ₂
  have hsum_eq : (∑ ZP ∈ T2, (Γ₂ ZP).card) = ∑ i ∈ T, (Γ_of i).card := by
    rw [Finset.sum_disjSum]; simp [T1, Γ_of]
  have hdisj_mix : (T : Set (GenJets ⊕ Ideal GeoJets)).PairwiseDisjoint Γ_of := by
    intro a ha b hb hne
    rcases Finset.mem_disjSum.mp ha with ⟨_, h0, _⟩ | ⟨Za, hZa, rfl⟩
    · simp [T1] at h0
    · rcases Finset.mem_disjSum.mp hb with ⟨_, h0, _⟩ | ⟨Zb, hZb, rfl⟩
      · simp [T1] at h0
      · exact hdisj hZa hZb (fun h => hne (congrArg Sum.inr h))
  have hbad_mix : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ i ∈ T.filter (fun i => toGen R_row ∈ P i), (Γ_of i).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ i ∈ T, toGen R_row ∈ P i → ∀ γ ∈ Γ_of i, K1_13.OnFactor R_row (extend (s γ)) := by
    intro R_row hR hp hgt
    have hfilt_eq : (∑ i ∈ T.filter (fun i => toGen R_row ∈ P i), (Γ_of i).card) =
        ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card := by
      symm
      refine Finset.sum_nbij Sum.inr (fun ZP hZ => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hZ
        exact Finset.mem_filter.mpr ⟨Finset.mem_disjSum.mpr (Or.inr ⟨ZP, h1, rfl⟩), h2⟩)
        (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
      intro i hi
      obtain ⟨hiT, hR_i⟩ := Finset.mem_filter.mp hi
      rcases Finset.mem_disjSum.mp hiT with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
      · simp [T1] at h0
      · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, hR_i⟩, rfl⟩
    rw [hfilt_eq] at hgt
    obtain ⟨hdeg, hon⟩ := hbad_pers_on R_row hR hp hgt
    refine ⟨hdeg, fun i hi hRi γ hγ => ?_⟩
    rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
    · simp [T1] at h0
    · exact hon ZP hZP hRi γ hγ
  have hP2 : ∀ ZP ∈ T2, (ZP.comap genToGeo).IsPrime := fun ZP hZP => by
    haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  have hht2 : ∀ ZP ∈ T2, (ZP.comap genToGeo).height = 2 := fun ZP hZP =>
    (height_comap_genToGeo_eq (hgood ZP hZP).hZ_prime).trans (hgood ZP hZP).hZ_ht
  have hP : ∀ i ∈ T, (P i).IsPrime := fun i hi => by
    rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
    · simp [T1] at h0
    · exact hP2 ZP hZP
  rcases mixed_pool_24k_core hm E hE T1 Γ₁ (by simp [T1]) (by simp [T1]) (by simp [T1])
      T2 Γ₂ hgood hcard2 hdisj_mix hbad_mix hlayers_T2 with hno_bad |
      ⟨badR, hbad_ne, hbad_irr, hbad_pw, hbad_pers, hbad_gt, hbad_tp, hgood_cap, hcov_sum⟩
  · -- `badR = []`: existence of `f` of weight `≤ 534` via `branch1_kill_of_minW24k_shift1`!
    have hex534 : ∃ f : GenJets, f ≠ 0 ∧ (∀ i ∈ T, f ∈ P i) ∧ linWeight 1 5 9 (shape4 f) ≤ 534 := by
      by_contra hno; push_neg at hno
      have hmin : ∀ g : GenJets, g ≠ 0 → (∀ ZP ∈ T2, g ∈ ZP.comap genToGeo) →
          535 ≤ linWeight 1 5 9 (shape4 g) := by
        intro g hg0 hgmem
        have hmemT : ∀ i ∈ T, g ∈ P i := fun i hi => by
          rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
          · simp [T1] at h0
          · exact hgmem ZP hZP
        have := hno g hg0 hmemT; omega
      have hlt := branch1_kill_of_minW24k_shift1 T2 (fun ZP => ZP.comap genToGeo) hP2
        (fun ZP hZ => (hht2 ZP hZ).le) hmin
      omega
    rw [hsum_eq]
    have hcap := subcase2b_nonpers_cap_24k_mixed hm T1 Γ₁ (by simp [T1]) (by simp [T1])
      T2 Γ₂ hgood hcard2 T Subset.rfl hno_bad hlayers_T2 534 le_rfl T Subset.rfl hex534
    exact hcap.trans (Nat.mul_le_mul_right _ capW8000_534_le)
  · -- `badR ≠ []`: call `Pers24.pers_bad_total_mass_le_24_shift1` directly on `T`!
    have hlayers_T : layerNeed24000 - 1 * symCount24000 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
        Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓ symPowSubmodule T P hP r) := by
      refine (layerNeed24000_shift1_le_6976.trans hlayers_T2).trans (Finset.sum_le_sum fun r _ => ?_)
      have hsub_eq : symPowSubmodule T2 (fun ZP => ZP.comap genToGeo) hP2 r =
          symPowSubmodule T P hP r := by
        ext q; constructor
        · intro hq i hi
          rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
          · simp [T1] at h0
          · exact hq ZP hZP
        · intro hq ZP hZP
          exact hq (Sum.inr ZP) (Finset.mem_disjSum.mpr (Or.inr ⟨ZP, hZP, rfl⟩))
      rw [hsub_eq]
    have hgood_cap_ext : ∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ PERS_W_KILL_24 →
        capW8000 (W_cut - 1) * CAP_UNIT <
          ∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (Γ_of i).card →
        ∀ g : GenJets, g ≠ 0 →
          (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), g ∈ P i) →
          W_cut ≤ linWeight 1 5 9 (shape4 g) := by
      intro W_cut hW1 _ hgt g hg0 hgmem
      by_cases h535 : W_cut ≤ 535
      · exact hgood_cap W_cut hW1 h535 hgt g hg0 hgmem
      · exfalso
        have h534_lt : capW8000 534 * CAP_UNIT <
            ∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (Γ_of i).card :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (capW8000_mono (by omega))) hgt
        have hmin535 : ∀ q : GenJets, q ≠ 0 →
            (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), q ∈ P i) →
            535 ≤ linWeight 1 5 9 (shape4 q) :=
          hgood_cap 535 (by decide) le_rfl h534_lt
        have hht_good : ∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (P i).height ≤ 2 := fun i hi => by
          rcases Finset.mem_disjSum.mp (Finset.filter_subset _ _ hi) with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
          · simp [T1] at h0
          · exact (hht2 ZP hZP).le
        have hlt := branch1_kill_of_minW24k_shift1 (T.filter fun i => ∀ R ∈ badR, R ∉ P i) P
          (fun i hi => hP i (Finset.filter_subset _ _ hi)) hht_good hmin535
        have hge : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
            Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
              symPowSubmodule (T.filter fun i => ∀ R ∈ badR, R ∉ P i) P
                (fun i hi => hP i (Finset.filter_subset _ _ hi)) r) := by
          refine hlayers_T2.trans (Finset.sum_le_sum fun r _ => ?_)
          have : Module.Finite GenericField (jetSubmodule24000 GenericField) := jetSubmodule24000_finite
          refine Submodule.finrank_mono (inf_le_inf_left _ fun q hq i hi => ?_)
          rcases Finset.mem_disjSum.mp (Finset.filter_subset _ _ hi) with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
          · simp [T1] at h0
          · exact hq ZP hZP
        omega
    have hbent_T : ∀ (T' : Finset (GenJets ⊕ Ideal GeoJets)), T' ⊆ T →
        ∀ (g0_box : Shape) (g : GenJets),
        Irreducible g → 1 ≤ (shape4 g).t → (shape4 g).t < K1.p →
        (∀ i ∈ T', g ∈ P i) → InBox (shape4 g) g0_box →
        g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
        ∀ f₁ f₂ : GenJets, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
          1920 * (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) ≤
            B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)) := by
      intro T' hT' g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
      let S2 : Finset (Ideal GeoJets) := T2.filter fun ZP => Sum.inr ZP ∈ T'
      have hseq : (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) =
          ∑ ZP ∈ S2, orderAtPrimeGen0 (ZP.comap genToGeo) f₁ *
            orderAtPrimeGen0 (ZP.comap genToGeo) f₂ * (Γ₂ ZP).card := by
        symm
        refine Finset.sum_nbij Sum.inr (fun ZP hZ => (Finset.mem_filter.mp hZ).2)
          (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
        intro i hi
        rcases Finset.mem_disjSum.mp (hT' hi) with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
        · simp [T1] at h0
        · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, hi⟩, rfl⟩
      rw [hseq]
      exact bent_mixed_weighted_77 hm S2 Γ₂ (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ hZ))
        g0_box g hg_irr hg_t1 hg_tlt (fun ZP hZ => hg_mem (Sum.inr ZP) (Finset.mem_filter.mp hZ).2)
        hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
    have hpers := pers_bad_total_mass_le_24_shift1 T P hP (fun i => (Γ_of i).card)
      (fun i f => orderAtPrimeGen0 (P i) f)
      (fun i hi f hf => by haveI := hP i hi; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_zero_of_not_mem _ hf)
      (fun i hi f hf hf0 => by haveI := hP i hi; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hf hf0)
      (fun i hi f₁ f₂ hf₁ hf₂ => by
        haveI := hP i hi
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
        · simp [T1] at h0
        · haveI : (ZP.comap genToGeo).IsPrime := hP2 ZP hZP
          exact orderAtPrimeGen_mul (ZP.comap genToGeo) (hht2 ZP hZP) hf₁ hf₂)
      (fun i hi f hf0 hpd => by
        haveI := hP i hi
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        exact orderAtPrimeGen_pderiv_ge _ 3 hf0 hpd)
      (fun i hi r f hf0 hsym => by
        haveI := hP i hi; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_ge_of_mem_symPow _ r f hf0 hsym)
      hbent_T badR hbad_ne hbad_irr hbad_pw hbad_pers hbad_gt hbad_tp hgood_cap_ext
      (mixed_r7_helper (by simp [T1]) (hZ_prime := fun ZP hZ => (hgood ZP hZ).hZ_prime)
        (hZ_ht := fun ZP hZ => (hgood ZP hZ).hZ_ht) _ (Finset.filter_subset _ _))
      hlayers_T
    rw [hsum_eq]
    exact (hcov_sum.trans hpers).trans (Nat.mul_le_mul_right _ (by decide : PERS_TARGET_24 ≤ 27356))

open scoped Classical in
/-- **Case B (`T1 ≠ []`, mixed shift `s_1 = 60, Δ = 59, s_2 = 1`) Global Pool Bound on `U_24000` (`≤ 27356 * CAP_UNIT`):**
    Works for ANY nonempty pairwise non-associated persistent list `T1 : List GenJets`, calling
    `Jet4_Subcase2bPers24B.pers_bad_total_mass_le_24_mixed` directly for both `badR2 = []` and `badR2 ≠ []`! -/
theorem subcase2b_global_pool_bound_24k_caseB
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873)
    (T1 : List GenJets) (Γ₁ : GenJets → Finset K1.K)
    (hT1_ne : T1 ≠ [])
    (hT1_irred : ∀ F ∈ T1, Irreducible F)
    (hT1_pw : T1.Pairwise (fun F₁ F₂ => ¬ Associated F₁ F₂))
    (hT1_pers : ∀ F ∈ T1, let sh := shape4 F;
      1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB24B sh.j)
    (hT1_ub : ∀ F ∈ T1,
      (Γ₁ F).card ≤ capW8000 (linWeight 1 5 9 (shape4 F)) * CAP_UNIT ∨
        ∃ kf : Fin 4, (Γ₁ F).card ≤ totalPrice78 kf (shape4 F).b (shape4 F).j (shape4 F).t)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (hcard2 : ∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card)
    (hT1_not_T2 : ∀ F ∈ T1, ∀ ZP ∈ T2, F ∉ ZP.comap genToGeo)
    (hdisj2 : (T2 : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂)
    (hbad2_pers_on : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ ZP ∈ T2, toGen R_row ∈ ZP.comap genToGeo →
          ∀ γ ∈ Γ₂ ZP, K1_13.OnFactor R_row (extend (s γ)))
    (V : ℕ → Submodule GenericField GenJets)
    (hV_jet : ∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ jetSubmodule24000 GenericField)
    (hV_T1 : ∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), ∀ F ∈ T1, ∀ f ∈ V r, F ^ (r - 59) ∣ f)
    (hV_T2 : ∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
      (fun ZP hZP => by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r)
    (hlayers_mixed : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(V r)) :
    (T1.map fun F => (Γ₁ F).card).sum + (∑ ZP ∈ T2, (Γ₂ ZP).card) ≤ 27356 * CAP_UNIT := by
  classical
  have hP2 : ∀ ZP ∈ T2, (ZP.comap genToGeo).IsPrime := fun ZP hZP => by
    haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  have hht2 : ∀ ZP ∈ T2, (ZP.comap genToGeo).height = 2 := fun ZP hZP =>
    (height_comap_genToGeo_eq (hgood ZP hZP).hZ_prime).trans (hgood ZP hZP).hZ_ht
  have hlayers_T2 : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
        symPowSubmodule T2 (fun ZP => ZP.comap genToGeo) hP2 r) := by
    refine hlayers_mixed.trans (Finset.sum_le_sum fun r hr => ?_)
    have : Module.Finite GenericField (jetSubmodule24000 GenericField) := jetSubmodule24000_finite
    exact Submodule.finrank_mono (le_inf (hV_jet r hr) (hV_T2 r hr))
  let T1e : Finset GenJets := ∅
  let Γ₁e : GenJets → Finset K1.K := fun _ => ∅
  let Te := T1e.disjSum T2
  let Pe : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γe : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁e Γ₂
  have hsum_filt (pred : Ideal GenJets → Prop) [DecidablePred pred] :
      (∑ i ∈ Te.filter (fun i => pred (Pe i)), (Γe i).card) =
        ∑ ZP ∈ T2.filter (fun ZP => pred (ZP.comap genToGeo)), (Γ₂ ZP).card := by
    symm
    refine Finset.sum_nbij Sum.inr
      (fun ZP hZ => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hZ
        exact Finset.mem_filter.mpr ⟨Finset.mem_disjSum.mpr (Or.inr ⟨ZP, h1, rfl⟩), h2⟩)
      (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
    intro i hi
    obtain ⟨hiT, hp⟩ := Finset.mem_filter.mp hi
    rcases Finset.mem_disjSum.mp hiT with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
    · simp [T1e] at h0
    · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, hp⟩, rfl⟩
  have hdisj_mix : (Te : Set (GenJets ⊕ Ideal GeoJets)).PairwiseDisjoint Γe := by
    intro a ha b hb hne
    rcases Finset.mem_disjSum.mp ha with ⟨_, h0, _⟩ | ⟨Za, hZa, rfl⟩
    · simp [T1e] at h0
    · rcases Finset.mem_disjSum.mp hb with ⟨_, h0, _⟩ | ⟨Zb, hZb, rfl⟩
      · simp [T1e] at h0
      · exact hdisj2 hZa hZb (fun h => hne (congrArg Sum.inr h))
  have hbad_mix : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ i ∈ Te.filter (fun i => toGen R_row ∈ Pe i), (Γe i).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ i ∈ Te, toGen R_row ∈ Pe i → ∀ γ ∈ Γe i, K1_13.OnFactor R_row (extend (s γ)) := by
    intro R_row hR hp hgt
    rw [hsum_filt (fun I => toGen R_row ∈ I)] at hgt
    obtain ⟨hdeg, hon⟩ := hbad2_pers_on R_row hR hp hgt
    refine ⟨hdeg, fun i hi hRi γ hγ => ?_⟩
    rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
    · simp [T1e] at h0
    · exact hon ZP hZP hRi γ hγ
  have hr7_of (badR2 : List GenJets) :
      ∀ (r W_cut : ℕ), 1 ≤ r → 1 ≤ W_cut →
        (∀ g : GenJets, g ≠ 0 →
          (∀ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), g ∈ ZP.comap genToGeo) →
          W_cut ≤ linWeight 1 5 9 (shape4 g)) →
        ∀ q : GenJets, q ≠ 0 →
          q ∈ symPowSubmodule (T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo))
            (fun ZP => ZP.comap genToGeo) (fun ZP hZ => hP2 ZP (Finset.filter_subset _ _ hZ)) r →
          (if r = 1 then W_cut else (r * W_cut + 1) / 2) ≤ linWeight 1 5 9 (shape4 q) := by
    intro r W_cut hr1 hW1 hmin q hq0 hqmem
    split_ifs with hr_eq
    · subst hr_eq
      exact hmin q hq0 fun ZP hZP => by
        haveI := hP2 ZP (Finset.filter_subset _ _ hZP)
        have h0 := hqmem ZP hZP
        unfold MemSymbolicPower at h0; rw [pow_one] at h0
        have hnu : ¬ IsUnit (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) q) :=
          (IsLocalRing.mem_maximalIdeal _).mp h0
        by_contra hq_not
        exact hnu (IsLocalization.map_units (Localization.AtPrime (ZP.comap genToGeo))
          (⟨q, hq_not⟩ : (ZP.comap genToGeo).primeCompl))
    · have := r7_symbolic_power_weight_bound_K1p
        (T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo))
        (fun ZP => ZP.comap genToGeo) (fun ZP hZ => hP2 ZP (Finset.filter_subset _ _ hZ))
        (fun ZP hZ => (hht2 ZP (Finset.filter_subset _ _ hZ)).le)
        (W_b := 1) (W_j := 5) (W_t := 9) (C_W := W_cut) (r := r)
        (fun g hg hg0 => hmin g hg0 (fun ZP hZP => Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg ZP) hZP))
        hq0 (fun ZP hZP => hqmem ZP hZP)
      omega
  have hrun (badR2 : List GenJets)
      (hbad2_irred : ∀ R ∈ badR2, Irreducible R)
      (hbad2_pw : badR2.Pairwise (fun R₁ R₂ => ¬ Associated R₁ R₂))
      (hbad2_pers : ∀ R ∈ badR2, let sh := shape4 R;
        1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j)
      (hbad2_gt : ∀ R ∈ badR2,
        capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT <
          ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card)
      (hbad2_tp : ∀ R ∈ badR2, ∃ kf : Fin 4,
        ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card ≤
          totalPrice78 kf (shape4 R).b (shape4 R).j (shape4 R).t)
      (hgood2_cap : ∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ PERS_W_KILL_24_B →
        capW8000 (W_cut - 1) * CAP_UNIT <
          ∑ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), (Γ₂ ZP).card →
        ∀ g : GenJets, g ≠ 0 →
          (∀ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), g ∈ ZP.comap genToGeo) →
          W_cut ≤ linWeight 1 5 9 (shape4 g)) :
      (T1.map fun F => (Γ₁ F).card).sum +
        (∑ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), (Γ₂ ZP).card) +
        (badR2.map fun R => ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card).sum ≤
          27356 * CAP_UNIT := by
    have hpers := pers_bad_total_mass_le_24_mixed T1 hT1_ne hT1_irred hT1_pw hT1_pers
      (fun F => (Γ₁ F).card) hT1_ub T2 (fun ZP => ZP.comap genToGeo) hP2 (fun ZP => (Γ₂ ZP).card)
      (fun ZP f => orderAtPrimeGen0 (ZP.comap genToGeo) f)
      (fun ZP hZ f hf => by haveI := hP2 ZP hZ; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_zero_of_not_mem _ hf)
      (fun ZP hZ f hf hf0 => by haveI := hP2 ZP hZ; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hf hf0)
      (fun ZP hZ f₁ f₂ hf₁ hf₂ => by
        haveI := hP2 ZP hZ
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        exact orderAtPrimeGen_mul _ (hht2 ZP hZ) hf₁ hf₂)
      (fun ZP hZ f hf0 hpd => by
        haveI := hP2 ZP hZ
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        exact orderAtPrimeGen_pderiv_ge _ 3 hf0 hpd)
      (fun ZP hZ r f hf0 hsym => by
        haveI := hP2 ZP hZ; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_ge_of_mem_symPow _ r f hf0 hsym)
      (fun T' hT' g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel =>
        bent_mixed_weighted_77 hm T' Γ₂ (fun ZP hZ => hgood ZP (hT' hZ))
          g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel)
      hT1_not_T2 badR2 hbad2_irred hbad2_pw hbad2_pers hbad2_gt hbad2_tp hgood2_cap
      (hr7_of badR2) V hV_jet hV_T1 hV_T2 (layerNeed24000_shift1_le_6976.trans hlayers_mixed)
    exact hpers.trans (Nat.mul_le_mul_right _ (by decide : PERS_TARGET_24_B ≤ 27356))
  rcases mixed_pool_24k_core hm E hE T1e Γ₁e (by simp [T1e]) (by simp [T1e]) (by simp [T1e])
      T2 Γ₂ hgood hcard2 hdisj_mix hbad_mix hlayers_T2 with hno_bad |
      ⟨badR2, _, hbad_irr, hbad_pw, hbad_pers, hbad_gt, hbad_tp, hgood_cap, hcov_sum⟩
  · -- `badR2 = []`!
    have h0 := hrun [] (by simp) (by simp) (by simp) (by simp) (by simp) (fun W_cut hW1 _ hgt g hg0 hgmem => by
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, Finset.filter_true] at hgt hgmem
      by_cases h535 : W_cut ≤ 535
      · by_contra hlt; push_neg at hlt
        have hcap := subcase2b_nonpers_cap_24k_mixed hm T1e Γ₁e (by simp [T1e]) (by simp [T1e])
          T2 Γ₂ hgood hcard2 Te Subset.rfl hno_bad hlayers_T2 (W_cut - 1) (by omega) Te Subset.rfl
          ⟨g, hg0, fun i hi => by
            rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
            · simp [T1e] at h0
            · exact hgmem ZP hZP, by omega⟩
        have heq : (∑ i ∈ Te, (Γe i).card) = ∑ ZP ∈ T2, (Γ₂ ZP).card := by
          rw [Finset.sum_disjSum]; simp [T1e, Γe]
        rw [heq] at hcap; omega
      · exfalso
        have h534_lt : capW8000 534 * CAP_UNIT < ∑ ZP ∈ T2, (Γ₂ ZP).card :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (capW8000_mono (by omega))) hgt
        have hmin535 : ∀ q : GenJets, q ≠ 0 → (∀ ZP ∈ T2, q ∈ ZP.comap genToGeo) →
            535 ≤ linWeight 1 5 9 (shape4 q) := by
          intro q hq0 hqmem; by_contra hlt; push_neg at hlt
          have hcap := subcase2b_nonpers_cap_24k_mixed hm T1e Γ₁e (by simp [T1e]) (by simp [T1e])
            T2 Γ₂ hgood hcard2 Te Subset.rfl hno_bad hlayers_T2 534 le_rfl Te Subset.rfl
            ⟨q, hq0, fun i hi => by
              rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
              · simp [T1e] at h0
              · exact hqmem ZP hZP, by omega⟩
          have heq : (∑ i ∈ Te, (Γe i).card) = ∑ ZP ∈ T2, (Γ₂ ZP).card := by
            rw [Finset.sum_disjSum]; simp [T1e, Γe]
          rw [heq] at hcap; omega
        have hlt := branch1_kill_of_minW24k_shift1 T2 (fun ZP => ZP.comap genToGeo) hP2
          (fun ZP hZ => (hht2 ZP hZ).le) hmin535
        omega)
    simpa only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      List.map_nil, List.sum_nil, add_zero] using h0
  · -- `badR2 ≠ []`!
    have h1 := hrun badR2 hbad_irr hbad_pw hbad_pers
      (fun R hR => by have h := hbad_gt R hR; rwa [hsum_filt (fun I => R ∈ I)] at h)
      (fun R hR => by have h := hbad_tp R hR; rwa [hsum_filt (fun I => R ∈ I)] at h)
      (fun W_cut hW1 _ hgt g hg0 hgmem => by
        have hgt' : capW8000 (W_cut - 1) * CAP_UNIT <
            ∑ i ∈ Te.filter (fun i => ∀ R ∈ badR2, R ∉ Pe i), (Γe i).card := by
          rwa [hsum_filt (fun I => ∀ R ∈ badR2, R ∉ I)]
        by_cases h535 : W_cut ≤ 535
        · exact hgood_cap W_cut hW1 h535 hgt' g hg0 fun i hi => by
            obtain ⟨hiT, hnot⟩ := Finset.mem_filter.mp hi
            rcases Finset.mem_disjSum.mp hiT with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
            · simp [T1e] at h0
            · exact hgmem ZP (Finset.mem_filter.mpr ⟨hZP, hnot⟩)
        · exfalso
          have h534_lt : capW8000 534 * CAP_UNIT <
              ∑ i ∈ Te.filter (fun i => ∀ R ∈ badR2, R ∉ Pe i), (Γe i).card :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ (capW8000_mono (by omega))) hgt'
          have hmin535 : ∀ q : GenJets, q ≠ 0 →
              (∀ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), q ∈ ZP.comap genToGeo) →
              535 ≤ linWeight 1 5 9 (shape4 q) := by
            intro q hq0 hqmem
            exact hgood_cap 535 (by decide) le_rfl h534_lt q hq0 fun i hi => by
              obtain ⟨hiT, hnot⟩ := Finset.mem_filter.mp hi
              rcases Finset.mem_disjSum.mp hiT with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
              · simp [T1e] at h0
              · exact hqmem ZP (Finset.mem_filter.mpr ⟨hZP, hnot⟩)
          have hlt := branch1_kill_of_minW24k_shift1
            (T2.filter fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo) (fun ZP => ZP.comap genToGeo)
            (fun ZP hZ => hP2 ZP (Finset.filter_subset _ _ hZ))
            (fun ZP hZ => (hht2 ZP (Finset.filter_subset _ _ hZ)).le) hmin535
          have hge := hlayers24k_mono_subset
            (Finset.filter_subset (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo) T2)
            (fun ZP => ZP.comap genToGeo) hP2 hlayers_T2
          omega)
    have hcov2 : (∑ ZP ∈ T2, (Γ₂ ZP).card) ≤
        (∑ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), (Γ₂ ZP).card) +
          (badR2.map fun R => ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card).sum := by
      have heq_all : (∑ i ∈ Te, (Γe i).card) = ∑ ZP ∈ T2, (Γ₂ ZP).card := by
        rw [Finset.sum_disjSum]; simp [T1e, Γe]
      have heq_good := hsum_filt (fun I => ∀ R ∈ badR2, R ∉ I)
      have heq_map : (badR2.map fun R => ∑ i ∈ Te.filter (fun i => R ∈ Pe i), (Γe i).card) =
          (badR2.map fun R => ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card) :=
        List.map_congr_left fun R _ => hsum_filt (fun I => R ∈ I)
      rw [heq_all, heq_good, heq_map] at hcov_sum
      exact hcov_sum
    omega

end
end Koala6978.Jet4.Subcase2bPool24k

end

-- merged module: Jet4_Subcase2bMain
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 2000000
set_option maxRecDepth 25000

/-!
# Final `h ≤ 2350` Descent Assembly for Operation Mog-6976 (`Jet4_Subcase2bMain`)

Combines:
1. `Jet4_Subcase2bAncillary.ancillary_bound_76` (`Γ_anc.card ≤ 1,238,000,000,000,000` + `T1, T2, V` preconditions),
2. `Jet4_Subcase2bPool24k.subcase2b_global_pool_bound_24k_caseA` (`T1 = [] → ≤ 273,560,000,000,000,000`),
3. `Jet4_Subcase2bPool24k.subcase2b_global_pool_bound_24k_caseB` (`T1 ≠ [] → ≤ 273,560,000,000,000,000`),
into the final low-height bound:
- **`jet4_descent_bound_2350 : Γ.card ≤ 274,798,000,000,000,000`**!
-/

namespace Koala6978.Jet4.Subcase2bMain

noncomputable section

open Finset
open K1 (I K node)
open Koala6978.Jet4.Descent (Messages6977)
open Koala6978.Jet4.Row4Bank24000_6976 (agreement6976 bankDegree6976_2350)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT)
open Koala6978.Jet4.Subcase2bAncillary (ancillary_bound_76)
open Koala6978.Jet4.Subcase2bPool24k (subcase2b_global_pool_bound_24k_caseA
  subcase2b_global_pool_bound_24k_caseB)
open scoped BigOperators

theorem jet4_descent_bound_2350
    {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (hhits : ∀ γ ∈ Γ, ∃ H : Finset I, agreement6976 ≤ H.card ∧ ∀ j ∈ H, (s γ).eval (node j) = w j)
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6976_2350)
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873) :
    Γ.card ≤ 274798000000000000 := by
  classical
  obtain ⟨Γ_anc, T1, Γ₁, T2, Γ₂, V, hAnc_card, hcov,
    hT1_irred, hT1_pw, hT1_pers, hT1_ub,
    hgood, hcard2, hT1_not_T2, hdisj2, hbad2_pers_on,
    hV_jet, hV_T1, hV_T2, hlayers_mixed⟩ :=
    ancillary_bound_76 hm hhits hdeg E hE
  have hpool : (T1.map fun F => (Γ₁ F).card).sum + (∑ ZP ∈ T2, (Γ₂ ZP).card) ≤ 27356 * CAP_UNIT := by
    by_cases hT1_e : T1 = []
    · subst hT1_e
      simp only [List.map_nil, List.sum_nil, zero_add]
      have hlayers_T2 : Koala6978.Jet4.Subcase2bSound24k_V4.NEED_SHIFT1_6976 ≤
          ∑ r ∈ Finset.Icc 1 (Koala6978.Jet4.Row4Bank24000.maxOrder24000 - 1),
            Module.finrank K1_13_6.GenericField
              ↥(Koala6978.Jet4.Subcase2bSound24k.jetSubmodule24000 K1_13_6.GenericField ⊓
                Koala6978.Jet4.Subcase2bSound.symPowSubmodule T2
                  (fun ZP => ZP.comap Koala6978.Jet4.Subcase2b.genToGeo)
                  (fun ZP hZP => by
                    have := (hgood ZP hZP).hZ_prime
                    exact Ideal.comap_isPrime Koala6978.Jet4.Subcase2b.genToGeo ZP) r) := by
        refine hlayers_mixed.trans (Finset.sum_le_sum fun r hr => ?_)
        have : Module.Finite K1_13_6.GenericField
            (Koala6978.Jet4.Subcase2bSound24k.jetSubmodule24000 K1_13_6.GenericField) :=
          Koala6978.Jet4.Subcase2bSound24k.jetSubmodule24000_finite
        exact Submodule.finrank_mono (le_inf (hV_jet r hr) (hV_T2 r hr))
      exact subcase2b_global_pool_bound_24k_caseA hm E hE T2 Γ₂ hgood hcard2 hdisj2 hbad2_pers_on hlayers_T2
    · exact subcase2b_global_pool_bound_24k_caseB hm E hE T1 Γ₁ hT1_e hT1_irred hT1_pw hT1_pers
        hT1_ub T2 Γ₂ hgood hcard2 hT1_not_T2 hdisj2 hbad2_pers_on V hV_jet hV_T1 hV_T2 hlayers_mixed
  have hT1_union : (T1.toFinset.biUnion Γ₁).card ≤ (T1.map fun F => (Γ₁ F).card).sum := by
    have hnd : T1.Nodup := hT1_pw.imp (by intro a b h he; subst he; exact h (Associated.refl a))
    calc (T1.toFinset.biUnion Γ₁).card
        ≤ ∑ F ∈ T1.toFinset, (Γ₁ F).card := Finset.card_biUnion_le
      _ = (T1.map fun F => (Γ₁ F).card).sum := by
          clear hcov hpool hT1_irred hT1_pw hT1_pers hT1_ub hgood hcard2 hT1_not_T2 hdisj2 hbad2_pers_on
            hV_jet hV_T1 hV_T2 hlayers_mixed hAnc_card
          induction T1 with
          | nil => simp
          | cons a t ih =>
            rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
            rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), List.map_cons, List.sum_cons, ih ht]
  have hT2_union : (T2.biUnion Γ₂).card ≤ ∑ ZP ∈ T2, (Γ₂ ZP).card := Finset.card_biUnion_le
  have htot : Γ.card ≤ Γ_anc.card + (T1.toFinset.biUnion Γ₁).card + (T2.biUnion Γ₂).card := by
    calc Γ.card ≤ (Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂).card := Finset.card_le_card hcov
      _ ≤ (Γ_anc ∪ T1.toFinset.biUnion Γ₁).card + (T2.biUnion Γ₂).card := Finset.card_union_le _ _
      _ ≤ Γ_anc.card + (T1.toFinset.biUnion Γ₁).card + (T2.biUnion Γ₂).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hcap_eq : 27356 * CAP_UNIT = 273560000000000000 := by unfold CAP_UNIT; norm_num
  omega

end
end Koala6978.Jet4.Subcase2bMain

end
