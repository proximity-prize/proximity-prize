import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.H16Total6411Moments
import ProximityPrize.SubmissionBinaryLower.Band1bComplement6410
import ProximityPrize.SubmissionBinaryLower.OrdinaryFamilyTickets6407

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407GateOrdinary (count same_counts)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407H16Total (exceptionalCount mixed_lower nativeExceptional exceptional_eq_native)
open B6407HybridP64 (A linePow)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J → ℕ) :
    (∑ i : J, ((f i : ℤ) - (g i : ℤ))) = (((∑ i : J, f i) : ℕ) : ℤ) - (((∑ i : J, g i) : ℕ) : ℤ) := by
  simp only [Finset.sum_sub_distrib, Nat.cast_sum]

private theorem cardinal_surplus (P A R C V lc lv : ℕ)
    (lo : lv ≤ 2 * V) (hi : 2 * C ≤ lc)
    (b : (lc : ℤ) + 2 * ((P : ℤ) - A + R) < lv) : P + R + C < V + A := by omega

private theorem reg_fee_cast (nr fee T s H : ℕ) :
    ((nr * (fee * (T + s * H + 1)) : ℕ) : ℤ) = (nr : ℤ) * (fee : ℤ) * ((T : ℤ) + (s : ℤ) * (H : ℤ) + 1) := by
  push_cast; ring

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi
  exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem tests_const {R : Type} [Fintype R] (m : R → ℕ) (m0 s b J T : ℕ)
    (h : ∀ r, m r = m0) :
    (∑ r : R, Fintype.card (B6402RegularSystem.Tests (m r) s b J T)) =
      Fintype.card R * Fintype.card (B6402RegularSystem.Tests m0 s b J T) := by
  have hp (r : R) : Fintype.card (B6402RegularSystem.Tests (m r) s b J T) =
      Fintype.card (B6402RegularSystem.Tests m0 s b J T) := by
    have haux (a c : ℕ) (hac : a = c) : Fintype.card (B6402RegularSystem.Tests a s b J T) =
        Fintype.card (B6402RegularSystem.Tests c s b J T) := by subst hac; rfl
    exact haux _ _ (h r)
  simp only [hp, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ]

private theorem exceptionalCount_eq_s2e {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card = exceptionalCount f := by
  have hdisj : Disjoint (regular f) (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f) := by
    rw [Finset.disjoint_left]; intro i hr he; exact (Finset.mem_filter.mp he).2.2 hr
  have hun : (regular f).card + (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card = count f.k 2 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    unfold count; apply congrArg Finset.card; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hr | ⟨h2, _⟩); exact (Finset.mem_filter.mp hr).2.1; exact h2
    · intro h2; by_cases hr : i ∈ regular f; exact Or.inl hr; exact Or.inr ⟨h2, hr⟩
  unfold exceptionalCount; omega

private theorem model_partition {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (kcap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
  obtain ⟨a, b, c, e⟩ := same_counts d kcap
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card
    intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  have p := d.D.n_sum_eq_N
  rw [a, b, c, e] at p
  change count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 at p
  unfold exceptionalCount; omega

-- =============================================================================
-- Common untilt infrastructure: (base, reg, th, J) = (12000, 180, 4200, 34550)
-- =============================================================================

noncomputable def untiltWeight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (12000 * A + 180 * (regular f).card + 4200 * (three f).card) - 1

noncomputable def untiltDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  12000 + (if i ∈ regular f then 180 else 0) + (if i ∈ three f then 4200 else 0)

noncomputable def untiltMiss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 180 else 0

private theorem untiltWeight_int_aux (nr n3 : ℕ) :
    ((2 * (12000 * 1482028 + 180 * nr + 4200 * n3) - 1 : ℕ) : ℤ) =
      2 * (12000 * 1482028 + 180 * (nr : ℤ) + 4200 * (n3 : ℤ)) - 1 := by
  have hc : 12000 * 1482028 = 17784336000 := by decide
  rw [hc]
  have pos : 1 ≤ 2 * (17784336000 + 180 * nr + 4200 * n3) := by linarith
  rw [Nat.cast_sub pos]; push_cast; ring

private theorem untiltWeight_int {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (untiltWeight f : ℤ) =
      2 * (12000 * 1482028 + 180 * ((regular f).card : ℤ) + 4200 * ((count f.k 3) : ℤ)) - 1 := by
  have hA : A = 1482028 := rfl
  have h3 : (three f).card = count f.k 3 := by
    unfold three count; apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold untiltWeight; rw [hA, h3]
  exact untiltWeight_int_aux (regular f).card (count f.k 3)

private theorem untilt_rooms_aux (wf n0 n1 n3 nr ne : ℕ)
    (hi : wf ≤ 5540540)
    (plane : wf - 5242874 + 2 * (n0 + n1) < 433453)
    (lowCharge : ne + 3 * n3 ≤ 45000)
    (part : n0 + n1 + n3 + nr + ne = 2097152) :
    1048575 * 34550 ≤ 2 * (12000 * 1482028 + 180 * nr + 4200 * n3) - 1 ∧
    1048575 * 34545 ≤ 2 * (12000 * 1482028 + 180 * nr + 4200 * n3) - 1 - wf := by
  rw [show 1048575 * 34550 = 36228266250 by decide,
      show 1048575 * 34545 = 36223023375 by decide,
      show 12000 * 1482028 = 17784336000 by decide]
  have hnr : 1835426 ≤ nr + n3 := by omega
  have hlow : 36229425359 ≤ 2 * (17784336000 + 180 * nr + 4200 * n3) - 1 := by
    have h1 : 36229425360 ≤ 2 * (17784336000 + 180 * nr + 4200 * n3) := by linarith
    exact Nat.le_sub_of_add_le h1
  constructor
  · exact (by decide : 36228266250 ≤ 36229425359).trans hlow
  · exact ((by decide : 36223023375 ≤ 36229425359 - 5540540).trans (Nat.sub_le_sub_right hlow 5540540)).trans (Nat.sub_le_sub_left hi _)

private theorem untilt_rooms {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (hi : f.WF ≤ 5540540)
    (plane : f.WF - 5242874 + 2 * (count f.k 0 + count f.k 1) < 433453)
    (lowCharge : exceptionalCount f + 3 * count f.k 3 ≤ 45000)
    (part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152) :
    wY * 34550 ≤ untiltWeight f ∧ wY * 34545 ≤ untiltWeight f - f.WF := by
  unfold untiltWeight
  have hA : A = 1482028 := rfl
  have hwY : wY = 1048575 := rfl
  have h3 : (three f).card = count f.k 3 := by
    unfold three count; apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hA, hwY, h3]
  exact untilt_rooms_aux f.WF (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f)
    hi plane lowCharge part

private theorem untilt_regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ untiltDepth f i = 12180 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun hd => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp hd).2)
  exact ⟨fibre.1, fibre.2, by simp only [untiltDepth, ite_eq_left h, ite_eq_right nt]⟩

private theorem untilt_capturing_equation {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (s J T H : ℕ) (hs : 1 ≤ s) (hT : H ≤ T) (height : mixed q f.F ≤ H)
    (surplus : (∑ i, Fintype.card (Seeds (untiltDepth f i) s q T)) +
      (regular f).card * Fintype.card (B6402RegularSystem.Tests 12180 s 180 J (T + s * H)) +
      Fintype.card (TotalSlots wY (untiltWeight f - f.WF) (s - 1) q (T - mixed q f.F) (J - 5)) <
      Fintype.card (TotalSlots wY (untiltWeight f) s q T J) +
      ∑ i, Fintype.card (Seeds (untiltDepth f i - f.k i) (s - 1) q (T - H))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
      E.card ≤ 2097152 * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
      weightedSupportDegree Q wY + 2 * 180 * (regular f).card ≤ untiltWeight f + s * (f.WF - (wY - 1)) ∧
      (∀ i, resultantOrder (untiltDepth f i) (f.k i) s ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * 180 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I), z ∉ E →
        P.natDegree ≤ wY → evalContact (evalZContact f.F z) P = 0 →
        (∀ i, i ∈ Az ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
        A ≤ Az.card → three f ⊆ Az → BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  let y := linePow u₀ u₁ q
  let R := Fin (regular f).card
  obtain ⟨reg, mem, onto⟩ := regular_enum (regular f)
  have facts (r : R) := untilt_regular_site f (reg r) (mem r)
  have num :
      (∑ i, Fintype.card (Seeds (untiltDepth f i) s q T)) +
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (untiltDepth f (reg r)) s 180 J (T + s * H))) +
        Fintype.card (TotalSlots wY (untiltWeight f - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 5)) <
      Fintype.card (TotalSlots wY (untiltWeight f) s q T J) +
        (∑ i, Fintype.card (Seeds (untiltDepth f i - f.k i) (s - 1) q (T - H))) := by
    have eq := tests_const (fun r : R => untiltDepth f (reg r)) 12180 s 180 J (T + s * H) (fun r => (facts r).2.2)
    have htot (a b : ℕ) (h : a = b) :
        Fintype.card (TotalSlots wY (untiltWeight f - a) (s - 1) q (T - mixed q f.F) (J - 5)) =
        Fintype.card (TotalSlots wY (untiltWeight f - b) (s - 1) q (T - mixed q f.F) (J - 5)) := by subst h; rfl
    rw [eq, show Fintype.card R = (regular f).card from Fintype.card_fin _, htot _ _ f.fw]
    exact surplus
  have cover (i : I) (hi : i ∈ regular f) : ∃ r : R, reg r = i ∧ 180 = 180 := by
    obtain ⟨r, hr⟩ := onto i hi; exact ⟨r, hr, rfl⟩
  have marks (i : I) (hi : untiltMiss f i ≠ 0) : ∃ r : R, reg r = i ∧ 180 = untiltMiss f i := by
    by_cases hh : i ∈ regular f
    · obtain ⟨r, hr⟩ := onto i hh; exact ⟨r, hr, by simp only [untiltMiss, ite_eq_left hh]⟩
    · exact (hi (by simp only [untiltMiss, ite_eq_right hh])).elim
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, cap⟩ := regular_capture_cleared
    (w := wY) (W := untiltWeight f) (WF := f.WF) (s := s) (q := q) (T := T) (H := H) (J := J)
    (by decide) hs hT BinaryIRSProfile.domain y
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (untiltDepth f) (untiltMiss f)
    reg (fun _ => 180) marks (regular f) (three f) 12000 180 4200 A
    (by decide) (by decide) cover (fun i => by unfold untiltDepth; split_ifs <;> rfl) (fun i => by unfold untiltMiss; split_ifs <;> rfl) le_rfl f.fc f.F f.eq height
    f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have r := (Finset.card_le_univ (regular f)).trans (le_of_eq BinaryLargeGap.index_card)
  rw [show Fintype.card R = (regular f).card from Fintype.card_fin _] at ec
  exact ⟨Q, E, proper, qcap, ec.trans (Nat.mul_le_mul_right H r), sc, wt, fun i => if hi : i ∈ regular f then by simpa only [ite_eq_left hi] using ordQ i else by simpa only [ite_eq_right hi] using ordQ i, fun z P Az safe => cap z safe P Az⟩

private theorem untilt_order_at (s k r t l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (12000 + r + t) k s ≤ l + 2 * r) :
    (2 * 12000 : ℤ) + 2 * t + s * (2 * (k : ℤ) - 1) ≤ l := by
  interval_cases k <;> simp [resultantOrder] at eq ⊢ <;> omega

private theorem untilt_wI_aux (d nr n3 wf s : ℕ) (hwf : 1048574 ≤ wf)
    (wt : d + 2 * 180 * nr ≤ 2 * (12000 * 1482028 + 180 * nr + 4200 * n3) - 1 + s * (wf - 1048574)) :
    (d : ℤ) + 2 * 180 * (nr : ℤ) ≤
      2 * (12000 * (1482028 : ℤ) + 180 * (nr : ℤ) + 4200 * (n3 : ℤ)) - 1 + (s : ℤ) * ((wf : ℤ) - 1048574) := by
  have hc : 12000 * 1482028 = 17784336000 := by decide
  rw [hc] at wt
  have hpos : 1 ≤ 2 * (17784336000 + 180 * nr + 4200 * n3) := by linarith
  have h := Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub hpos, Nat.cast_sub hwf] at h
  linarith only [h]

private theorem untilt_cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} {gapMax : ℕ} (s : ℕ)
    (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az)
    (wt : weightedSupportDegree Q wY + 2 * 180 * (regular f).card ≤ untiltWeight f + s * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (untiltDepth f i) (f.k i) s ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * 180 else 0))
    (gap : G_val f.WF f.k Az ≤ (gapMax : ℤ)) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (12000 : ℤ) * ((Az.card : ℤ) - A) ≤ (s * gapMax : ℕ) := by
  have site (i : I) :
      (2 * 12000 : ℤ) + (if i ∈ three f then (2 * 4200 : ℤ) else 0) + s * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := untilt_order_at s (f.k i) (if i ∈ regular f then 180 else 0)
      (if i ∈ three f then 4200 else 0) (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
      (kcap i) (by simpa only [untiltDepth, mul_ite, mul_zero] using ordQ i)
    push_cast at h; norm_num [mul_ite, mul_zero] at h ⊢; exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6410Band1b.charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have hw : wY - 1 = 1048574 := by decide
  have hA : A = 1482028 := rfl
  have wI := untilt_wI_aux (weightedSupportDegree Q wY) (regular f).card (three f).card f.WF s
    (hw ▸ f.lower) (by simpa only [untiltWeight, hA, hw] using wt)
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ gapMax := by
    rw [hw] at cg; exact cg ▸ gap
  have hsG : (s : ℤ) * ((f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1))) ≤ (s : ℤ) * (gapMax : ℤ) :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  rw [hA]
  push_cast at sumL hsG ⊢
  linarith only [wI, sumL, hsG]

private theorem untilt_qw_aux (d nr n3 wf s WP : ℕ) (hi : wf ≤ 5540540 - 1048574) (hn3 : n3 ≤ 15000)
    (wt : d + 2 * 180 * nr ≤ 2 * (12000 * 1482028 + 180 * nr + 4200 * n3) - 1 + s * wf)
    (cap : 2 * (12000 * 1482028 + 4200 * 15000) - 1 + s * (5540540 - 1048574) ≤ WP) : d ≤ WP := by
  rw [show 12000 * 1482028 = 17784336000 by decide] at wt cap
  have hpos1 : 1 ≤ 2 * (17784336000 + 180 * nr + 4200 * n3) := by linarith
  have hpos2 : 1 ≤ 2 * (17784336000 + 4200 * 15000) := by decide
  have h1 : s * wf ≤ s * (5540540 - 1048574) := Nat.mul_le_mul_left s hi
  have hz := Int.ofNat_le.mpr wt
  have hcap := Int.ofNat_le.mpr cap
  have h1z := Int.ofNat_le.mpr h1; push_cast at h1z
  have hn3z : (n3 : ℤ) ≤ 15000 := Int.ofNat_le.mpr hn3
  push_cast [Nat.cast_sub hpos1] at hz
  push_cast [Nat.cast_sub hpos2] at hcap
  have hdz : (d : ℤ) ≤ (WP : ℤ) := by linarith only [hz, hcap, h1z, hn3z]
  exact Int.ofNat_le.mp hdz

section Ticket_u2520

private theorem u2520_loc_11998_2519 : rankKerD 11998 2519 = 327300364559 ∧ localMoment 11998 2519 = 2902727388636012 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2520_loc_11999_2519 : rankKerD 11999 2519 = 327357653580 ∧ localMoment 11999 2519 = 2903452826416030 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2520_loc_12000_2519 : rankKerD 12000 2519 = 327414947640 ∧ localMoment 12000 2519 = 2904178385121970 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2520_loc_12000_2520 : rankKerD 12000 2520 = 327531893580 ∧ localMoment 12000 2520 = 2905333079347610 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2520_loc_12178_2519 : rankKerD 12178 2519 = 337693566629 ∧ localMoment 12178 2519 = 3035263938799752 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2520_loc_12180_2520 : rankKerD 12180 2520 = 337930808670 ∧ localMoment 12180 2520 = 3037966111311950 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2520_loc_16197_2519 : rankKerD 16197 2519 = 612269203077 ∧ localMoment 16197 2519 = 7138910992259438 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2520_loc_16200_2520 : rankKerD 16200 2520 = 612729367680 ∧ localMoment 16200 2520 = 7145714629422210 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])

private def localCost_u2520 (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2520 : ℤ) * (T + 1) - q * (localMoment m 2520) -
    ((rankKerD (m - k) 2519 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 2519))

private def groupedLocalCost_u2520 (q T H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * localCost_u2520 q T H 12000 0 +
  (n₁ : ℤ) * localCost_u2520 q T H 12000 1 +
  (nₑ : ℤ) * localCost_u2520 q T H 12000 2 +
  (nᵣ : ℤ) * localCost_u2520 q T H 12180 2 +
  (n₃ : ℤ) * localCost_u2520 q T H 16200 3

private def exactMargin_u2520 (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 1500000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 83910596 - q * 1501741545920) -
    (((T : ℤ) + 1) * 1574688537141063960 - q * 36331710901993194369990)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 83865967 - q * 1500712631644) -
    (((T : ℤ) - H + 1) * 1573609643450674027 - q * 36301534311093286847194)) -
  2 * (groupedLocalCost_u2520 q T H n₀ n₁ n₃ nᵣ nₑ +
    nᵣ * (feeRows 12180 2520 180 34550) * (T + 2520 * H + 1))

def encodedMargin_u2520 (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -693899620777599720399552 + 125797449451904488 * WF + 343746528978221696 * n₀ + 171865800553986056 * n₁ - 123580731499316536 * n₃ + 188887858260 * nₑ
    else
      -693896409488290941830188 + 125797440981441821 * WF + 343746736967305354 * n₀ + 171866020116469834 * n₁ - 123566912183428352 * n₃ + 420022724280 * nₑ
  else
    if upper = false then
      -1387799241092596830334820 + 251594898819943009 * WF + 687493057727277230 * n₀ + 343731600993394070 * n₁ - 247161462916245508 * n₃ + 377775716520 * nₑ
    else
      -1387792818513979273196092 + 251594881879017675 * WF + 687493473705444546 * n₀ + 343732040118361626 * n₁ - 247133824284469140 * n₃ + 840045448560 * nₑ

def row_u2520 (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  -5516007071693 + 1000000 * WF + 2732539 * n₀ + 1366210 * n₁ - 982379 * n₃ + 1 * nₑ

attribute [local irreducible] rankKerD localMoment in
private theorem exact_endpoint_u2520 (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (hW : W = 2 * (12000 * 1482028 + 180 * (nᵣ : ℤ) + 4200 * (n₃ : ℤ)) - 1) :
    exactMargin_u2520 q W WF ((if upper then 106 else 5) * q) n₀ n₁ n₃ nᵣ nₑ =
      encodedMargin_u2520 q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [exactMargin_u2520, encodedMargin_u2520, groupedLocalCost_u2520, localCost_u2520, feeRows,
      u2520_loc_11998_2519.1, u2520_loc_11998_2519.2, u2520_loc_11999_2519.1, u2520_loc_11999_2519.2, u2520_loc_12000_2519.1, u2520_loc_12000_2519.2, u2520_loc_12000_2520.1, u2520_loc_12000_2520.2, u2520_loc_12178_2519.1, u2520_loc_12178_2519.2, u2520_loc_12180_2520.1, u2520_loc_12180_2520.2, u2520_loc_16197_2519.1, u2520_loc_16197_2519.2, u2520_loc_16200_2520.1, u2520_loc_16200_2520.2, part] <;>
    ring

private theorem endpoint_positive_u2520 (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (hp : 0 < q) (lo : 5 * q ≤ H) (hi : H ≤ 106 * q)
    (p : 0 < exactMargin_u2520 q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ)
    (p' : 0 < exactMargin_u2520 q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ) :
    0 < exactMargin_u2520 q W WF H n₀ n₁ n₃ nᵣ nₑ := by
  have eq : (101 * (q : ℤ)) * exactMargin_u2520 q W WF H n₀ n₁ n₃ nᵣ nₑ =
      ((106 * (q : ℤ)) - H) * exactMargin_u2520 q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ +
      ((H : ℤ) - 5 * q) * exactMargin_u2520 q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ := by
    unfold exactMargin_u2520 groupedLocalCost_u2520 localCost_u2520
    push_cast; ring
  by_contra! n
  have left : 101 * (q : ℤ) * exactMargin_u2520 q W WF H n₀ n₁ n₃ nᵣ nₑ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0 ≤ (H : ℤ) - 5 * q := by omega
  have hip : 0 ≤ 106 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) - 5 * q ∨ 0 < 106 * (q : ℤ) - H by omega) with a | a
  · have a0 := mul_pos a p'; have a1 := mul_nonneg hip p.le; omega
  · have a0 := mul_pos a p; have a1 := mul_nonneg lop p'.le; omega

private theorem row_u2520_le_of_not_pos {WF n₀ n₁ n₃ nₑ : ℤ}
    (hWF : 0 ≤ WF) (h0 : 0 ≤ n₀) (h1 : 0 ≤ n₁) (h3 : 0 ≤ n₃) (hE : 0 ≤ nₑ)
    (hfail : ¬(∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin_u2520 qp upper WF n₀ n₁ n₃ nₑ)) :
    row_u2520 WF n₀ n₁ n₃ nₑ ≤ 0 := by
  have step : ∀ {c v : ℤ}, 0 < c → c * v ≤ 0 → v ≤ 0 := fun hc h =>
    le_of_not_gt fun hv => not_lt_of_ge h (mul_pos hc hv)
  push Not at hfail
  obtain ⟨qp, hqp, upper, hle⟩ := hfail
  rcases hqp with rfl | rfl <;> cases upper <;>
    simp only [encodedMargin_u2520, ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide,
      show (true = false) ↔ False by decide] at hle
  · apply step (c := 125797449451904488) (by norm_num)
    have hd : 1000000 * (-693899620777599720399552 + 125797449451904488 * WF + 343746528978221696 * n₀ + 171865800553986056 * n₁ - 123580731499316536 * n₃ + 188887858260 * nₑ) - 125797449451904488 * row_u2520 WF n₀ n₁ n₃ nₑ =
        48142295252458184 +
        92250364058264968 * n₀ +
        67138299625449520 * n₁ +
        41095795943016952 * n₃ +
        63090408808095512 * nₑ := by
      unfold row_u2520; ring
    have hp : (0 : ℤ) ≤ 48142295252458184 +
        92250364058264968 * n₀ +
        67138299625449520 * n₁ +
        41095795943016952 * n₃ +
        63090408808095512 * nₑ := by positivity
    linarith only [hle, hd, hp]
  · apply step (c := 125797440981441821) (by norm_num)
    have hd : 1000000 * (-693896409488290941830188 + 125797440981441821 * WF + 343746736967305354 * n₀ + 171866020116469834 * n₁ - 123566912183428352 * n₃ + 420022724280 * nₑ) - 125797440981441821 * row_u2520 WF n₀ n₁ n₃ nₑ =
        3164566224949181067472953 +
        323385317301886481 * n₀ +
        298273214203731590 * n₁ +
        13852090479482672159 * n₃ +
        294225283298558179 * nₑ := by
      unfold row_u2520; ring
    have hp : (0 : ℤ) ≤ 3164566224949181067472953 +
        323385317301886481 * n₀ +
        298273214203731590 * n₁ +
        13852090479482672159 * n₃ +
        294225283298558179 * nₑ := by positivity
    linarith only [hle, hd, hp]
  · apply step (c := 251594898819943009) (by norm_num)
    have hd : 1000000 * (-1387799241092596830334820 + 251594898819943009 * WF + 687493057727277230 * n₀ + 343731600993394070 * n₁ - 247161462916245508 * n₃ + 377775716520 * nₑ) - 251594898819943009 * row_u2520 WF n₀ n₁ n₃ nₑ =
        93628008417144237 +
        184500728980130149 * n₀ +
        134276599731674110 * n₁ +
        82191591285238411 * n₃ +
        126180817700056991 * nₑ := by
      unfold row_u2520; ring
    have hp : (0 : ℤ) ≤ 93628008417144237 +
        184500728980130149 * n₀ +
        134276599731674110 * n₁ +
        82191591285238411 * n₃ +
        126180817700056991 * nₑ := by positivity
    linarith only [hle, hd, hp]
  · apply step (c := 251594881879017675) (by norm_num)
    have hd : 1000000 * (-1387792818513979273196092 + 251594881879017675 * WF + 687493473705444546 * n₀ + 343732040118361626 * n₁ - 247133824284469140 * n₃ + 840045448560 * nₑ) - 251594881879017675 * row_u2520 WF n₀ n₁ n₃ nₑ =
        6329132447241780047173775 +
        646770635467373175 * n₀ +
        596546428888238250 * n₁ +
        27704180958364548825 * n₃ +
        588450566680982325 * nₑ := by
      unfold row_u2520; ring
    have hp : (0 : ℤ) ≤ 6329132447241780047173775 +
        646770635467373175 * n₀ +
        596546428888238250 * n₁ +
        27704180958364548825 * n₃ +
        588450566680982325 * nₑ := by positivity
    linarith only [hle, hd, hp]

private def witness_u2520 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q = 1 then ⟨true,279,7522274509,400,447,433006,3249253235,7522453854,0,0⟩
  else ⟨true,279,7522274509,400,447,433006,3249253235,15044907708,0,0⟩

private theorem price_u2520 {q : ℕ} (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 12000 44630 47014426319 55437480 q (1500267120 * q) (4900000000000000000 * q) (witness_u2520 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem source_linear_eq_u2520 (W q T : ℕ) (h : 1048575 * 34550 ≤ W) (r : q * 34550 ≤ T + 1) :
    (linearDimension 1048575 W 2520 q T 34550 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 83910596 - q * 1501741545920) -
        (((T : ℤ) + 1) * 1574688537141063960 - q * 36331710901993194369990) := by
  have ss := dimension_eq_moments 1048575 W 2520 q T 34550 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [B6411H16Moments.moments_u2520_src] at ss
  dsimp only at ss; zify at ss; linear_combination ss

private theorem cofactor_linear_eq_u2520 (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 34545 ≤ W - WF) (r : q * 34545 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 2519 q (T - H) 34545 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 83865967 - q * 1500712631644) -
        (((T : ℤ) - H + 1) * 1573609643450674027 - q * 36301534311093286847194) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 2519 q (T - H) 34545 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [B6411H16Moments.moments_u2520_cof] at cs
  dsimp only at cs; zify [hW, hT] at cs; linear_combination cs

private theorem local_cost_grouped_u2520 {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost_u2520 q T H (untiltDepth f i) (f.k i)) =
      groupedLocalCost_u2520 q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      localCost_u2520 q T H (untiltDepth f i) (f.k i) =
      (if i ∈ s0 then localCost_u2520 q T H 12000 0 else 0) +
      (if i ∈ s1 then localCost_u2520 q T H 12000 1 else 0) +
      (if i ∈ s2e then localCost_u2520 q T H 12000 2 else 0) +
      (if i ∈ s2r then localCost_u2520 q T H 12180 2 else 0) +
      (if i ∈ s3 then localCost_u2520 q T H 16200 3 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notthr (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    interval_cases hki : f.k i
    · simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), notthr (by decide), untiltDepth]
    · simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), notthr (by decide), untiltDepth]
    · by_cases hr : i ∈ regular f
      · simp [s0, s1, s2e, s2r, s3, hki, hr, notthr (by decide), untiltDepth]
      · simp [s0, s1, s2e, s2r, s3, hki, hr, notthr (by decide), untiltDepth]
    · have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), ht, untiltDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold groupedLocalCost_u2520 count
  rw [exceptionalCount_eq_s2e f]

private theorem payment_u2520 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 106 * q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 15000)
    (part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152)
    (srcRoom : wY * 34550 ≤ untiltWeight f) (cofRoom : wY * 34545 ≤ untiltWeight f - f.WF)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 22000)
    (pass : ∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool,
      0 < encodedMargin_u2520 qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q) := by
  let H := mixed q f.F
  let T := 1500000000 * q
  let W := untiltWeight f
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF ≤ W := Nat.le_of_lt (Nat.lt_of_sub_pos ((by decide : 0 < wY * 34545).trans_le cofRoom))
  have posMargin : 0 < exactMargin_u2520 q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
    have hWint : (W : ℤ) = 2 * (12000 * 1482028 + 180 * ((regular f).card : ℤ) + 4200 * ((count f.k 3) : ℤ)) - 1 :=
      untiltWeight_int f
    have atEnd (upper : Bool) : 0 < exactMargin_u2520 q W f.WF ((if upper then 106 else 5) * q)
        (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
      rw [exact_endpoint_u2520 q hq upper _ _ _ _ _ _ _ part hWint]
      exact pass q hq upper
    exact endpoint_positive_u2520 q W f.WF H _ _ _ _ _ (by rcases hq with rfl | rfl <;> decide) (mixed_lower f) height (atEnd false) (atEnd true)
  have depth (i : I) : untiltDepth f i ≤ 16380 := by unfold untiltDepth; split_ifs <;> decide
  have room1 (i : I) : q * (2520 + 2 * untiltDepth f i) ≤ T + 1 := by
    have hd := depth i; rcases hq with rfl | rfl <;> dsimp [T] <;> linarith
  have room2 (i : I) : q * (2519 + 2 * (untiltDepth f i - f.k i)) ≤ T - H + 1 := by
    have hd := (Nat.sub_le (untiltDepth f i) (f.k i)).trans (depth i)
    rcases hq with rfl | rfl <;> dsimp [T, H] at * <;> exact (Nat.le_sub_of_add_le (by linarith)).trans (Nat.le_succ _)
  have local_eq (i : I) : localCost_u2520 q T H (untiltDepth f i) (f.k i) =
      (Fintype.card (Seeds (untiltDepth f i) 2520 q T) : ℤ) -
        Fintype.card (Seeds (untiltDepth f i - f.k i) 2519 q (T - H)) := by
    have a := seeds_exact (untiltDepth f i) 2520 q T (room1 i)
    have b := seeds_exact (untiltDepth f i - f.k i) 2519 q (T - H) (room2 i)
    unfold localCost_u2520; zify [hT] at a b; linarith only [a, b]
  have rt : q * 34550 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
  have rc : q * 34545 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> dsimp [T, H] at * <;> exact (Nat.le_sub_of_add_le (by linarith)).trans (Nat.le_succ _)
  have low := (linearDimension_bounds wY W 2520 q T 34550 (by decide) srcRoom).1
  have high := (linearDimension_bounds wY (W - f.WF) 2519 q (T - H) 34545 (by decide) cofRoom).2
  have se := source_linear_eq_u2520 W q T srcRoom rt
  have ce := cofactor_linear_eq_u2520 W f.WF q T H hW hT cofRoom rc
  have budget : (linearDimension wY (W - f.WF) 2519 q (T - H) 34545 2 : ℤ) +
      2 * ((∑ i, localCost_u2520 q T H (untiltDepth f i) (f.k i)) +
        (regular f).card * (feeRows 12180 2520 180 34550) * (T + 2520 * H + 1)) <
      (linearDimension wY W 2520 q T 34550 1 : ℤ) := by
    rw [local_cost_grouped_u2520 f T H kcap]
    change (linearDimension 1048575 (W - f.WF) 2519 q (T - H) 34545 2 : ℤ) + _ <
      (linearDimension 1048575 W 2520 q T 34550 1 : ℤ)
    rw [se, ce]; unfold exactMargin_u2520 at posMargin
    dsimp only [T, H, W] at posMargin ⊢; linarith only [posMargin]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have surp : (∑ i, Fintype.card (Seeds (untiltDepth f i) 2520 q T)) +
      (regular f).card * Fintype.card (B6402RegularSystem.Tests 12180 2520 180 34550 (T + 2520 * H)) +
      Fintype.card (TotalSlots wY (W - f.WF) 2519 q (T - H) 34545) <
      Fintype.card (TotalSlots wY W 2520 q T 34550) +
      ∑ i, Fintype.card (Seeds (untiltDepth f i - f.k i) 2519 q (T - H)) := by
    rw [B6402RegularSystem.card_tests 12180 2520 180 34550 _ (by decide) (by decide)]
    apply cardinal_surplus _ _ _ _ _ _ _ low high
    change _ + 2 * (_ - _ + (((regular f).card * (feeRows 12180 2520 180 34550 * (T + 2520 * H + 1)) : ℕ) : ℤ)) < _
    rw [reg_fee_cast]; exact budget
  obtain ⟨Q, E, proper, qcap, exc, upper, wt, ordQ, cap⟩ :=
    untilt_capturing_equation f 2520 34550 T H (by decide) hT le_rfl surp
  have exc' : E.card ≤ 2097152 * (106 * q) := exc.trans (Nat.mul_le_mul_left _ height)
  have upper' : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 1500267120 * q := by
    intro j a
    have h1 := (upper j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2520 height) T)
    rcases hq with rfl | rfl <;> exact h1.trans (by decide)
  have qw : weightedSupportDegree Q wY ≤ 47014426319 :=
    untilt_qw_aux (weightedSupportDegree Q wY) (regular f).card (three f).card (f.WF - (wY - 1)) 2520 47014426319
      (Nat.sub_le_sub_right hi _) n3 wt (by decide)
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨d⟩ := native z hz; intro i hi'
    rw [← d.fitSet]; apply d.forcedFits i; rw [d.orders]; exact (Finset.mem_filter.mp hi').2
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz
    obtain ⟨d⟩ := native z (Finset.mem_sdiff.mp hz).1
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    exact cap z (P z) (Az z) (Finset.mem_sdiff.mp hz).2 (d.message ▸ d.D.hPdeg)
      (by rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan) fit (d.fitSet ▸ d.D.hAz_card) (forced z (Finset.mem_sdiff.mp hz).1)
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (12000 : ℤ) * ((Az z).card - (A : ℤ)) ≤ (55437480 : ℕ) := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    have hg : G_val f.WF f.k (Az z) ≤ (21999 : ℕ) := by have := gap z hzS; omega
    exact untilt_cleaned_deficit 2520 kcap (forced z hzS) wt ordQ hg
  let cost := 4900000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 12000 44630 (1500267120 * q) 47014426319 55437480 (witness_u2520 q)
      (price_u2520 hq) proper qcap upper' qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have room : 2097152 * (106 * q) + cost ≤
        5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q := by
      unfold escapeReserve cost; rcases hq with rfl | rfl <;> decide
    exact (Nat.add_le_add_right exc' _).trans room

end Ticket_u2520

section Ticket_u2150

private theorem u2150_loc_11998_2149 : rankKerD 11998 2149 = 283387227949 ∧ localMoment 11998 2149 = 2475901624911827 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2150_loc_11999_2149 : rankKerD 11999 2149 = 283436501475 ∧ localMoment 11999 2149 = 2476520528466600 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2150_loc_12000_2149 : rankKerD 12000 2149 = 283485779300 ∧ localMoment 12000 2149 = 2477139535188775 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2150_loc_12000_2150 : rankKerD 12000 2150 = 283606301475 ∧ localMoment 12000 2150 = 2478293215066075 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2150_loc_12178_2149 : rankKerD 12178 2149 = 292325719519 ∧ localMoment 12178 2149 = 2588974510101467 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2150_loc_12180_2150 : rankKerD 12180 2150 = 292550306265 ∧ localMoment 12180 2150 = 2591456140970515 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2150_loc_16197_2149 : rankKerD 16197 2149 = 528176864222 ∧ localMoment 16197 2149 = 6089980787054458 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u2150_loc_16200_2150 : rankKerD 16200 2150 = 528608788575 ∧ localMoment 16200 2150 = 6096200896809675 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])

private def localCost_u2150 (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2150 : ℤ) * (T + 1) - q * (localMoment m 2150) -
    ((rankKerD (m - k) 2149 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 2149))

private def groupedLocalCost_u2150 (q T H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * localCost_u2150 q T H 12000 0 +
  (n₁ : ℤ) * localCost_u2150 q T H 12000 1 +
  (nₑ : ℤ) * localCost_u2150 q T H 12000 2 +
  (nᵣ : ℤ) * localCost_u2150 q T H 12180 2 +
  (n₃ : ℤ) * localCost_u2150 q T H 16200 3

private def exactMargin_u2150 (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 1700000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 71990676 - q * 1281910531800) -
    (((T : ℤ) + 1) * 1344179259338977200 - q * 30999490333465040008050)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 71947527 - q * 1280944667744) -
    (((T : ℤ) - H + 1) * 1343166478517649527 - q * 30971626976399374554744)) -
  2 * (groupedLocalCost_u2150 q T H n₀ n₁ n₃ nᵣ nₑ +
    nᵣ * (feeRows 12180 2150 180 34550) * (T + 2150 * H + 1))

def encodedMargin_u2150 (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -674708386628636112317462 + 122309514667542148 * WF + 335072292752432956 * n₀ + 167528926160099906 * n₁ - 107524798220949586 * n₃ + 175961397660 * nₑ
    else
      -674705982350857068771398 + 122309507400841921 * WF + 335072441146755474 * n₀ + 167529084508543074 * n₁ - 107513037143874512 * n₃ + 344263093080 * nₑ
  else
    if upper = false then
      -1349416772860382993091820 + 244619029263136769 * WF + 670144585307763210 * n₀ + 335057852221652760 * n₁ - 215049596378649118 * n₃ + 351922795320 * nₑ
    else
      -1349411964304824905999692 + 244619014729736315 * WF + 670144882096408246 * n₀ + 335058168918539096 * n₁ - 215026074224498970 * n₃ + 688526186160 * nₑ

def row_u2150 (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  -5516401470995 + 1000000 * WF + 2739543 * n₀ + 1369712 * n₁ - 879121 * n₃ + 1 * nₑ

attribute [local irreducible] rankKerD localMoment in
private theorem exact_endpoint_u2150 (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (hW : W = 2 * (12000 * 1482028 + 180 * (nᵣ : ℤ) + 4200 * (n₃ : ℤ)) - 1) :
    exactMargin_u2150 q W WF ((if upper then 106 else 5) * q) n₀ n₁ n₃ nᵣ nₑ =
      encodedMargin_u2150 q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [exactMargin_u2150, encodedMargin_u2150, groupedLocalCost_u2150, localCost_u2150, feeRows,
      u2150_loc_11998_2149.1, u2150_loc_11998_2149.2, u2150_loc_11999_2149.1, u2150_loc_11999_2149.2, u2150_loc_12000_2149.1, u2150_loc_12000_2149.2, u2150_loc_12000_2150.1, u2150_loc_12000_2150.2, u2150_loc_12178_2149.1, u2150_loc_12178_2149.2, u2150_loc_12180_2150.1, u2150_loc_12180_2150.2, u2150_loc_16197_2149.1, u2150_loc_16197_2149.2, u2150_loc_16200_2150.1, u2150_loc_16200_2150.2, part] <;>
    ring

private theorem endpoint_positive_u2150 (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (hp : 0 < q) (lo : 5 * q ≤ H) (hi : H ≤ 106 * q)
    (p : 0 < exactMargin_u2150 q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ)
    (p' : 0 < exactMargin_u2150 q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ) :
    0 < exactMargin_u2150 q W WF H n₀ n₁ n₃ nᵣ nₑ := by
  have eq : (101 * (q : ℤ)) * exactMargin_u2150 q W WF H n₀ n₁ n₃ nᵣ nₑ =
      ((106 * (q : ℤ)) - H) * exactMargin_u2150 q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ +
      ((H : ℤ) - 5 * q) * exactMargin_u2150 q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ := by
    unfold exactMargin_u2150 groupedLocalCost_u2150 localCost_u2150
    push_cast; ring
  by_contra! n
  have left : 101 * (q : ℤ) * exactMargin_u2150 q W WF H n₀ n₁ n₃ nᵣ nₑ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0 ≤ (H : ℤ) - 5 * q := by omega
  have hip : 0 ≤ 106 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) - 5 * q ∨ 0 < 106 * (q : ℤ) - H by omega) with a | a
  · have a0 := mul_pos a p'; have a1 := mul_nonneg hip p.le; omega
  · have a0 := mul_pos a p; have a1 := mul_nonneg lop p'.le; omega

private theorem row_u2150_le_of_not_pos {WF n₀ n₁ n₃ nₑ : ℤ}
    (hWF : 0 ≤ WF) (h0 : 0 ≤ n₀) (h1 : 0 ≤ n₁) (h3 : 0 ≤ n₃) (hE : 0 ≤ nₑ)
    (hfail : ¬(∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin_u2150 qp upper WF n₀ n₁ n₃ nₑ)) :
    row_u2150 WF n₀ n₁ n₃ nₑ ≤ 0 := by
  have step : ∀ {c v : ℤ}, 0 < c → c * v ≤ 0 → v ≤ 0 := fun hc h =>
    le_of_not_gt fun hv => not_lt_of_ge h (mul_pos hc hv)
  push Not at hfail
  obtain ⟨qp, hqp, upper, hle⟩ := hfail
  rcases hqp with rfl | rfl <;> cases upper <;>
    simp only [encodedMargin_u2150, ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide,
      show (true = false) ↔ False by decide] at hle
  · apply step (c := 122309514667542148) (by norm_num)
    have hd : 1000000 * (-674708386628636112317462 + 122309514667542148 * WF + 335072292752432956 * n₀ + 167528926160099906 * n₁ - 107524798220949586 * n₃ + 175961397660 * nₑ) - 122309514667542148 * row_u2150 WF n₀ n₁ n₃ nₑ =
        77921290899997260 +
        118011570537241636 * n₀ +
        116205791415378624 * n₁ +
        64623094734691908 * n₃ +
        53651882992457852 * nₑ := by
      unfold row_u2150; ring
    have hp : (0 : ℤ) ≤ 77921290899997260 +
        118011570537241636 * n₀ +
        116205791415378624 * n₁ +
        64623094734691908 * n₃ +
        53651882992457852 * nₑ := by positivity
    linarith only [hle, hd, hp]
  · apply step (c := 122309507400841921) (by norm_num)
    have hd : 1000000 * (-674705982350857068771398 + 122309507400841921 * WF + 335072441146755474 * n₀ + 167529084508543074 * n₁ - 107513037143874512 * n₃ + 344263093080 * nₑ) - 122309507400841921 * row_u2150 WF n₀ n₁ n₃ nₑ =
        2364191821143334463581395 +
        286313330795217897 * n₀ +
        284507521084703248 * n₁ +
        11819311861038431441 * n₃ +
        221953585679158079 * nₑ := by
      unfold row_u2150; ring
    have hp : (0 : ℤ) ≤ 2364191821143334463581395 +
        286313330795217897 * n₀ +
        284507521084703248 * n₁ +
        11819311861038431441 * n₃ +
        221953585679158079 * nₑ := by positivity
    linarith only [hle, hd, hp]
  · apply step (c := 244619029263136769) (by norm_num)
    have hd : 1000000 * (-1349416772860382993091820 + 244619029263136769 * WF + 670144585307763210 * n₀ + 335057852221652760 * n₁ - 215049596378649118 * n₃ + 351922795320 * nₑ) - 244619029263136769 * row_u2150 WF n₀ n₁ n₃ nₑ =
        153630347651515155 +
        236023141716443433 * n₀ +
        232411583169859472 * n₁ +
        129246188941500049 * n₃ +
        107303766056863231 * nₑ := by
      unfold row_u2150; ring
    have hp : (0 : ℤ) ≤ 153630347651515155 +
        236023141716443433 * n₀ +
        232411583169859472 * n₁ +
        129246188941500049 * n₃ +
        107303766056863231 * nₑ := by positivity
    linarith only [hle, hd, hp]
  · apply step (c := 244619014729736315) (by norm_num)
    have hd : 1000000 * (-1349411964304824905999692 + 244619014729736315 * WF + 670144882096408246 * n₀ + 335058168918539096 * n₁ - 215026074224498970 * n₃ + 688526186160 * nₑ) - 244619014729736315 * row_u2150 WF n₀ n₁ n₃ nₑ =
        4728383640074434778683425 +
        572626662232395955 * n₀ +
        569015042508508720 * n₁ +
        23638623721548979115 * n₃ +
        443907171430263685 * nₑ := by
      unfold row_u2150; ring
    have hp : (0 : ℤ) ≤ 4728383640074434778683425 +
        572626662232395955 * n₀ +
        569015042508508720 * n₁ +
        23638623721548979115 * n₃ +
        443907171430263685 * nₑ := by positivity
    linarith only [hle, hd, hp]

private def witness_u2150 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q = 1 then ⟨true,242,7256355636,400,507,432946,2776571499,7256528641,0,0⟩
  else ⟨true,242,7256355636,400,507,432946,2776571499,14513057282,0,0⟩

private theorem price_u2150 {q : ℕ} (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 12000 43150 45352398899 47297850 q (1700227900 * q) (4800000000000000000 * q) (witness_u2150 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem source_linear_eq_u2150 (W q T : ℕ) (h : 1048575 * 34550 ≤ W) (r : q * 34550 ≤ T + 1) :
    (linearDimension 1048575 W 2150 q T 34550 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 71990676 - q * 1281910531800) -
        (((T : ℤ) + 1) * 1344179259338977200 - q * 30999490333465040008050) := by
  have ss := dimension_eq_moments 1048575 W 2150 q T 34550 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [B6411H16Moments.moments_u2150_src] at ss
  dsimp only at ss; zify at ss; linear_combination ss

private theorem cofactor_linear_eq_u2150 (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 34545 ≤ W - WF) (r : q * 34545 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 2149 q (T - H) 34545 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 71947527 - q * 1280944667744) -
        (((T : ℤ) - H + 1) * 1343166478517649527 - q * 30971626976399374554744) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 2149 q (T - H) 34545 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [B6411H16Moments.moments_u2150_cof] at cs
  dsimp only at cs; zify [hW, hT] at cs; linear_combination cs

private theorem local_cost_grouped_u2150 {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost_u2150 q T H (untiltDepth f i) (f.k i)) =
      groupedLocalCost_u2150 q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      localCost_u2150 q T H (untiltDepth f i) (f.k i) =
      (if i ∈ s0 then localCost_u2150 q T H 12000 0 else 0) +
      (if i ∈ s1 then localCost_u2150 q T H 12000 1 else 0) +
      (if i ∈ s2e then localCost_u2150 q T H 12000 2 else 0) +
      (if i ∈ s2r then localCost_u2150 q T H 12180 2 else 0) +
      (if i ∈ s3 then localCost_u2150 q T H 16200 3 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notthr (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    interval_cases hki : f.k i
    · simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), notthr (by decide), untiltDepth]
    · simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), notthr (by decide), untiltDepth]
    · by_cases hr : i ∈ regular f
      · simp [s0, s1, s2e, s2r, s3, hki, hr, notthr (by decide), untiltDepth]
      · simp [s0, s1, s2e, s2r, s3, hki, hr, notthr (by decide), untiltDepth]
    · have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), ht, untiltDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold groupedLocalCost_u2150 count
  rw [exceptionalCount_eq_s2e f]

private theorem payment_u2150 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 106 * q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 15000)
    (part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152)
    (srcRoom : wY * 34550 ≤ untiltWeight f) (cofRoom : wY * 34545 ≤ untiltWeight f - f.WF)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 22000)
    (pass : ∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool,
      0 < encodedMargin_u2150 qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q) := by
  let H := mixed q f.F
  let T := 1700000000 * q
  let W := untiltWeight f
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF ≤ W := Nat.le_of_lt (Nat.lt_of_sub_pos ((by decide : 0 < wY * 34545).trans_le cofRoom))
  have posMargin : 0 < exactMargin_u2150 q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
    have hWint : (W : ℤ) = 2 * (12000 * 1482028 + 180 * ((regular f).card : ℤ) + 4200 * ((count f.k 3) : ℤ)) - 1 :=
      untiltWeight_int f
    have atEnd (upper : Bool) : 0 < exactMargin_u2150 q W f.WF ((if upper then 106 else 5) * q)
        (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
      rw [exact_endpoint_u2150 q hq upper _ _ _ _ _ _ _ part hWint]
      exact pass q hq upper
    exact endpoint_positive_u2150 q W f.WF H _ _ _ _ _ (by rcases hq with rfl | rfl <;> decide) (mixed_lower f) height (atEnd false) (atEnd true)
  have depth (i : I) : untiltDepth f i ≤ 16380 := by unfold untiltDepth; split_ifs <;> decide
  have room1 (i : I) : q * (2150 + 2 * untiltDepth f i) ≤ T + 1 := by
    have hd := depth i; rcases hq with rfl | rfl <;> dsimp [T] <;> linarith
  have room2 (i : I) : q * (2149 + 2 * (untiltDepth f i - f.k i)) ≤ T - H + 1 := by
    have hd := (Nat.sub_le (untiltDepth f i) (f.k i)).trans (depth i)
    rcases hq with rfl | rfl <;> dsimp [T, H] at * <;> exact (Nat.le_sub_of_add_le (by linarith)).trans (Nat.le_succ _)
  have local_eq (i : I) : localCost_u2150 q T H (untiltDepth f i) (f.k i) =
      (Fintype.card (Seeds (untiltDepth f i) 2150 q T) : ℤ) -
        Fintype.card (Seeds (untiltDepth f i - f.k i) 2149 q (T - H)) := by
    have a := seeds_exact (untiltDepth f i) 2150 q T (room1 i)
    have b := seeds_exact (untiltDepth f i - f.k i) 2149 q (T - H) (room2 i)
    unfold localCost_u2150; zify [hT] at a b; linarith only [a, b]
  have rt : q * 34550 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
  have rc : q * 34545 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> dsimp [T, H] at * <;> exact (Nat.le_sub_of_add_le (by linarith)).trans (Nat.le_succ _)
  have low := (linearDimension_bounds wY W 2150 q T 34550 (by decide) srcRoom).1
  have high := (linearDimension_bounds wY (W - f.WF) 2149 q (T - H) 34545 (by decide) cofRoom).2
  have se := source_linear_eq_u2150 W q T srcRoom rt
  have ce := cofactor_linear_eq_u2150 W f.WF q T H hW hT cofRoom rc
  have budget : (linearDimension wY (W - f.WF) 2149 q (T - H) 34545 2 : ℤ) +
      2 * ((∑ i, localCost_u2150 q T H (untiltDepth f i) (f.k i)) +
        (regular f).card * (feeRows 12180 2150 180 34550) * (T + 2150 * H + 1)) <
      (linearDimension wY W 2150 q T 34550 1 : ℤ) := by
    rw [local_cost_grouped_u2150 f T H kcap]
    change (linearDimension 1048575 (W - f.WF) 2149 q (T - H) 34545 2 : ℤ) + _ <
      (linearDimension 1048575 W 2150 q T 34550 1 : ℤ)
    rw [se, ce]; unfold exactMargin_u2150 at posMargin
    dsimp only [T, H, W] at posMargin ⊢; linarith only [posMargin]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have surp : (∑ i, Fintype.card (Seeds (untiltDepth f i) 2150 q T)) +
      (regular f).card * Fintype.card (B6402RegularSystem.Tests 12180 2150 180 34550 (T + 2150 * H)) +
      Fintype.card (TotalSlots wY (W - f.WF) 2149 q (T - H) 34545) <
      Fintype.card (TotalSlots wY W 2150 q T 34550) +
      ∑ i, Fintype.card (Seeds (untiltDepth f i - f.k i) 2149 q (T - H)) := by
    rw [B6402RegularSystem.card_tests 12180 2150 180 34550 _ (by decide) (by decide)]
    apply cardinal_surplus _ _ _ _ _ _ _ low high
    change _ + 2 * (_ - _ + (((regular f).card * (feeRows 12180 2150 180 34550 * (T + 2150 * H + 1)) : ℕ) : ℤ)) < _
    rw [reg_fee_cast]; exact budget
  obtain ⟨Q, E, proper, qcap, exc, upper, wt, ordQ, cap⟩ :=
    untilt_capturing_equation f 2150 34550 T H (by decide) hT le_rfl surp
  have exc' : E.card ≤ 2097152 * (106 * q) := exc.trans (Nat.mul_le_mul_left _ height)
  have upper' : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 1700227900 * q := by
    intro j a
    have h1 := (upper j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2150 height) T)
    rcases hq with rfl | rfl <;> exact h1.trans (by decide)
  have qw : weightedSupportDegree Q wY ≤ 45352398899 :=
    untilt_qw_aux (weightedSupportDegree Q wY) (regular f).card (three f).card (f.WF - (wY - 1)) 2150 45352398899
      (Nat.sub_le_sub_right hi _) n3 wt (by decide)
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨d⟩ := native z hz; intro i hi'
    rw [← d.fitSet]; apply d.forcedFits i; rw [d.orders]; exact (Finset.mem_filter.mp hi').2
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz
    obtain ⟨d⟩ := native z (Finset.mem_sdiff.mp hz).1
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    exact cap z (P z) (Az z) (Finset.mem_sdiff.mp hz).2 (d.message ▸ d.D.hPdeg)
      (by rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan) fit (d.fitSet ▸ d.D.hAz_card) (forced z (Finset.mem_sdiff.mp hz).1)
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (12000 : ℤ) * ((Az z).card - (A : ℤ)) ≤ (47297850 : ℕ) := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    have hg : G_val f.WF f.k (Az z) ≤ (21999 : ℕ) := by have := gap z hzS; omega
    exact untilt_cleaned_deficit 2150 kcap (forced z hzS) wt ordQ hg
  let cost := 4800000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 12000 43150 (1700227900 * q) 45352398899 47297850 (witness_u2150 q)
      (price_u2150 hq) proper qcap upper' qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have room : 2097152 * (106 * q) + cost ≤
        5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q := by
      unfold escapeReserve cost; rcases hq with rfl | rfl <;> decide
    exact (Nat.add_le_add_right exc' _).trans room

end Ticket_u2150

section Ticket_u1750

private theorem u1750_loc_11998_1749 : rankKerD 11998 1749 = 234395280749 ∧ localMoment 11998 1749 = 2014824252708127 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u1750_loc_11999_1749 : rankKerD 11999 1749 = 234435734875 ∧ localMoment 11999 1749 = 2015327984281500 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u1750_loc_12000_1749 : rankKerD 12000 1749 = 234476192500 ∧ localMoment 12000 1749 = 2015831799823875 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u1750_loc_12000_1750 : rankKerD 12000 1750 = 234600734875 ∧ localMoment 12000 1750 = 2016984712514375 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u1750_loc_12178_1749 : rankKerD 12178 1749 = 241733392319 ∧ localMoment 12178 1749 = 2106855365645767 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u1750_loc_12180_1750 : rankKerD 12180 1750 = 241944143665 ∧ localMoment 12180 1750 = 2109098902830815 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u1750_loc_16197_1749 : rankKerD 16197 1749 = 435101295622 ∧ localMoment 16197 1749 = 4956358719355358 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem u1750_loc_16200_1750 : rankKerD 16200 1750 = 435502381975 ∧ localMoment 16200 1750 = 4961948318537975 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])

private def localCost_u1750 (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1750 : ℤ) * (T + 1) - q * (localMoment m 1750) -
    ((rankKerD (m - k) 1749 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 1749))

private def groupedLocalCost_u1750 (q T H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * localCost_u1750 q T H 12000 0 +
  (n₁ : ℤ) * localCost_u1750 q T H 12000 1 +
  (nₑ : ℤ) * localCost_u1750 q T H 12000 2 +
  (nᵣ : ℤ) * localCost_u1750 q T H 12180 2 +
  (n₃ : ℤ) * localCost_u1750 q T H 16200 3

private def exactMargin_u1750 (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 2050000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 58950276 - q * 1043925898400) -
    (((T : ℤ) + 1) * 1094634547795019000 - q * 25234184303830943729750)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 58908727 - q * 1043028350744) -
    (((T : ℤ) - H + 1) * 1093693401826662527 - q * 25208822430939000592244)) -
  2 * (groupedLocalCost_u1750 q T H n₀ n₁ n₃ nᵣ nₑ +
    nᵣ * (feeRows 12180 1750 180 34550) * (T + 1750 * H + 1))

def encodedMargin_u1750 (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -666330440240678293765662 + 120761847086014348 * WF + 331736325844280156 * n₀ + 165861071299025906 * n₁ - 86618402271619586 * n₃ + 162485805660 * nₑ
    else
      -666328807066804254878598 + 120761841136232921 * WF + 331736421072929874 * n₀ + 165861174700115874 * n₁ - 86608855149813712 * n₃ + 274058629080 * nₑ
  else
    if upper = false then
      -1332660880156316250695820 + 241523694113119969 * WF + 663472651526736810 * n₀ + 331722142517143560 * n₁ - 173236804500986318 * n₃ + 324971611320 * nₑ
    else
      -1332657613808568172921692 + 241523682213557115 * WF + 663472841984036246 * n₀ + 331722349319323496 * n₁ - 173217710257374570 * n₃ + 548117258160 * nₑ

def row_u1750 (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  -5517723157763 + 1000000 * WF + 2747029 * n₀ + 1373455 * n₁ - 717267 * n₃ + 1 * nₑ

attribute [local irreducible] rankKerD localMoment in
private theorem exact_endpoint_u1750 (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (hW : W = 2 * (12000 * 1482028 + 180 * (nᵣ : ℤ) + 4200 * (n₃ : ℤ)) - 1) :
    exactMargin_u1750 q W WF ((if upper then 106 else 5) * q) n₀ n₁ n₃ nᵣ nₑ =
      encodedMargin_u1750 q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [exactMargin_u1750, encodedMargin_u1750, groupedLocalCost_u1750, localCost_u1750, feeRows,
      u1750_loc_11998_1749.1, u1750_loc_11998_1749.2, u1750_loc_11999_1749.1, u1750_loc_11999_1749.2, u1750_loc_12000_1749.1, u1750_loc_12000_1749.2, u1750_loc_12000_1750.1, u1750_loc_12000_1750.2, u1750_loc_12178_1749.1, u1750_loc_12178_1749.2, u1750_loc_12180_1750.1, u1750_loc_12180_1750.2, u1750_loc_16197_1749.1, u1750_loc_16197_1749.2, u1750_loc_16200_1750.1, u1750_loc_16200_1750.2, part] <;>
    ring

private theorem endpoint_positive_u1750 (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (hp : 0 < q) (lo : 5 * q ≤ H) (hi : H ≤ 106 * q)
    (p : 0 < exactMargin_u1750 q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ)
    (p' : 0 < exactMargin_u1750 q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ) :
    0 < exactMargin_u1750 q W WF H n₀ n₁ n₃ nᵣ nₑ := by
  have eq : (101 * (q : ℤ)) * exactMargin_u1750 q W WF H n₀ n₁ n₃ nᵣ nₑ =
      ((106 * (q : ℤ)) - H) * exactMargin_u1750 q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ +
      ((H : ℤ) - 5 * q) * exactMargin_u1750 q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ := by
    unfold exactMargin_u1750 groupedLocalCost_u1750 localCost_u1750
    push_cast; ring
  by_contra! n
  have left : 101 * (q : ℤ) * exactMargin_u1750 q W WF H n₀ n₁ n₃ nᵣ nₑ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0 ≤ (H : ℤ) - 5 * q := by omega
  have hip : 0 ≤ 106 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) - 5 * q ∨ 0 < 106 * (q : ℤ) - H by omega) with a | a
  · have a0 := mul_pos a p'; have a1 := mul_nonneg hip p.le; omega
  · have a0 := mul_pos a p; have a1 := mul_nonneg lop p'.le; omega

private theorem row_u1750_le_of_not_pos {WF n₀ n₁ n₃ nₑ : ℤ}
    (hWF : 0 ≤ WF) (h0 : 0 ≤ n₀) (h1 : 0 ≤ n₁) (h3 : 0 ≤ n₃) (hE : 0 ≤ nₑ)
    (hfail : ¬(∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin_u1750 qp upper WF n₀ n₁ n₃ nₑ)) :
    row_u1750 WF n₀ n₁ n₃ nₑ ≤ 0 := by
  have step : ∀ {c v : ℤ}, 0 < c → c * v ≤ 0 → v ≤ 0 := fun hc h =>
    le_of_not_gt fun hv => not_lt_of_ge h (mul_pos hc hv)
  push Not at hfail
  obtain ⟨qp, hqp, upper, hle⟩ := hfail
  rcases hqp with rfl | rfl <;> cases upper <;>
    simp only [encodedMargin_u1750, ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide,
      show (true = false) ↔ False by decide] at hle
  · apply step (c := 120761847086014348) (by norm_num)
    have hd : 1000000 * (-666330440240678293765662 + 120761847086014348 * WF + 331736325844280156 * n₀ + 165861071299025906 * n₁ - 86618402271619586 * n₃ + 162485805660 * nₑ) - 120761847086014348 * row_u1750 WF n₀ n₁ n₃ nₑ =
        57334354823583524 +
        29805433247627908 * n₀ +
        108609504069667660 * n₁ +
        85502224667346916 * n₃ +
        41723958573985652 * nₑ := by
      unfold row_u1750; ring
    have hp : (0 : ℤ) ≤ 57334354823583524 +
        29805433247627908 * n₀ +
        108609504069667660 * n₁ +
        85502224667346916 * n₃ +
        41723958573985652 * nₑ := by positivity
    linarith only [hle, hd, hp]
  · apply step (c := 120761841136232921) (by norm_num)
    have hd : 1000000 * (-666328807066804254878598 + 120761841136232921 * WF + 331736421072929874 * n₀ + 165861174700115874 * n₁ - 86608855149813712 * n₃ + 274058629080 * nₑ) - 120761841136232921 * row_u1750 WF n₀ n₁ n₃ nₑ =
        1600344684609855799315723 +
        141378305089258291 * n₀ +
        220182351087487945 * n₁ +
        9628356448666546907 * n₃ +
        153296787943767079 * nₑ := by
      unfold row_u1750; ring
    have hp : (0 : ℤ) ≤ 1600344684609855799315723 +
        141378305089258291 * n₀ +
        220182351087487945 * n₁ +
        9628356448666546907 * n₃ +
        153296787943767079 * nₑ := by positivity
    linarith only [hle, hd, hp]
  · apply step (c := 241523694113119969) (by norm_num)
    have hd : 1000000 * (-1332660880156316250695820 + 241523694113119969 * WF + 663472651526736810 * n₀ + 331722142517143560 * n₁ - 173236804500986318 * n₃ + 324971611320 * nₑ) - 241523694113119969 * row_u1750 WF n₀ n₁ n₃ nₑ =
        112958382912669347 +
        59610866974677899 * n₀ +
        217219008372977105 * n₁ +
        171004448902804723 * n₃ +
        83447917206880031 * nₑ := by
      unfold row_u1750; ring
    have hp : (0 : ℤ) ≤ 112958382912669347 +
        59610866974677899 * n₀ +
        217219008372977105 * n₁ +
        171004448902804723 * n₃ +
        83447917206880031 * nₑ := by positivity
    linarith only [hle, hd, hp]
  · apply step (c := 241523682213557115) (by norm_num)
    have hd : 1000000 * (-1332657613808568172921692 + 241523682213557115 * WF + 663472841984036246 * n₀ + 331722349319323496 * n₁ - 173217710257374570 * n₃ + 548117258160 * nₑ) - 241523682213557115 * row_u1750 WF n₀ n₁ n₃ nₑ =
        3200689367509384864133745 +
        282756610657938665 * n₀ +
        440364702408617675 * n₁ +
        19256712896901204705 * n₃ +
        306593575946442885 * nₑ := by
      unfold row_u1750; ring
    have hp : (0 : ℤ) ≤ 3200689367509384864133745 +
        282756610657938665 * n₀ +
        440364702408617675 * n₁ +
        19256712896901204705 * n₃ +
        306593575946442885 * nₑ := by positivity
    linarith only [hle, hd, hp]

private def witness_u1750 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q = 1 then ⟨true,201,6968878040,400,600,432853,2265563932,6969044191,0,0⟩
  else ⟨true,201,6968878040,400,600,432853,2265563932,13938088382,0,0⟩

private theorem price_u1750 {q : ℕ} (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 12000 41550 43555612499 38498250 q (2050185500 * q) (4700000000000000000 * q) (witness_u1750 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem source_linear_eq_u1750 (W q T : ℕ) (h : 1048575 * 34550 ≤ W) (r : q * 34550 ≤ T + 1) :
    (linearDimension 1048575 W 1750 q T 34550 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 58950276 - q * 1043925898400) -
        (((T : ℤ) + 1) * 1094634547795019000 - q * 25234184303830943729750) := by
  have ss := dimension_eq_moments 1048575 W 1750 q T 34550 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [B6411H16Moments.moments_u1750_src] at ss
  dsimp only at ss; zify at ss; linear_combination ss

private theorem cofactor_linear_eq_u1750 (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 34545 ≤ W - WF) (r : q * 34545 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1749 q (T - H) 34545 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 58908727 - q * 1043028350744) -
        (((T : ℤ) - H + 1) * 1093693401826662527 - q * 25208822430939000592244) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 1749 q (T - H) 34545 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [B6411H16Moments.moments_u1750_cof] at cs
  dsimp only at cs; zify [hW, hT] at cs; linear_combination cs

private theorem local_cost_grouped_u1750 {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost_u1750 q T H (untiltDepth f i) (f.k i)) =
      groupedLocalCost_u1750 q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      localCost_u1750 q T H (untiltDepth f i) (f.k i) =
      (if i ∈ s0 then localCost_u1750 q T H 12000 0 else 0) +
      (if i ∈ s1 then localCost_u1750 q T H 12000 1 else 0) +
      (if i ∈ s2e then localCost_u1750 q T H 12000 2 else 0) +
      (if i ∈ s2r then localCost_u1750 q T H 12180 2 else 0) +
      (if i ∈ s3 then localCost_u1750 q T H 16200 3 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notthr (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    interval_cases hki : f.k i
    · simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), notthr (by decide), untiltDepth]
    · simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), notthr (by decide), untiltDepth]
    · by_cases hr : i ∈ regular f
      · simp [s0, s1, s2e, s2r, s3, hki, hr, notthr (by decide), untiltDepth]
      · simp [s0, s1, s2e, s2r, s3, hki, hr, notthr (by decide), untiltDepth]
    · have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), ht, untiltDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold groupedLocalCost_u1750 count
  rw [exceptionalCount_eq_s2e f]

private theorem payment_u1750 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 106 * q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 15000)
    (part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152)
    (srcRoom : wY * 34550 ≤ untiltWeight f) (cofRoom : wY * 34545 ≤ untiltWeight f - f.WF)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 22000)
    (pass : ∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool,
      0 < encodedMargin_u1750 qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q) := by
  let H := mixed q f.F
  let T := 2050000000 * q
  let W := untiltWeight f
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF ≤ W := Nat.le_of_lt (Nat.lt_of_sub_pos ((by decide : 0 < wY * 34545).trans_le cofRoom))
  have posMargin : 0 < exactMargin_u1750 q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
    have hWint : (W : ℤ) = 2 * (12000 * 1482028 + 180 * ((regular f).card : ℤ) + 4200 * ((count f.k 3) : ℤ)) - 1 :=
      untiltWeight_int f
    have atEnd (upper : Bool) : 0 < exactMargin_u1750 q W f.WF ((if upper then 106 else 5) * q)
        (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
      rw [exact_endpoint_u1750 q hq upper _ _ _ _ _ _ _ part hWint]
      exact pass q hq upper
    exact endpoint_positive_u1750 q W f.WF H _ _ _ _ _ (by rcases hq with rfl | rfl <;> decide) (mixed_lower f) height (atEnd false) (atEnd true)
  have depth (i : I) : untiltDepth f i ≤ 16380 := by unfold untiltDepth; split_ifs <;> decide
  have room1 (i : I) : q * (1750 + 2 * untiltDepth f i) ≤ T + 1 := by
    have hd := depth i; rcases hq with rfl | rfl <;> dsimp [T] <;> linarith
  have room2 (i : I) : q * (1749 + 2 * (untiltDepth f i - f.k i)) ≤ T - H + 1 := by
    have hd := (Nat.sub_le (untiltDepth f i) (f.k i)).trans (depth i)
    rcases hq with rfl | rfl <;> dsimp [T, H] at * <;> exact (Nat.le_sub_of_add_le (by linarith)).trans (Nat.le_succ _)
  have local_eq (i : I) : localCost_u1750 q T H (untiltDepth f i) (f.k i) =
      (Fintype.card (Seeds (untiltDepth f i) 1750 q T) : ℤ) -
        Fintype.card (Seeds (untiltDepth f i - f.k i) 1749 q (T - H)) := by
    have a := seeds_exact (untiltDepth f i) 1750 q T (room1 i)
    have b := seeds_exact (untiltDepth f i - f.k i) 1749 q (T - H) (room2 i)
    unfold localCost_u1750; zify [hT] at a b; linarith only [a, b]
  have rt : q * 34550 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
  have rc : q * 34545 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> dsimp [T, H] at * <;> exact (Nat.le_sub_of_add_le (by linarith)).trans (Nat.le_succ _)
  have low := (linearDimension_bounds wY W 1750 q T 34550 (by decide) srcRoom).1
  have high := (linearDimension_bounds wY (W - f.WF) 1749 q (T - H) 34545 (by decide) cofRoom).2
  have se := source_linear_eq_u1750 W q T srcRoom rt
  have ce := cofactor_linear_eq_u1750 W f.WF q T H hW hT cofRoom rc
  have budget : (linearDimension wY (W - f.WF) 1749 q (T - H) 34545 2 : ℤ) +
      2 * ((∑ i, localCost_u1750 q T H (untiltDepth f i) (f.k i)) +
        (regular f).card * (feeRows 12180 1750 180 34550) * (T + 1750 * H + 1)) <
      (linearDimension wY W 1750 q T 34550 1 : ℤ) := by
    rw [local_cost_grouped_u1750 f T H kcap]
    change (linearDimension 1048575 (W - f.WF) 1749 q (T - H) 34545 2 : ℤ) + _ <
      (linearDimension 1048575 W 1750 q T 34550 1 : ℤ)
    rw [se, ce]; unfold exactMargin_u1750 at posMargin
    dsimp only [T, H, W] at posMargin ⊢; linarith only [posMargin]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have surp : (∑ i, Fintype.card (Seeds (untiltDepth f i) 1750 q T)) +
      (regular f).card * Fintype.card (B6402RegularSystem.Tests 12180 1750 180 34550 (T + 1750 * H)) +
      Fintype.card (TotalSlots wY (W - f.WF) 1749 q (T - H) 34545) <
      Fintype.card (TotalSlots wY W 1750 q T 34550) +
      ∑ i, Fintype.card (Seeds (untiltDepth f i - f.k i) 1749 q (T - H)) := by
    rw [B6402RegularSystem.card_tests 12180 1750 180 34550 _ (by decide) (by decide)]
    apply cardinal_surplus _ _ _ _ _ _ _ low high
    change _ + 2 * (_ - _ + (((regular f).card * (feeRows 12180 1750 180 34550 * (T + 1750 * H + 1)) : ℕ) : ℤ)) < _
    rw [reg_fee_cast]; exact budget
  obtain ⟨Q, E, proper, qcap, exc, upper, wt, ordQ, cap⟩ :=
    untilt_capturing_equation f 1750 34550 T H (by decide) hT le_rfl surp
  have exc' : E.card ≤ 2097152 * (106 * q) := exc.trans (Nat.mul_le_mul_left _ height)
  have upper' : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 2050185500 * q := by
    intro j a
    have h1 := (upper j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1750 height) T)
    rcases hq with rfl | rfl <;> exact h1.trans (by decide)
  have qw : weightedSupportDegree Q wY ≤ 43555612499 :=
    untilt_qw_aux (weightedSupportDegree Q wY) (regular f).card (three f).card (f.WF - (wY - 1)) 1750 43555612499
      (Nat.sub_le_sub_right hi _) n3 wt (by decide)
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨d⟩ := native z hz; intro i hi'
    rw [← d.fitSet]; apply d.forcedFits i; rw [d.orders]; exact (Finset.mem_filter.mp hi').2
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz
    obtain ⟨d⟩ := native z (Finset.mem_sdiff.mp hz).1
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    exact cap z (P z) (Az z) (Finset.mem_sdiff.mp hz).2 (d.message ▸ d.D.hPdeg)
      (by rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan) fit (d.fitSet ▸ d.D.hAz_card) (forced z (Finset.mem_sdiff.mp hz).1)
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (12000 : ℤ) * ((Az z).card - (A : ℤ)) ≤ (38498250 : ℕ) := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    have hg : G_val f.WF f.k (Az z) ≤ (21999 : ℕ) := by have := gap z hzS; omega
    exact untilt_cleaned_deficit 1750 kcap (forced z hzS) wt ordQ hg
  let cost := 4700000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 12000 41550 (2050185500 * q) 43555612499 38498250 (witness_u1750 q)
      (price_u1750 hq) proper qcap upper' qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have room : 2097152 * (106 * q) + cost ≤
        5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q := by
      unfold escapeReserve cost; rcases hq with rfl | rfl <;> decide
    exact (Nat.add_le_add_right exc' _).trans room

end Ticket_u1750

-- =============================================================================
-- Tilted Ticket h11_t: (base, tilt, s, reg, th, J) = (3000, 2500, 2400, 180, -3750, 30262)
-- =============================================================================

section Ticket_tilt

private theorem t_loc_500_2399 : rankKerD 500 2399 = 321433250 ∧ localMoment 500 2399 = 468371352125 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem t_loc_500_2400 : rankKerD 500 2400 = 321558500 ∧ localMoment 500 2400 = 468713618625 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem t_loc_5499_2399 : rankKerD 5499 2399 = 59042277350 ∧ localMoment 5499 2399 = 267394166673600 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem t_loc_5500_2400 : rankKerD 5500 2400 = 59085727350 ∧ localMoment 5500 2400 = 267652543891700 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem t_loc_10498_2399 : rankKerD 10498 2399 = 236548773949 ∧ localMoment 10498 2399 = 1852165298533702 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem t_loc_10500_2400 : rankKerD 10500 2400 = 236731729850 ∧ localMoment 10500 2400 = 1853997358556700 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem t_loc_10678_2399 : rankKerD 10678 2399 = 245177148019 ∧ localMoment 10678 2399 = 1949007332525842 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem t_loc_10680_2400 : rankKerD 10680 2400 = 245365212140 ∧ localMoment 10680 2400 = 1950916355228640 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem t_loc_11747_2399 : rankKerD 11747 2399 = 299623869722 ∧ localMoment 11747 2399 = 2594459821958608 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])
private theorem t_loc_11750_2400 : rankKerD 11750 2400 = 299897136725 ∧ localMoment 11750 2400 = 2597530827847950 :=
  B6411H16Moments.closed_rank_local_receipt _ _ _ _
    (by norm_num [B6411H16Moments.rankKerDNum12, B6411H16Moments.polyTri12, B6411H16Moments.polyRect6])
    (by norm_num [B6411H16Moments.localMomentNum24, B6411H16Moments.polyBasic24, B6411H16Moments.polyHigh24])

noncomputable def tiltWeight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  3539302999 + 5000 * f.WF + 360 * (regular f).card - 7500 * (three f).card

noncomputable def tiltDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  match f.k i with
  | 0 => 500
  | 1 => 5500
  | 2 => if i ∈ regular f then 10680 else 10500
  | _ => 11750

noncomputable def tiltMiss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 180 else 0

private theorem tiltWeight_int_aux (wf nr n3 : ℕ) (hn3 : n3 ≤ 15000) :
    ((3539302999 + 5000 * wf + 360 * nr - 7500 * n3 : ℕ) : ℤ) =
      3539302999 + 5000 * (wf : ℤ) + 360 * (nr : ℤ) - 7500 * (n3 : ℤ) := by
  have pos : 7500 * n3 ≤ 3539302999 + 5000 * wf + 360 * nr := by linarith
  rw [Nat.cast_sub pos]; push_cast; ring

private theorem tiltWeight_int {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (n3 : (three f).card ≤ 15000) :
    (tiltWeight f : ℤ) =
      3539302999 + 5000 * (f.WF : ℤ) + 360 * ((regular f).card : ℤ) - 7500 * (count f.k 3 : ℤ) := by
  have h3 : (three f).card = count f.k 3 := by
    unfold three count; apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold tiltWeight; rw [h3] at n3 ⊢
  exact tiltWeight_int_aux f.WF (regular f).card (count f.k 3) n3

private def localCost_t (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2400 : ℤ) * (T + 1) - q * (localMoment m 2400) -
    ((rankKerD (m - k) 2399 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 2399))

private def groupedLocalCost_t (q T H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * localCost_t q T H 500 0 +
  (n₁ : ℤ) * localCost_t q T H 5500 1 +
  (nₑ : ℤ) * localCost_t q T H 10500 2 +
  (nᵣ : ℤ) * localCost_t q T H 10680 2 +
  (n₃ : ℤ) * localCost_t q T H 11750 3

private def exactMargin_t (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 1500000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 69766332 - q * 1096909089892) -
    (((T : ℤ) + 1) * 1150191366384063100 - q * 23250925213663935096400)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 69726471 - q * 1096091013688) -
    (((T : ℤ) - H + 1) * 1149333552209700271 - q * 23229723612639101224288)) -
  2 * (groupedLocalCost_t q T H n₀ n₁ n₃ nᵣ nₑ +
    nᵣ * (feeRows 10680 2400 180 30262) * (T + 2400 * H + 1))

def encodedMargin_t (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -2226143933102655688757972 + 403543763110140428 * WF + 548490803163962036 * n₀ + 418516481938774736 * n₁ - 719364037549530506 * n₃ + 150960406740 * nₑ
    else
      -2226335738253680850731028 + 403578967935621857 * WF + 548538730729107814 * n₀ + 418552547893412314 * n₁ - 719429386878334572 * n₃ + 360602731320 * nₑ
  else
    if upper = false then
      -4452287864721204622921740 + 807087525951249385 * WF + 1096981605962262770 * n₀ + 837032963598537670 * n₁ - 1438728074619481308 * n₃ + 301920813480 * nₑ
    else
      -4452671475023254946867852 + 807157935602212243 * WF + 1097077461092554326 * n₀ + 837105095507812826 * n₁ - 1438858773277089440 * n₃ + 721205462640 * nₑ

def roomSrc_t (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  -27437698931 + 5000 * WF - 360 * n₀ - 360 * n₁ - 7860 * n₃ - 360 * nₑ

def roomCof_t (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  -27432456056 + 4999 * WF - 360 * n₀ - 360 * n₁ - 7860 * n₃ - 360 * nₑ

def row_Wfl (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  -5487588728946 + 1000000 * WF - 72015 * n₀ - 72015 * n₁ - 1572315 * n₃ - 72015 * nₑ

def row_cor (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  -5516487024718 + 1000000 * WF + 1359185 * n₀ + 1037101 * n₁ - 1782624 * n₃ + 0 * nₑ

attribute [local irreducible] rankKerD localMoment in
private theorem exact_endpoint_t (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (hW : W = 3539302999 + 5000 * WF + 360 * (nᵣ : ℤ) - 7500 * (n₃ : ℤ)) :
    exactMargin_t q W WF ((if upper then 106 else 5) * q) n₀ n₁ n₃ nᵣ nₑ =
      encodedMargin_t q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [exactMargin_t, encodedMargin_t, groupedLocalCost_t, localCost_t, feeRows,
      t_loc_500_2399.1, t_loc_500_2399.2, t_loc_500_2400.1, t_loc_500_2400.2, t_loc_5499_2399.1, t_loc_5499_2399.2, t_loc_5500_2400.1, t_loc_5500_2400.2, t_loc_10498_2399.1, t_loc_10498_2399.2, t_loc_10500_2400.1, t_loc_10500_2400.2, t_loc_10678_2399.1, t_loc_10678_2399.2, t_loc_10680_2400.1, t_loc_10680_2400.2, t_loc_11747_2399.1, t_loc_11747_2399.2, t_loc_11750_2400.1, t_loc_11750_2400.2, part] <;>
    ring

private theorem endpoint_positive_t (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (hp : 0 < q) (lo : 5 * q ≤ H) (hi : H ≤ 106 * q)
    (p : 0 < exactMargin_t q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ)
    (p' : 0 < exactMargin_t q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ) :
    0 < exactMargin_t q W WF H n₀ n₁ n₃ nᵣ nₑ := by
  have eq : (101 * (q : ℤ)) * exactMargin_t q W WF H n₀ n₁ n₃ nᵣ nₑ =
      ((106 * (q : ℤ)) - H) * exactMargin_t q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ +
      ((H : ℤ) - 5 * q) * exactMargin_t q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ := by
    unfold exactMargin_t groupedLocalCost_t localCost_t
    push_cast; ring
  by_contra! n
  have left : 101 * (q : ℤ) * exactMargin_t q W WF H n₀ n₁ n₃ nᵣ nₑ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0 ≤ (H : ℤ) - 5 * q := by omega
  have hip : 0 ≤ 106 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) - 5 * q ∨ 0 < 106 * (q : ℤ) - H by omega) with a | a
  · have a0 := mul_pos a p'; have a1 := mul_nonneg hip p.le; omega
  · have a0 := mul_pos a p; have a1 := mul_nonneg lop p'.le; omega

private theorem row_Wfl_or_cor_of_not_pass {WF n₀ n₁ n₃ nₑ : ℤ}
    (_hWF : 0 ≤ WF) (h0 : 0 ≤ n₀) (h1 : 0 ≤ n₁) (h3 : 0 ≤ n₃) (hE : 0 ≤ nₑ)
    (hfail : ¬(0 ≤ roomSrc_t WF n₀ n₁ n₃ nₑ ∧ 0 ≤ roomCof_t WF n₀ n₁ n₃ nₑ ∧
      (∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin_t qp upper WF n₀ n₁ n₃ nₑ))) :
    row_Wfl WF n₀ n₁ n₃ nₑ ≤ 0 ∨ row_cor WF n₀ n₁ n₃ nₑ ≤ 0 := by
  have step : ∀ {c v : ℤ}, 0 < c → c * v ≤ 0 → v ≤ 0 := fun hc h =>
    le_of_not_gt fun hv => not_lt_of_ge h (mul_pos hc hv)
  by_cases hrm : 0 ≤ roomSrc_t WF n₀ n₁ n₃ nₑ ∧ 0 ≤ roomCof_t WF n₀ n₁ n₃ nₑ
  · right
    have hm : ¬(∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin_t qp upper WF n₀ n₁ n₃ nₑ) :=
      fun h => hfail ⟨hrm.1, hrm.2, h⟩
    push Not at hm
    obtain ⟨qp, hqp, upper, hle⟩ := hm
    rcases hqp with rfl | rfl <;> cases upper <;>
      simp only [encodedMargin_t, ite_true, ite_false, show (2 : ℕ) ≠ 1 by decide,
        show (true = false) ↔ False by decide] at hle
    · apply step (c := 403543763110140428) (by norm_num)
      have hd : 1000000 * (-2226143933102655688757972 + 403543763110140428 * WF + 548490803163962036 * n₀ + 418516481938774736 * n₁ - 719364037549530506 * n₃ + 150960406740 * nₑ) - 403543763110140428 * row_cor WF n₀ n₁ n₃ nₑ =
          308287034915099304 +
          173501105818368820 * n₀ +
          841673484987980772 * n₁ +
          2759620920464323072 * n₃ +
          150960406740000000 * nₑ := by
        unfold row_cor; ring
      have hp : (0 : ℤ) ≤ 308287034915099304 +
          173501105818368820 * n₀ +
          841673484987980772 * n₁ +
          2759620920464323072 * n₃ +
          150960406740000000 * nₑ := by positivity
      linarith only [hle, hd, hp]
    · apply step (c := 403578967935621857) (by norm_num)
      have hd : 1000000 * (-2226335738253680850731028 + 403578967935621857 * WF + 548538730729107814 * n₀ + 418552547893412314 * n₁ - 719429386878334572 * n₃ + 360602731320 * nₑ) - 403578967935621857 * row_cor WF n₀ n₁ n₃ nₑ =
          2401812258889758032061326 +
          251195529620293455 * n₀ +
          396668410950483443 * n₁ +
          167258935405212768 * n₃ +
          360602731320000000 * nₑ := by
        unfold row_cor; ring
      have hp : (0 : ℤ) ≤ 2401812258889758032061326 +
          251195529620293455 * n₀ +
          396668410950483443 * n₁ +
          167258935405212768 * n₃ +
          360602731320000000 * nₑ := by positivity
      linarith only [hle, hd, hp]
    · apply step (c := 807087525951249385) (by norm_num)
      have hd : 1000000 * (-4452287864721204622921740 + 807087525951249385 * WF + 1096981605962262770 * n₀ + 837032963598537670 * n₁ - 1438728074619481308 * n₃ + 301920813480 * nₑ) - 807087525951249385 * row_cor WF n₀ n₁ n₃ nₑ =
          614709651737298430 +
          347002213874648775 * n₀ +
          1683346970981567115 * n₁ +
          5519241838675686240 * n₃ +
          301920813480000000 * nₑ := by
        unfold row_cor; ring
      have hp : (0 : ℤ) ≤ 614709651737298430 +
          347002213874648775 * n₀ +
          1683346970981567115 * n₁ +
          5519241838675686240 * n₃ +
          301920813480000000 * nₑ := by positivity
      linarith only [hle, hd, hp]
    · apply step (c := 807157935602212243) (by norm_num)
      have hd : 1000000 * (-4452671475023254946867852 + 807157935602212243 * WF + 1097077461092554326 * n₀ + 837105095507812826 * n₁ - 1438858773277089440 * n₃ + 721205462640 * nₑ) - 807157935602212243 * row_cor WF n₀ n₁ n₃ nₑ =
          4803624515915097971222474 +
          502391061478498045 * n₀ +
          793336822906572457 * n₁ +
          334517868557465632 * n₃ +
          721205462640000000 * nₑ := by
        unfold row_cor; ring
      have hp : (0 : ℤ) ≤ 4803624515915097971222474 +
          502391061478498045 * n₀ +
          793336822906572457 * n₁ +
          334517868557465632 * n₃ +
          721205462640000000 * nₑ := by positivity
      linarith only [hle, hd, hp]
  · left
    push Not at hrm
    by_cases hs : 0 ≤ roomSrc_t WF n₀ n₁ n₃ nₑ
    · have hc := hrm hs
      apply step (c := 4999) (by norm_num)
      have hd : 1000000 * roomCof_t WF n₀ n₁ n₃ nₑ - 4999 * row_Wfl WF n₀ n₁ n₃ nₑ =
          1054 +
          2985 * n₀ +
          2985 * n₁ +
          2685 * n₃ +
          2985 * nₑ := by
        unfold roomCof_t row_Wfl; ring
      have hp : (0 : ℤ) ≤ 1054 +
          2985 * n₀ +
          2985 * n₁ +
          2685 * n₃ +
          2985 * nₑ := by positivity
      linarith only [hc, hd, hp]
    · push Not at hs
      apply step (c := 5000) (by norm_num)
      have hd : 1000000 * roomSrc_t WF n₀ n₁ n₃ nₑ - 5000 * row_Wfl WF n₀ n₁ n₃ nₑ =
          244713730000 +
          75000 * n₀ +
          75000 * n₁ +
          1575000 * n₃ +
          75000 * nₑ := by
        unfold roomSrc_t row_Wfl; ring
      have hp : (0 : ℤ) ≤ 244713730000 +
          75000 * n₀ +
          75000 * n₁ +
          1575000 * n₃ +
          75000 * nₑ := by positivity
      linarith only [hs, hd, hp]

private def witness_t (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q = 1 then ⟨true,267,6723637085,400,464,432989,3095947772,6723797389,0,0⟩
  else ⟨true,267,6723637085,400,464,432989,3095947772,13447594778,0,0⟩

private theorem price_t {q : ℕ} (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 3000 39862 42022721399 52797599 q (1500254400 * q) (4700000000000000000 * q) (witness_t q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem source_linear_eq_t (W q T : ℕ) (h : 1048575 * 30262 ≤ W) (r : q * 30262 ≤ T + 1) :
    (linearDimension 1048575 W 2400 q T 30262 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 69766332 - q * 1096909089892) -
        (((T : ℤ) + 1) * 1150191366384063100 - q * 23250925213663935096400) := by
  have ss := dimension_eq_moments 1048575 W 2400 q T 30262 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [B6411H16Moments.moments_t_src] at ss
  dsimp only at ss; zify at ss; linear_combination ss

private theorem cofactor_linear_eq_t (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 30257 ≤ W - WF) (r : q * 30257 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 2399 q (T - H) 30257 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 69726471 - q * 1096091013688) -
        (((T : ℤ) - H + 1) * 1149333552209700271 - q * 23229723612639101224288) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 2399 q (T - H) 30257 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [B6411H16Moments.moments_t_cof] at cs
  dsimp only at cs; zify [hW, hT] at cs; linear_combination cs

private theorem local_cost_grouped_t {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost_t q T H (tiltDepth f i) (f.k i)) =
      groupedLocalCost_t q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      localCost_t q T H (tiltDepth f i) (f.k i) =
      (if i ∈ s0 then localCost_t q T H 500 0 else 0) +
      (if i ∈ s1 then localCost_t q T H 5500 1 else 0) +
      (if i ∈ s2e then localCost_t q T H 10500 2 else 0) +
      (if i ∈ s2r then localCost_t q T H 10680 2 else 0) +
      (if i ∈ s3 then localCost_t q T H 11750 3 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    interval_cases hki : f.k i
    · simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), tiltDepth]
    · simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), tiltDepth]
    · by_cases hr : i ∈ regular f
      · simp [s0, s1, s2e, s2r, s3, hki, hr, tiltDepth]
      · simp [s0, s1, s2e, s2r, s3, hki, hr, tiltDepth]
    · simp [s0, s1, s2e, s2r, s3, hki, notreg (by decide), tiltDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold groupedLocalCost_t count
  rw [exceptionalCount_eq_s2e f]

private theorem generic_regular_capture_cleared
    {K' : Type} [Field K'] [CharP K' 2]
    {I' R' : Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
    {w W WF s q T H J : ℕ} (hw : 1 < w) (hs : 1 ≤ s) (hH : H ≤ T)
    (x : I' ↪ K') (y : I' → K'[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (k m b : I' → ℕ) (reg : R' → I') (br : R' → ℕ)
    (R₀ : Finset I') (extra : ℕ)
    (cover : ∀ i ∈ R₀, ∃ r, reg r = i ∧ br r = extra)
    (marks : ∀ i, b i ≠ 0 → ∃ r, reg r = i ∧ br r = b i)
    (fc : KerDIdx w WF 1 → K'[X]) (F : ContactPoly (Polynomial K'))
    (heq : F = ∑ e, cC (fc e) * kerDBasisPoly e.1) (height : mixed q F ≤ H)
    (hirr : Irreducible F) (slope : F.natDegree = 1) (inv : contactDeriv F = 0)
    (fweight : wdeg w F ≤ WF) (hwf : w - 1 ≤ WF)
    (hirrK : Irreducible (liftCRat F)) (total : totalDegree F = 5)
    (quartic : (F.coeff 1).natDegree = 4) (fdeg : ∀ j, (F.coeff j).natDegree ≤ 5)
    (ord : ∀ i, twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i, ∃ a b, a + b = k i ∧ twCoeff (localized (x i) (y i) fc) a b ≠ 0)
    (kreg : ∀ r, k (reg r) = 2) (regF : ∀ r, evalXAt (F.coeff 1) (x (reg r)) ≠ 0)
    (surplus : (∑ i, Fintype.card (Seeds (m i) s q T)) +
        (∑ r, Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T + s * H))) +
        Fintype.card (TotalSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 5)) <
      Fintype.card (TotalSlots w W s q T J) +
        (∑ i, Fintype.card (Seeds (m i - k i) (s - 1) q (T - H)))) :
    ∃ (Q : BiPoly (Polynomial K')) (E : Finset K'), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
      E.card ≤ Fintype.card R' * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
      weightedSupportDegree Q w + 2 * extra * R₀.card ≤ W + s * (WF - (w - 1)) ∧
      (∀ i, resultantOrder (m i) (k i) s ≤ lineOrd Q (x i) (y i) + (if i ∈ R₀ then 2 * extra else 0)) ∧
      ∀ z ∉ E, ∀ (P : K'[X]) (Az : Finset I'), P.natDegree ≤ w → evalContact (evalZContact F z) P = 0 →
        (∀ i, i ∈ Az ↔ P.eval (x i) = (y i).eval z) →
        W < (∑ i, if i ∈ Az then 2 * m i else 2 * b i) →
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  let JB := W / (w - 1)
  have exRows : Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) = 0 := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.sum_empty]
  have exCols : Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim) = 0 := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.sum_empty]
  have hae :
      (∑ i, Fintype.card (Seeds (m i) s q T)) +
        (∑ r, Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T + s * H))) +
        Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
        Fintype.card (TotalSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 5)) <
      Fintype.card (TotalSlots w W s q T J) +
        (∑ i, Fintype.card (Seeds (m i - k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim) := by
    rw [exRows, exCols, add_zero, add_zero]; exact surplus
  obtain ⟨u, v, n, td, pr, re, _⟩ := interpolate hw hs hH (le_refl JB) x y hy k m reg
    (Empty.elim : Empty → I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
    Empty.elim Empty.elim Empty.elim (fun x => x.elim) (fun x => x.elim)
    (fun x => x.elim) (fun x => x.elim) hae
  have deg := B6407MixedTotal.resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
  exact cleared_from_solution hw hs x y reg (Empty.elim : Empty → I')
    R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi => Or.inl (marks i hi))
    fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
    u v n deg pr re Empty.elim (fun x => x.elim) (fun x => x.elim)

private theorem tilt_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 15000)
    (Az : Finset I) (many : A ≤ Az.card) (gapHi : G_val f.WF f.k Az ≤ 21999) :
    tiltWeight f < ∑ i : I, if i ∈ Az then 2 * tiltDepth f i else 2 * tiltMiss f i := by
  have split (i : I) :
      ((if i ∈ Az then 2 * tiltDepth f i else 2 * tiltMiss f i : ℕ) : ℤ) =
        (if i ∈ regular f then (360 : ℤ) else 0) +
        (if i ∈ Az then (6000 : ℤ) + 5000 * B6402ResidualGap.charge (f.k i) -
          (if i ∈ three f then 7500 else 0) else 0) := by
    have hk := kcap i
    have notthr (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    by_cases hA : i ∈ Az
    · by_cases hR : i ∈ regular f
      · have h2 : f.k i = 2 := (Finset.mem_filter.mp hR).2.1
        simp [hA, hR, tiltDepth, B6402ResidualGap.charge, h2, notthr (by omega)]
      · interval_cases hki : f.k i
        · simp [hA, hR, tiltDepth, B6402ResidualGap.charge, hki, notthr (by decide)]
        · simp [hA, hR, tiltDepth, B6402ResidualGap.charge, hki, notthr (by decide)]
        · simp [hA, hR, tiltDepth, B6402ResidualGap.charge, hki, notthr (by decide)]
        · have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
          simp [hA, hR, tiltDepth, B6402ResidualGap.charge, hki, ht]
    · by_cases hR : i ∈ regular f <;> simp [hA, hR, tiltMiss]
  have hsum : ((∑ i : I, if i ∈ Az then 2 * tiltDepth f i else 2 * tiltMiss f i : ℕ) : ℤ) =
      360 * ((regular f).card : ℤ) + 6000 * (Az.card : ℤ) +
        5000 * (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) -
        7500 * ((Az ∩ three f).card : ℤ) := by
    rw [Nat.cast_sum]
    simp only [split, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have h3sub : ((Az ∩ three f).card : ℤ) ≤ ((three f).card : ℤ) :=
    Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6410Band1b.charge_gap f.WF f.k Az).symm
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hW := tiltWeight_int f n3
  have h3eq : (count f.k 3 : ℤ) = ((three f).card : ℤ) := by
    exact_mod_cast (show count f.k 3 = (three f).card by
      unfold three count; apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  rw [h3eq] at hW
  apply Int.ofNat_lt.mp
  rw [hsum, hW]
  push_cast at cg
  have hm : (1482028 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  linarith only [cg, gapHi, hm, h3sub]

private def tiltDepthOf (k : ℕ) (isReg : Bool) : ℕ :=
  if k = 0 then 500 else if k = 1 then 5500 else if k = 2 then (if isReg then 10680 else 10500) else 11750

private theorem tilt_order_at (k : ℕ) (isReg : Bool) (l : ℕ) (hk : k ≤ 3) (hreg : isReg = true → k = 2)
    (eq : resultantOrder (tiltDepthOf k isReg) k 2400 ≤ l + if isReg then 360 else 0) :
    (6000 : ℤ) + 7400 * B6402ResidualGap.charge k - (if k = 3 then 7500 else 0) ≤ l := by
  interval_cases k <;> cases isReg
  all_goals simp [tiltDepthOf, resultantOrder, B6402ResidualGap.charge] at eq hreg ⊢
  all_goals omega

private theorem tilt_cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 15000)
    (wt : weightedSupportDegree Q wY + 360 * (regular f).card ≤ tiltWeight f + 2400 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (tiltDepth f i) (f.k i) 2400 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 360 else 0))
    (gapHi : G_val f.WF f.k Az ≤ 21999) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az.card : ℤ) - A) ≤ 52797599 := by
  have site (i : I) :
      (6000 : ℤ) + 7400 * B6402ResidualGap.charge (f.k i) - (if i ∈ three f then 7500 else 0) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h0 := ordQ i
    have htd : tiltDepth f i = tiltDepthOf (f.k i) (decide (i ∈ regular f)) := by
      unfold tiltDepth tiltDepthOf
      have hk := kcap i
      by_cases hr : i ∈ regular f
      · have h2 : f.k i = 2 := (Finset.mem_filter.mp hr).2.1
        simp [h2, hr]
      · interval_cases hki : f.k i <;> simp [hki, hr]
    have hite : (if i ∈ regular f then 360 else 0) = (if decide (i ∈ regular f) then 360 else 0) := by
      by_cases hr : i ∈ regular f <;> simp [hr]
    rw [htd, hite] at h0
    have h := tilt_order_at (f.k i) (decide (i ∈ regular f))
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (fun hr => (Finset.mem_filter.mp (of_decide_eq_true hr)).2.1) h0
    have h3 : (i ∈ three f) ↔ (f.k i = 3) := by simp [three]
    simpa only [h3] using h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul] at sumL
  have h3sub : ((Az ∩ three f).card : ℤ) ≤ ((three f).card : ℤ) :=
    Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6410Band1b.charge_gap f.WF f.k Az).symm
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hW := tiltWeight_int f n3
  have h3eq : (count f.k 3 : ℤ) = ((three f).card : ℤ) := by
    exact_mod_cast (show count f.k 3 = (three f).card by
      unfold three count; apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  rw [h3eq] at hW
  have wI : (weightedSupportDegree Q wY : ℤ) + 360 * ((regular f).card : ℤ) ≤
      (tiltWeight f : ℤ) + 2400 * ((f.WF : ℤ) - 1048574) := by
    have hsub : ((f.WF - (wY - 1) : ℕ) : ℤ) = (f.WF : ℤ) - 1048574 := by
      rw [hw, Nat.cast_sub (hw ▸ f.lower)]; rfl
    have h := Int.ofNat_le.mpr wt
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, hsub] at h
    exact h
  rw [hW] at wI
  have hA : (A : ℤ) = 1482028 := rfl
  rw [hA]; push_cast at cg sumL ⊢
  linarith only [wI, sumL, cg, gapHi, h3sub]

private theorem tilt_rooms_aux (W wf n0 n1 n3 nr ne : ℕ)
    (part : n0 + n1 + n3 + nr + ne = 2097152)
    (hW : (W : ℤ) = 3539302999 + 5000 * (wf : ℤ) + 360 * (nr : ℤ) - 7500 * (n3 : ℤ))
    (hrmSrc : 0 ≤ roomSrc_t wf n0 n1 n3 ne) (hrmCof : 0 ≤ roomCof_t wf n0 n1 n3 ne) :
    1048575 * 30262 ≤ W ∧ 1048575 * 30257 ≤ W - wf := by
  rw [show 1048575 * 30262 = 31731976650 by decide,
      show 1048575 * 30257 = 31726733775 by decide]
  have hnr : (nr : ℤ) = 2097152 - n0 - n1 - n3 - ne := by omega
  have h1 : (31731976650 : ℤ) ≤ W := by
    unfold roomSrc_t at hrmSrc; linarith only [hW, hnr, hrmSrc]
  have h2 : (31726733775 : ℤ) ≤ (W : ℤ) - wf := by
    unfold roomCof_t at hrmCof; linarith only [hW, hnr, hrmCof]
  have hwf : wf ≤ W := by exact_mod_cast (show (wf : ℤ) ≤ W by linarith only [h2])
  constructor
  · exact_mod_cast h1
  · have h2' : ((31726733775 : ℕ) : ℤ) ≤ ((W - wf : ℕ) : ℤ) := by
      rw [Nat.cast_sub hwf]; exact h2
    exact Int.ofNat_le.mp h2'

private theorem payment_tilt {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 106 * q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 15000)
    (part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 22000)
    (hrmSrc : 0 ≤ roomSrc_t f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f))
    (hrmCof : 0 ≤ roomCof_t f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f))
    (pass : ∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool,
      0 < encodedMargin_t qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q) := by
  let H := mixed q f.F
  let T := 1500000000 * q
  let W := tiltWeight f
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hWint := tiltWeight_int f n3
  have hwY : wY = 1048575 := rfl
  obtain ⟨srcRoom, cofRoom⟩ :=
    tilt_rooms_aux W f.WF (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f)
      part hWint hrmSrc hrmCof
  rw [← hwY] at srcRoom cofRoom
  have hW : f.WF ≤ W := Nat.le_of_lt (Nat.lt_of_sub_pos ((by decide : 0 < wY * 30257).trans_le cofRoom))
  have posMargin : 0 < exactMargin_t q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
    have atEnd (upper : Bool) : 0 < exactMargin_t q W f.WF ((if upper then 106 else 5) * q)
        (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
      rw [exact_endpoint_t q hq upper _ _ _ _ _ _ _ part hWint]
      exact pass q hq upper
    exact endpoint_positive_t q W f.WF H _ _ _ _ _ (by rcases hq with rfl | rfl <;> decide) (mixed_lower f) height (atEnd false) (atEnd true)
  have depth (i : I) : tiltDepth f i ≤ 11750 := by
    have hk := kcap i; interval_cases hki : f.k i <;> simp [tiltDepth, hki] <;> split_ifs <;> decide
  have room1 (i : I) : q * (2400 + 2 * tiltDepth f i) ≤ T + 1 := by
    have hd := depth i; rcases hq with rfl | rfl <;> dsimp [T] <;> linarith
  have room2 (i : I) : q * (2399 + 2 * (tiltDepth f i - f.k i)) ≤ T - H + 1 := by
    have hd := (Nat.sub_le (tiltDepth f i) (f.k i)).trans (depth i)
    rcases hq with rfl | rfl <;> dsimp [T, H] at * <;> exact (Nat.le_sub_of_add_le (by linarith)).trans (Nat.le_succ _)
  have local_eq (i : I) : localCost_t q T H (tiltDepth f i) (f.k i) =
      (Fintype.card (Seeds (tiltDepth f i) 2400 q T) : ℤ) -
        Fintype.card (Seeds (tiltDepth f i - f.k i) 2399 q (T - H)) := by
    have a := seeds_exact (tiltDepth f i) 2400 q T (room1 i)
    have b := seeds_exact (tiltDepth f i - f.k i) 2399 q (T - H) (room2 i)
    unfold localCost_t; zify [hT] at a b; linarith only [a, b]
  have rt : q * 30262 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
  have rc : q * 30257 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> dsimp [T, H] at * <;> exact (Nat.le_sub_of_add_le (by linarith)).trans (Nat.le_succ _)
  have low := (linearDimension_bounds wY W 2400 q T 30262 (by decide) srcRoom).1
  have high := (linearDimension_bounds wY (W - f.WF) 2399 q (T - H) 30257 (by decide) cofRoom).2
  have se := source_linear_eq_t W q T srcRoom rt
  have ce := cofactor_linear_eq_t W f.WF q T H hW hT cofRoom rc
  have budget : (linearDimension wY (W - f.WF) 2399 q (T - H) 30257 2 : ℤ) +
      2 * ((∑ i, localCost_t q T H (tiltDepth f i) (f.k i)) +
        (regular f).card * (feeRows 10680 2400 180 30262) * (T + 2400 * H + 1)) <
      (linearDimension wY W 2400 q T 30262 1 : ℤ) := by
    rw [local_cost_grouped_t f T H kcap]
    change (linearDimension 1048575 (W - f.WF) 2399 q (T - H) 30257 2 : ℤ) + _ <
      (linearDimension 1048575 W 2400 q T 30262 1 : ℤ)
    rw [se, ce]; unfold exactMargin_t at posMargin
    dsimp only [T, H, W] at posMargin ⊢; linarith only [posMargin]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have surp : (∑ i, Fintype.card (Seeds (tiltDepth f i) 2400 q T)) +
      (regular f).card * Fintype.card (B6402RegularSystem.Tests 10680 2400 180 30262 (T + 2400 * H)) +
      Fintype.card (TotalSlots wY (W - f.WF) 2399 q (T - H) 30257) <
      Fintype.card (TotalSlots wY W 2400 q T 30262) +
      ∑ i, Fintype.card (Seeds (tiltDepth f i - f.k i) 2399 q (T - H)) := by
    rw [B6402RegularSystem.card_tests 10680 2400 180 30262 _ (by decide) (by decide)]
    apply cardinal_surplus _ _ _ _ _ _ _ low high
    change _ + 2 * (_ - _ + (((regular f).card * (feeRows 10680 2400 180 30262 * (T + 2400 * H + 1)) : ℕ) : ℤ)) < _
    rw [reg_fee_cast]; exact budget
  let y := linePow u₀ u₁ q
  let R := Fin (regular f).card
  obtain ⟨reg, mem, onto⟩ := regular_enum (regular f)
  have facts (r : R) : f.k (reg r) = 2 ∧ evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain (reg r)) ≠ 0 ∧
      tiltDepth f (reg r) = 10680 := by
    have fibre := (Finset.mem_filter.mp (mem r)).2
    exact ⟨fibre.1, fibre.2, by simp only [tiltDepth, fibre.1, ite_eq_left (mem r)]⟩
  have num :
      (∑ i, Fintype.card (Seeds (tiltDepth f i) 2400 q T)) +
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (tiltDepth f (reg r)) 2400 180 30262 (T + 2400 * H))) +
        Fintype.card (TotalSlots wY (W - wdeg wY f.F) (2400 - 1) q (T - mixed q f.F) (30262 - 5)) <
      Fintype.card (TotalSlots wY W 2400 q T 30262) +
        (∑ i, Fintype.card (Seeds (tiltDepth f i - f.k i) (2400 - 1) q (T - H))) := by
    have tc := tests_const (fun r : R => tiltDepth f (reg r)) 10680 2400 180 30262 (T + 2400 * H) (fun r => (facts r).2.2)
    have htot (a b : ℕ) (h : a = b) :
        Fintype.card (TotalSlots wY (W - a) (2400 - 1) q (T - mixed q f.F) (30262 - 5)) =
        Fintype.card (TotalSlots wY (W - b) (2400 - 1) q (T - mixed q f.F) (30262 - 5)) := by subst h; rfl
    rw [tc, show Fintype.card R = (regular f).card from Fintype.card_fin _, htot _ _ f.fw]; exact surp
  have cover (i : I) (h : i ∈ regular f) : ∃ r : R, reg r = i ∧ 180 = 180 := by
    obtain ⟨r, hr⟩ := onto i h; exact ⟨r, hr, rfl⟩
  have marks (i : I) (h : tiltMiss f i ≠ 0) : ∃ r : R, reg r = i ∧ 180 = tiltMiss f i := by
    by_cases hr : i ∈ regular f
    · obtain ⟨r, hr'⟩ := onto i hr; exact ⟨r, hr', by simp only [tiltMiss, ite_eq_left hr]⟩
    · exact (h (by simp only [tiltMiss, ite_eq_right hr])).elim
  obtain ⟨Q, E, proper, qcap, ec, upper, wt, ordQ, cap⟩ := generic_regular_capture_cleared
    (w := wY) (W := W) (WF := f.WF) (s := 2400) (q := q) (T := T) (H := H) (J := 30262)
    (by decide) (by decide) hT BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    f.k (tiltDepth f) (tiltMiss f) reg (fun _ => 180) (regular f) 180 cover marks
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have rcard : (regular f).card ≤ 2097152 := (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  rw [show Fintype.card R = (regular f).card from Fintype.card_fin _] at ec
  have exc' : E.card ≤ 2097152 * (106 * q) := (ec.trans (Nat.mul_le_mul_right H rcard)).trans (Nat.mul_le_mul_left _ height)
  have upper' : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 1500254400 * q := by
    intro j a
    have h1 := (upper j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2400 height) T)
    rcases hq with rfl | rfl <;> exact h1.trans (by decide)
  have wt' : weightedSupportDegree Q wY + 360 * (regular f).card ≤ tiltWeight f + 2400 * (f.WF - (wY - 1)) := by
    simpa only [show 2 * 180 = 360 by decide] using wt
  have ordQ' (i : I) : resultantOrder (tiltDepth f i) (f.k i) 2400 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 360 else 0) := by
    simpa only [show 2 * 180 = 360 by decide] using ordQ i
  have qw : weightedSupportDegree Q wY ≤ 42022721399 := by
    have hw : (wY - 1 : ℕ) = 1048574 := by decide
    have hsub : ((f.WF - (wY - 1) : ℕ) : ℤ) = (f.WF : ℤ) - 1048574 := by
      rw [hw, Nat.cast_sub (hw ▸ f.lower)]; rfl
    have h1 := Int.ofNat_le.mpr wt'
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, hsub, hWint] at h1
    have hhi : (f.WF : ℤ) ≤ 5540540 := by exact_mod_cast hi
    have h3z : (0 : ℤ) ≤ count f.k 3 := by positivity
    have hle : (weightedSupportDegree Q wY : ℤ) ≤ 42022721399 := by linarith only [h1, hhi, h3z]
    exact_mod_cast hle
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz
    have hzS := (Finset.mem_sdiff.mp hz).1
    obtain ⟨d⟩ := native z hzS
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    have hg : G_val f.WF f.k (Az z) ≤ 21999 := by have := gap z hzS; omega
    exact cap z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) (d.message ▸ d.D.hPdeg)
      (by rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan) fit
      (tilt_load f kcap n3 (Az z) (d.fitSet ▸ d.D.hAz_card) hg)
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (3000 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 52797599 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    have hg : G_val f.WF f.k (Az z) ≤ 21999 := by have := gap z hzS; omega
    exact tilt_cleaned_deficit kcap n3 wt' ordQ' hg
  let cost := 4700000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 3000 39862 (1500254400 * q) 42022721399 52797599 (witness_t q)
      (price_t hq) proper qcap upper' qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have room : 2097152 * (106 * q) + cost ≤
        5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q := by
      unfold escapeReserve cost; rcases hq with rfl | rfl <;> decide
    exact (Nat.add_le_add_right exc' _).trans room

end Ticket_tilt

-- =============================================================================
-- Combined 4-Ticket Disjunction & Conservative Failure API
-- =============================================================================

/-- Disjunction of the 4 total-degree tickets: tilted `h11_t` plus 3 untilt tickets
(`s = 2520, 2150, 1750`), all P64-certified under `4.90e18 * q`. -/
def EncodedPass (WF n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  (0 ≤ roomSrc_t WF n₀ n₁ n₃ nₑ ∧ 0 ≤ roomCof_t WF n₀ n₁ n₃ nₑ ∧
    ∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin_t qp upper WF n₀ n₁ n₃ nₑ) ∨
  (∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin_u2520 qp upper WF n₀ n₁ n₃ nₑ) ∨
  (∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin_u2150 qp upper WF n₀ n₁ n₃ nₑ) ∨
  (∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin_u1750 qp upper WF n₀ n₁ n₃ nₑ)

/-- Conservative failure rows implied whenever all 4 tickets fail on nonnegative integer counts. -/
theorem conservative_of_not_encodedPass {WF n₀ n₁ n₃ nₑ : ℤ}
    (hWF : 0 ≤ WF) (h0 : 0 ≤ n₀) (h1 : 0 ≤ n₁) (h3 : 0 ≤ n₃) (hE : 0 ≤ nₑ)
    (hfail : ¬EncodedPass WF n₀ n₁ n₃ nₑ) :
    (row_Wfl WF n₀ n₁ n₃ nₑ ≤ 0 ∨ row_cor WF n₀ n₁ n₃ nₑ ≤ 0) ∧
    row_u2520 WF n₀ n₁ n₃ nₑ ≤ 0 ∧
    row_u2150 WF n₀ n₁ n₃ nₑ ≤ 0 ∧
    row_u1750 WF n₀ n₁ n₃ nₑ ≤ 0 := by
  unfold EncodedPass at hfail
  push Not at hfail
  obtain ⟨ht, h2520, h2150, h1750⟩ := hfail
  refine ⟨row_Wfl_or_cor_of_not_pass hWF h0 h1 h3 hE ?_,
    row_u2520_le_of_not_pos hWF h0 h1 h3 hE ?_,
    row_u2150_le_of_not_pos hWF h0 h1 h3 hE ?_,
    row_u1750_le_of_not_pos hWF h0 h1 h3 hE ?_⟩
  · intro ⟨a, b, c⟩; obtain ⟨qp, hqp, upper, hle⟩ := ht a b; exact (not_lt.mpr hle) (c qp hqp upper)
  · intro h; obtain ⟨qp, hqp, upper, hle⟩ := h2520; exact (not_lt.mpr hle) (h qp hqp upper)
  · intro h; obtain ⟨qp, hqp, upper, hle⟩ := h2150; exact (not_lt.mpr hle) (h qp hqp upper)
  · intro h; obtain ⟨qp, hqp, upper, hle⟩ := h1750; exact (not_lt.mpr hle) (h qp hqp upper)

/-- Either one of the 4 total-degree tickets pays the entire native family under the
denominator-reserved budget, or `¬EncodedPass` holds at the native counts. -/
theorem either_payment_or_not_encodedPass {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (plane : f.WF - 5242874 + 2 * (count f.k 0 + count f.k 1) < 433453)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 22000)
    (z : K) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q) ∨
      ¬EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (nativeExceptional d.D) := by
  by_cases hpass : EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (nativeExceptional d.D)
  · left
    have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
    have hi : f.WF ≤ 5540540 := d.weight ▸ low.degreeHi
    have hht : mixed q f.F ≤ 106 * q := window.height.le.trans (by omega)
    obtain ⟨a, b, _, e⟩ := same_counts d cap
    have n3 : (three f).card ≤ 15000 := by
      have h3 : (three f).card = count f.k 3 := by
        unfold three count; apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h3, ← e]; exact low.n3Cap
    have part := model_partition d cap
    have hlowCharge : exceptionalCount f + 3 * count f.k 3 ≤ 45000 := by
      have hc := window.charge
      unfold B6407LabelAlphabet.charge at hc
      have hexc : (B6407LabelAlphabet.exceptions f).card = exceptionalCount f := by
        rw [← exceptionalCount_eq_s2e f]
        apply congrArg Finset.card; ext i
        simp only [B6407LabelAlphabet.exceptions, regular, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h2, hx⟩; exact ⟨h2, fun hr => hr.2 hx⟩
        · rintro ⟨h2, hnr⟩; exact ⟨h2, by_contra fun hnx => hnr ⟨h2, hnx⟩⟩
      have hf3 : (B6407LabelAlphabet.forced f).card = count f.k 3 := by
        unfold B6407LabelAlphabet.forced count; apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    obtain ⟨srcRoom, cofRoom⟩ := untilt_rooms f hi plane hlowCharge part
    rw [d.weight, a, b, e, ← exceptional_eq_native d] at hpass
    rcases hpass with ⟨hs, hc, ht⟩ | h2520 | h2150 | h1750
    · exact payment_tilt hq f hht cap hi n3 part S P Az native gap hs hc ht
    · exact payment_u2520 hq f hht cap hi n3 part srcRoom cofRoom S P Az native gap h2520
    · exact payment_u2150 hq f hht cap hi n3 part srcRoom cofRoom S P Az native gap h2150
    · exact payment_u1750 hq f hht cap hi n3 part srcRoom cofRoom S P Az native gap h1750
  · exact Or.inr hpass

end ProximityPrize.SubmissionBinaryLower.B6410H16Total
