import ProximityPrize.SubmissionLower.Jet4_Step1Cut
import ProximityPrize.SubmissionLower.Jet4_Step2Descent
import ProximityPrize.SubmissionLower.Jet4_Case2C
import ProximityPrize.SubmissionLower.Jet4_Step3BLower
import ProximityPrize.SubmissionLower.Z6969Pack0838
import ProximityPrize.SubmissionLower.Z6970ExpandedGateBox

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Step 3 Descent, Weighted Homogenization, & Final `69.77` Low-Window Bound (`Jet4_Step3Descent`)

Module Group 4, File 3 (`Koala6978.Jet4.Descent`).

Provides the complete `69.77` (`A = 179,662`, `h_low = 2,370`, `D = 133,441`, `N₄ = 17,401,225,886,581`)
3-cut descent and global `Subcase 2c` pool assembly:
1. **Section 1 (`Messages6977` & `PR714_77` + Modular Remainder `W_max = 919`):**
   - `Messages6977 w Γ s` (`agreement = 179,662`, `degree ≤ 133,441`) with 1-line monotonicity
     `Messages6977.to6978` reusing all 13 verified `Jet4_*` modules verbatim.
   - Unmodified PR #714 rank at `69.77`: `pr714_sourceRank_77_ge` (`833,042,706,201,428,500`),
     `pr714LayerNeed77 = 17,401,225,886,581`, and `O(1680)` modular-remainder certificate proving
     `∑ m ∈ jetColumns, (2 * jetWeight m) / 920 < 17,401,225,886,581` (`W_max = 919`).
2. **Section 2 (`WeightedHomogSymbolic`):**
   - Finite-intersection Hochster–Huneke theorem `symbolic_power_iInf_subset_power`:
     `⋂_{i ∈ S} P_i^{(h r)} ⊆ (⋂_{i ∈ S} P_i)^r` over ANY field `k` of characteristic `p` (via
     `frobeniusIdeal_iInf` and `Jet4_SymbolicPower.frobCoord`).
   - Weighted homogenization via `wHomogMap : MvPolynomial (Fin 5) k →+* Polynomial (MvPolynomial (Fin 4) k)`
     for weight `w = 2b + 9j + 26t` (`wt5 = ![2, 11, 20, 55, 1]`), yielding the 2-line squaring
     bound `Q ∈ ⋂_i P_i^{(m)} \ {0} → m * W ≤ 2 * wDeg4 Q`.
-/

namespace Koala6978.Jet4.Descent

/-! ## Section 1: `Messages6977`, `PR714_77`, & `O(1680)` Modular-Remainder `W_max = 919` -/

section Messages6977Sec

noncomputable section

open Polynomial Finset ProximityPrize.Benchmark
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox Contact extend embed OrderAt atJet)
open K1_13_5 (NodeCapacity)
open Koala6978.Jet4 (Messages6978)
open scoped BigOperators

abbrev agreement6977 : ℕ := 179613
abbrev bankDegree6977 : ℕ := 133440
abbrev errors6977 : ℕ := 82531
abbrev incidenceGap6977 : ℕ := 46173

abbrev pr714Cutoff77 : ℕ := 3000 * agreement6977 - 1
abbrev pr714Width77 : ℕ := agreement6977 - bankDegree6977 + 3
abbrev pr714LayerNeed77 : ℕ := 16702325252016
abbrev pr714SourceRank77 : ℕ := ExpandedWidePrimary6970.sourceRank agreement6977 bankDegree6977

/-- Message family hypothesis for Operation Mog-6977 (`A = 179,662`, `h_low = 2,370`, `D = 133,441`). -/
structure Messages6977 (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6977
  hits : ∀ γ ∈ Γ, ∃ T : Finset I, agreement6977 ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (node i) = w i

/-- Exact 1-line monotonicity lift `Messages6977 → Messages6978`, reusing all 13 `Jet4_*` modules verbatim. -/
theorem Messages6977.to6978 {w Γ s} (h : Messages6977 w Γ s) : Messages6978 w Γ s where
  distinct := h.distinct
  degree γ hγ := (h.degree γ hγ).trans (by decide : bankDegree6977 ≤ 133440)
  hits γ hγ := by
    obtain ⟨T, hT, hval⟩ := h.hits γ hγ
    exact ⟨T, (by decide : 179613 ≤ agreement6977).trans hT, hval⟩

theorem Messages6977.mono {w Γ Δ s} (h : Messages6977 w Γ s) (hsub : Δ ⊆ Γ) :
    Messages6977 w Δ s where
  distinct := h.distinct.mono hsub
  degree γ hγ := h.degree γ (hsub hγ)
  hits γ hγ := h.hits γ (hsub hγ)

private theorem agree_pair_le_77 {w Γ s} (h : Messages6977 w Γ s)
    {γ η : K} (hγ : γ ∈ Γ) (hη : η ∈ Γ) (hne : γ ≠ η)
    (sites : Finset I)
    (hγval : ∀ i ∈ sites, (s γ).eval (node i) = w i)
    (hηval : ∀ i ∈ sites, (s η).eval (node i) = w i) :
    sites.card ≤ bankDegree6977 := by
  classical
  let diff := s γ - s η
  have hdiff : diff ≠ 0 := sub_ne_zero.mpr (fun heq => hne (h.distinct hγ hη heq))
  have hdeg : diff.natDegree ≤ bankDegree6977 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (h.degree γ hγ) (h.degree η hη))
  have hroots : (sites.image node).card ≤ diff.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (Polynomial.mem_roots hdiff).mpr (by simp [diff, hγval i hi, hηval i hi])
  rw [Finset.card_image_of_injective _ IRSProfile.domain.injective] at hroots
  exact hroots.trans hdeg

/-- Sharp `69.77` Johnson / second-moment incidence bound:
    `46173 * Γ.card ≤ 82531 * d + 46173`. -/
theorem nodeCapacity_count_77 {w Γ s d} (h : Messages6977 w Γ s)
    (hc : NodeCapacity w Γ s d) :
    incidenceGap6977 * Γ.card ≤ errors6977 * d + incidenceGap6977 := by
  classical
  by_cases hsmall : Γ.card ≤ 1
  · have : incidenceGap6977 * Γ.card ≤ incidenceGap6977 := by
      simpa using Nat.mul_le_mul_left incidenceGap6977 hsmall
    omega
  obtain ⟨persistent, hp, hd⟩ := hc
  obtain ⟨γ, hγ, η, hη, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Γ.card)
  have hpN := agree_pair_le_77 h hγ hη hne persistent
    (fun i hi => hp i hi γ hγ) (fun i hi => hp i hi η hη)
  let U : Finset I := Finset.univ \ persistent
  let hits (γ : K) : Finset I := Finset.univ.filter fun i => (s γ).eval (node i) = w i
  let supports (γ : K) : Finset U := (hits γ \ persistent).subtype (· ∈ U)
  let a : ℕ := agreement6977 - persistent.card
  let b : ℕ := bankDegree6977 - persistent.card
  have hU : Fintype.card U = 262144 - persistent.card := by
    rw [Fintype.card_coe]
    change (Finset.univ \ persistent).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ persistent), Finset.card_univ]
    change Fintype.card (Fin (2 ^ 18)) - persistent.card = _
    rw [Fintype.card_fin]
    rfl
  have hsubcard (T : Finset I) : ((T \ persistent).subtype (· ∈ U)).card =
      (T \ persistent).card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem]
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
  have hpSub : ∀ γ ∈ Γ, persistent ⊆ hits γ := fun γ hγ i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i hi γ hγ⟩
  have hsize : ∀ γ ∈ Γ, a ≤ (supports γ).card := by
    intro γ hγ
    obtain ⟨T, hT, hval⟩ := h.hits γ hγ
    have hTsub : T ⊆ hits γ := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval i hi⟩
    calc a ≤ (hits γ).card - persistent.card :=
          Nat.sub_le_sub_right (hT.trans (Finset.card_le_card hTsub)) _
      _ = (supports γ).card := by
          dsimp only [supports]
          rw [hsubcard, Finset.card_sdiff_of_subset (hpSub γ hγ)]
  have hpair : ∀ γ ∈ Γ, ∀ η ∈ Γ, γ ≠ η → (supports γ ∩ supports η).card ≤ b := by
    intro γ hγ η hη hne
    have heq : supports γ ∩ supports η = ((hits γ ∩ hits η) \ persistent).subtype (· ∈ U) := by
      ext i
      simp only [supports, Finset.mem_inter, Finset.mem_subtype, Finset.mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩⟩
    have hsub : persistent ⊆ hits γ ∩ hits η := fun _ hi =>
      Finset.mem_inter.mpr ⟨hpSub γ hγ hi, hpSub η hη hi⟩
    rw [heq, hsubcard, Finset.card_sdiff_of_subset hsub]
    apply Nat.sub_le_sub_right
    exact agree_pair_le_77 h hγ hη hne _
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2)
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2)
  have hcap : ∀ u : U, (Γ.filter fun γ => u ∈ supports γ).card ≤ d := by
    intro u
    have hnot : u.1 ∉ persistent := (Finset.mem_sdiff.mp u.2).2
    refine (Finset.card_le_card ?_).trans (hd u.1 hnot)
    intro γ hγ
    obtain ⟨hγΓ, hu⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr
      ⟨hγΓ, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hu)).1).2⟩
  have hincNat : Γ.card * a ≤ Fintype.card U * d := by
    calc Γ.card * a = ∑ _ ∈ Γ, a := by simp
      _ ≤ ∑ γ ∈ Γ, (supports γ).card := Finset.sum_le_sum hsize
      _ = ∑ γ ∈ Γ, ∑ u : U, if u ∈ supports γ then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_boole]; congr 1; ext u; simp
      _ = ∑ u : U, ∑ γ ∈ Γ, if u ∈ supports γ then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ u : U, (Γ.filter fun γ => u ∈ supports γ).card := by simp
      _ ≤ ∑ _ : U, d := Finset.sum_le_sum fun u _ => hcap u
      _ = Fintype.card U * d := by simp
  let l : ℤ := Γ.card
  let x : ℤ := a
  have hb : (b : ℤ) = x - 46173 := by
    dsimp [b, x, a]
    push_cast [Nat.cast_sub hpN, Nat.cast_sub (hpN.trans (by decide : 133440 ≤ 179613))]
    ring
  have hu : (Fintype.card U : ℤ) = x + 82531 := by
    rw [hU]
    dsimp [x, a]
    push_cast [Nat.cast_sub (hpN.trans (by decide : 133440 ≤ 262144)),
      Nat.cast_sub (hpN.trans (by decide : 133440 ≤ 179613))]
    ring
  have hinc' : l * x ≤ (x + 82531) * (d : ℤ) := by
    rw [← hu]; dsimp only [l, x]; exact_mod_cast hincNat
  have hinc : (l - (d : ℤ)) * x ≤ 82531 * d := by nlinarith only [hinc']
  by_contra! hbadNat
  have hbad : 82531 * (d : ℤ) < (l - 1) * 46173 := by
    have hc : 82531 * (d : ℤ) + 46173 < 46173 * l := by dsimp only [l]; exact_mod_cast hbadNat
    linarith only [hc]
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  have hl0 : (0 : ℤ) < l := by dsimp [l]; exact_mod_cast (show 0 < Γ.card by omega)
  have hk : 0 < l - (d : ℤ) := by linarith only [hbad, hd0]
  have hcoef : 36358 * (d : ℤ) < (l - (d : ℤ)) * 46173 := by linarith only [hbad]
  have hden : 0 < 82531 * 46173 - 36358 * x := by
    have hle := mul_le_mul_of_nonneg_left hinc (by decide : (0 : ℤ) ≤ 36358)
    have hlt := mul_lt_mul_of_pos_right hcoef (by decide : (0 : ℤ) < 82531)
    have hpos : 0 < (l - (d : ℤ)) * (82531 * 46173 - 36358 * x) := by nlinarith only [hle, hlt]
    exact pos_of_mul_pos_right hpos hk.le
  have hdenNat : Fintype.card U * b < a * a := by
    have hi : (Fintype.card U : ℤ) * (b : ℤ) < x * x := by rw [hu, hb]; nlinarith only [hden]
    dsimp only [x] at hi; exact_mod_cast hi
  have hba : b ≤ a := Nat.sub_le_sub_right (by decide : 133440 ≤ 179613) _
  have hj := Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le Γ supports a b hsize hpair
  have hjInt : l * ((a * a - Fintype.card U * b : ℕ) : ℤ) ≤
      (Fintype.card U : ℤ) * ((a - b : ℕ) : ℤ) := by dsimp only [l]; exact_mod_cast hj
  push_cast [Nat.cast_sub hba, Nat.cast_sub hdenNat.le] at hjInt
  rw [hu, hb] at hjInt
  have hj' : (l - 1) * 82531 * 46173 ≤ (36358 * l + 46173) * x := by nlinarith only [hjInt]
  have hle := mul_le_mul_of_nonneg_left hj' hk.le
  have hle' := mul_le_mul_of_nonneg_left hinc (show 0 ≤ 36358 * l + 46173 by linarith only [hl0])
  have hpos := mul_lt_mul_of_pos_left hbad (show 0 < 82531 * l by linarith only [hl0])
  nlinarith only [hle, hle', hpos]

/-! ### PR #714 Unmodified Bank at `69.77` (`A = 179,662`, `D = 133,441`, `N₄ = 17,401,225,886,581`) -/

def PR714TrueWeight77 (P : Row 4) (T : ℕ) : Prop :=
  ExpandedPrimary6970.TrueWeightLE bankDegree6977 P T

def PR714RequiredOrder77 (T : ℕ) : ℕ :=
  (pr714Cutoff77 - T) / pr714Width77 + 1

def PR714BankRow77 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) ExpandedPrimary6970.primaryBox ∧ PR714TrueWeight77 P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P

def PR714PrimaryRank77 (w : I → K) : Prop :=
  ∃ e : Fin pr714SourceRank77 → Row 4, LinearIndependent Geom e ∧
    ∀ i, PR714BankRow77 w pr714Cutoff77 (e i)

theorem pr714_primary_rank_77 (w : I → K) : PR714PrimaryRank77 w :=
  ExpandedWidePrimary6970.primary_family agreement6977 bankDegree6977
    (by decide) (by decide) (by decide) w le_rfl

theorem pr714_sourceRank_77_ge : 771246570837063074 ≤ pr714SourceRank77 := by
  have hr : (∑ i : ExpandedTaper6970.BlockIndex, ExpandedTaper6970.debit i) ≤ 358677469259814 :=
    ExpandedTaper6970.rank_budget_of_certificates
      ExpandedPlateauSum6970.certified_plateau ExpandedTaper6970.exact_remainder_le
  let R := ExpandedWidePrimary6970.rankCharge
  have hR : R ≤ 358677469259814 := by simpa only [R, ExpandedWidePrimary6970.rankCharge_eq] using hr
  change 771246570837063074 ≤
    (3000 * 179613 * 427286700047 + 528262870825850 - 133440 * 1015009542543574) - 262144 * R
  omega

theorem pr714_ceil_gt_77 : pr714Width77 * (pr714LayerNeed77 - 1) < pr714SourceRank77 := by
  have h := pr714_sourceRank_77_ge
  change 46176 * (16702325252016 - 1) < pr714SourceRank77
  omega

/-- Exact `w = 2b + 10j + 28t` linear weight on `JetExp = Fin 4 →₀ ℕ`. -/
def jetWeight (m : K1_13_2_2.JetExp) : ℕ :=
  2 * m.weight K1_13_2_2.gradeWeight + 10 * m.weight K1_13_2_2.oldWeight + 28 * m 3

end
end Messages6977Sec

/-! ### `O(1680)` Modular-Remainder Certificate for `W_max = 986` (`W = 988 = 4 * 247`) -/

section ModularWeightCert77

open Finset
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open ExpandedColumns6970 (jetColumns jetExponents sumGrade sumOld)
open scoped BigOperators

/-- Upper bound `bMax u` on total degree `b` for a given `u = m 1 + m 2 + m 3 ≤ 1679`. -/
def bMax77 (u : ℕ) : ℕ := min 4024 (max 3513 ((131312 - 25 * u) / 26))

private def s1Z (n : ℕ) : ℤ := (n : ℤ) * ((n : ℤ) - 1) / 2
private def s2Z (n : ℕ) : ℤ := ((n : ℤ) - 1) * (n : ℤ) * (2 * (n : ℤ) - 1) / 6

private theorem two_dvd_mul_pred_int (n : ℤ) : (2 : ℤ) ∣ n * (n - 1) := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (n - 1), by rw [hk]; ring⟩
  · exact ⟨n * k, by rw [hk]; ring⟩

private theorem six_dvd_tri_sq_int (n : ℤ) : (6 : ℤ) ∣ (n - 1) * n * (2 * n - 1) := by
  have h2 : (2 : ℤ) ∣ (n - 1) * n * (2 * n - 1) := by
    obtain ⟨k, hk⟩ := two_dvd_mul_pred_int n
    refine ⟨k * (2 * n - 1), ?_⟩
    calc (n - 1) * n * (2 * n - 1) = (n * (n - 1)) * (2 * n - 1) := by ring
      _ = (2 * k) * (2 * n - 1) := by rw [hk]
      _ = 2 * (k * (2 * n - 1)) := by ring
  have h3 : (3 : ℤ) ∣ (n - 1) * n * (2 * n - 1) := by
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    have hq : n = 3 * (n / 3) + n % 3 := (Int.mul_ediv_add_emod n 3).symm
    rcases hmod with h | h | h
    · refine ⟨(n - 1) * (n / 3) * (2 * n - 1), ?_⟩; rw [h, add_zero] at hq
      calc (n - 1) * n * (2 * n - 1) = (n - 1) * (3 * (n / 3)) * (2 * n - 1) := by rw [← hq]
        _ = 3 * ((n - 1) * (n / 3) * (2 * n - 1)) := by ring
    · refine ⟨(n / 3) * n * (2 * n - 1), ?_⟩
      have h1 : n - 1 = 3 * (n / 3) := by omega
      rw [h1]; ring
    · refine ⟨(n - 1) * n * (2 * (n / 3) + 1), ?_⟩
      have h1 : 2 * n - 1 = 3 * (2 * (n / 3) + 1) := by omega
      rw [h1]; ring
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  exact ⟨2 * b - a, by linarith only [ha, hb]⟩

private theorem s1Z_eq (n : ℕ) : s1Z n = ∑ t ∈ Finset.range n, (t : ℤ) := by
  induction n with
  | zero => simp [s1Z]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold s1Z
    push_cast
    obtain ⟨qa, hqa⟩ := two_dvd_mul_pred_int (n : ℤ)
    obtain ⟨qb, hqb⟩ := two_dvd_mul_pred_int ((n : ℤ) + 1)
    have hmul : ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) = (n : ℤ) * ((n : ℤ) - 1) + 2 * (n : ℤ) := by ring
    rw [hqa, hqb] at hmul ⊢
    rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    linarith only [hmul]

private theorem s2Z_eq (n : ℕ) : s2Z n = ∑ t ∈ Finset.range n, ((t : ℤ) ^ 2) := by
  induction n with
  | zero => simp [s2Z]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold s2Z
    push_cast
    obtain ⟨qa, hqa⟩ := six_dvd_tri_sq_int (n : ℤ)
    obtain ⟨qb, hqb⟩ := six_dvd_tri_sq_int ((n : ℤ) + 1)
    have hmul : ((n : ℤ) + 1 - 1) * ((n : ℤ) + 1) * (2 * ((n : ℤ) + 1) - 1) =
        ((n : ℤ) - 1) * (n : ℤ) * (2 * (n : ℤ) - 1) + 6 * (n : ℤ) ^ 2 := by ring
    rw [hqa, hqb] at hmul ⊢
    rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    linarith only [hmul]

/-- Fiber of `jetColumns` indexed by `(u, t, j, b_off)` where `u = m 1 + m 2 + m 3`, `t = m 3`,
    `j = m 1 + 2*m 2 + 3*m 3`, and `b = u + b_off ≤ bMax77 u`. -/
@[irreducible] private noncomputable def fiber3 (u : ℕ) : Finset (ℕ × ℕ) :=
  let hi := min (min 500 u) ((1679 - u) / 2)
  (Finset.range (hi + 1)).biUnion fun t =>
    (Finset.Icc (u + 2 * t) (min 1679 (2 * u + t))).image fun j => (t, j)

@[irreducible] private noncomputable def fullGridN (N : ℕ) : Finset (Σ _ : ℕ, (ℕ × ℕ) × ℕ) :=
  (Finset.range N).sigma fun u => (fiber3 u) ×ˢ (Finset.range (bMax77 u + 1 - u))

end ModularWeightCert77

/-! ## Section 2: Finite-Intersection Hochster–Huneke `I^{(2m)} ⊆ I^m` & Weighted Homogenization -/

section WeightedHomogSymbolic

noncomputable section

open MvPolynomial Polynomial
open Koala6978.Jet4.AlgGeo (frobeniusIdeal pow_mem_frobeniusIdeal frobeniusIdeal_pow_le
  frobeniusIdeal_map_eq_of_charP frobeniusIdeal_isPrimary exists_generators_maximalIdeal_of_height_le
  pow_le_frobeniusIdeal_of_span_fin frobCoord frobCoord_mem_of_mem_frobeniusIdeal
  mem_frobeniusIdeal_of_forall_frobCoord_mem mem_of_mul_pow_mem_frobeniusIdeal)
open scoped BigOperators

/-- Weighted homogenization grading map `ψ : k[y₀, y₁, y₂, y₃, t] →+* k[y₀, y₁, y₂, y₃][T]`
    sending `yᵢ ↦ yᵢ · T^{wt4 i}` and `t ↦ T`. -/
def wHomogMap (k : Type*) [CommRing k] :
    MvPolynomial (Fin 5) k →+* Polynomial (MvPolynomial (Fin 4) k) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    ![Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 2,
      Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 12,
      Polynomial.C (MvPolynomial.X 2) * Polynomial.X ^ 22,
      Polynomial.C (MvPolynomial.X 3) * Polynomial.X ^ 60,
      Polynomial.X]

private theorem mapDomain_castSucc_apply (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    m.mapDomain Fin.castSucc i.castSucc = m i := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact Finsupp.single_eq_of_ne (fun h => hji (Fin.castSucc_injective 4 h.symm))
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private theorem mapDomain_castSucc_last (m : Fin 4 →₀ ℕ) :
    m.mapDomain Fin.castSucc (4 : Fin 5) = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

/-- Weighted homogenization of an ideal `P ⊂ MvPolynomial (Fin 4) k`:
    defined directly as `ker ((Polynomial.mapRingHom (Ideal.Quotient.mk P)).comp (wHomogMap k))`,
    so `F ∈ wHomogIdeal P ↔ ∀ d, (wHomogMap k F).coeff d ∈ P` and primality is a 1-liner! -/
def wHomogIdeal {k : Type*} [CommRing k] (P : Ideal (MvPolynomial (Fin 4) k)) :
    Ideal (MvPolynomial (Fin 5) k) :=
  RingHom.ker ((Polynomial.mapRingHom (Ideal.Quotient.mk P)).comp (wHomogMap k))

theorem mem_wHomogIdeal_iff {k : Type*} [CommRing k] {P : Ideal (MvPolynomial (Fin 4) k)}
    {F : MvPolynomial (Fin 5) k} :
    F ∈ wHomogIdeal P ↔ ∀ d : ℕ, (wHomogMap k F).coeff d ∈ P := by
  rw [wHomogIdeal, RingHom.mem_ker, RingHom.comp_apply, Polynomial.ext_iff]
  simp [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]

instance instIsPrime_wHomogIdeal {k : Type*} [CommRing k] (P : Ideal (MvPolynomial (Fin 4) k))
    [P.IsPrime] : (wHomogIdeal P).IsPrime :=
  RingHom.ker_isPrime _

end
end WeightedHomogSymbolic

/-! ## Section 3: 5D BKK 4-Cut Bound (`BKK4Cut5D`) via `Jet4_Case2C.properCut6` & `valueCut5` -/

section BKK4Cut5D

noncomputable section

open Finset
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox OrderAt atJet extend embed indexDegree)
open K1_13_5 (NodeCapacity)
open K1_13_6 (GeoJets GeoField toGeneric separant intersectionIdeal)
open K1_13_6_2_4 (OfDim DimLE LengthAt Component sectionIdeal oldEmbedding cylinder pointIdeal)
open Koala6978.Jet4 (Row5 GeoJets5 GeoJets5Alg jetPoint5 evalGeneric5
  toGenericField5 polyToGeneric polyToGeneric_injective)
open Koala6978.Jet4.AlgGeo (separant5 RegularAt5 partialFlow5 flowNumerator5 clearedStep5
  jetNumerator5 chartDenom5 chartNum5 valueCut5 derivative_atJet5 exists_value_cut_5
  VanishesTo hasseDeriv hasseDeriv_totalDegree_le exists_minimal_proper_hasse_cut
  mem_maximalIdeal_pow_of_vanishesTo principalCut_cycleLength_ge)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 Allowed3 capFamily6 bjhMix bjhMixZ bjhAdd bjhScale
  bjhSum zero_mem6 mixedDegree6 mixedDegree6_nonneg mixedDegree6_empty cycleComparison6
  properCut6 divisorBound6 ambient_budget6 pow_support_cap6)
open scoped BigOperators

/-- Lift a `Row 4` polynomial to `Row 5` via `Fin.castSucc`. -/
def liftRow4To5 (P : Row 4) : Row 5 :=
  MvPolynomial.rename Fin.castSucc P

private theorem support_rename_castSucc_subset {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin 4) R) :
    (MvPolynomial.rename Fin.castSucc P).support ⊆
      P.support.image (Finsupp.mapDomain Fin.castSucc) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  by_cases hm4 : m (4 : Fin 5) = 0
  · let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
    have hmu : u.mapDomain Fin.castSucc = m := by
      ext i
      fin_cases i
      · exact mapDomain_castSucc_apply u 0
      · exact mapDomain_castSucc_apply u 1
      · exact mapDomain_castSucc_apply u 2
      · exact mapDomain_castSucc_apply u 3
      · exact (mapDomain_castSucc_last u).trans hm4.symm
    rw [← hmu, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 4)] at hm
    exact Finset.mem_image.mpr ⟨u, MvPolynomial.mem_support_iff.mpr hm, hmu⟩
  · exfalso; apply hm
    clear hm
    induction P using MvPolynomial.induction_on' with
    | monomial u a =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
      intro heq
      have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) heq
      rw [mapDomain_castSucc_last] at h4
      exact (hm4 h4.symm).elim
    | add p q ihp ihq => rw [map_add, MvPolynomial.coeff_add, ihp, ihq, add_zero]

/-- Total derivative `D_x(f)` of a `Row 4` polynomial inside `Row 5`. -/
def flowRow4To5 (f : Row 4) : Row 5 :=
  partialFlow5 (liftRow4To5 f)

theorem pderiv4_liftRow4To5 (P : Row 4) :
    MvPolynomial.pderiv (4 : Fin 5) (liftRow4To5 P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [liftRow4To5]
  | add P Q ihP ihQ =>
    simp only [liftRow4To5, map_add] at ihP ihQ ⊢
    rw [ihP, ihQ, add_zero]
  | mul_X P i ih =>
    have hne : (4 : Fin 5) ≠ i.castSucc := by fin_cases i <;> decide
    simp only [liftRow4To5, map_mul, MvPolynomial.rename_X, Derivation.leibniz,
      MvPolynomial.pderiv_X, smul_eq_mul, Pi.single_eq_of_ne hne.symm, mul_zero, zero_add] at ih ⊢
    rw [ih, mul_zero]

theorem atJet_liftRow4To5 (P : Row 4) (S : Polynomial Geom) :
    atJet (liftRow4To5 P) S = atJet P S := by
  unfold atJet liftRow4To5
  rw [MvPolynomial.eval_rename]
  rfl

theorem atJet_flowRow4To5 (f : Row 4) (S : Polynomial Geom) :
    atJet (flowRow4To5 f) S = (atJet f S).derivative := by
  have h := derivative_atJet5 (liftRow4To5 f) S
  rw [atJet_liftRow4To5, pderiv4_liftRow4To5, show atJet (0 : Row 5) S = 0 by simp [atJet],
    zero_mul, add_zero] at h
  exact h.symm

private theorem coeffDerivRow_liftRow4To5_pderiv4 (P : Row 4) :
    MvPolynomial.pderiv (4 : Fin 5) (Koala6978.Jet4.AlgGeo.coeffDerivRow (liftRow4To5 P)) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [liftRow4To5, Koala6978.Jet4.AlgGeo.coeffDerivRow_C]
  | add P Q ihP ihQ =>
    simp only [liftRow4To5, map_add, Koala6978.Jet4.AlgGeo.coeffDerivRow_add] at ihP ihQ ⊢
    rw [ihP, ihQ, add_zero]
  | mul_X P i ih =>
    have hne : (4 : Fin 5) ≠ i.castSucc := by fin_cases i <;> decide
    simp only [liftRow4To5, map_mul, MvPolynomial.rename_X, Koala6978.Jet4.AlgGeo.coeffDerivRow_mul,
      Koala6978.Jet4.AlgGeo.coeffDerivRow_X, mul_zero, add_zero, Derivation.leibniz,
      MvPolynomial.pderiv_X, smul_eq_mul, Pi.single_eq_of_ne hne.symm, zero_add] at ih ⊢
    rw [ih, mul_zero]

private theorem pderiv_castSucc_liftRow4To5 (i : Fin 4) (P : Row 4) :
    MvPolynomial.pderiv i.castSucc (liftRow4To5 P) = liftRow4To5 (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [liftRow4To5]
  | add P Q ihP ihQ =>
    simp only [liftRow4To5, map_add] at ihP ihQ ⊢
    rw [ihP, ihQ]
  | mul_X P j ih =>
    simp only [liftRow4To5, map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul,
      MvPolynomial.pderiv_X] at ih ⊢
    rw [ih]
    by_cases hji : j = i
    · subst hji; simp [Pi.single_eq_same]
    · have hne : j.castSucc ≠ i.castSucc := mt (Fin.castSucc_injective 4).eq_iff.mp hji
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]

theorem separant5_flowRow4To5 (f : Row 4) :
    separant5 (flowRow4To5 f) =
      MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (separant f) := by
  unfold separant5 flowRow4To5 partialFlow5
  rw [map_add, coeffDerivRow_liftRow4To5_pderiv4, zero_add, map_sum]
  rw [Finset.sum_eq_single (3 : Fin 4)]
  · have hsucc : (3 : Fin 4).succ = (4 : Fin 5) := rfl
    rw [hsucc, Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
    have hp0 : MvPolynomial.pderiv (4 : Fin 5)
        (MvPolynomial.C (((3 : Fin 4).val + 1 : ℕ) : Polynomial Geom) *
          MvPolynomial.pderiv (3 : Fin 4).castSucc (liftRow4To5 f)) = 0 := by
      rw [pderiv_castSucc_liftRow4To5, Derivation.leibniz, MvPolynomial.pderiv_C,
        pderiv4_liftRow4To5, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
    rw [hp0, smul_eq_mul, mul_zero, add_zero, pderiv_castSucc_liftRow4To5]
    rfl
  · intro i _ hi
    have hne : i.succ ≠ (4 : Fin 5) := by fin_cases i <;> simp at hi ⊢ <;> decide
    rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero, zero_add]
    simp [pderiv_castSucc_liftRow4To5, Derivation.leibniz, MvPolynomial.pderiv_C, pderiv4_liftRow4To5]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem regularAt5_flowRow4To5 {f : Row 4} {S : Polynomial Geom}
    (hreg : K1_13.atJet (separant f) S ≠ 0) :
    RegularAt5 (flowRow4To5 f) S := by
  unfold RegularAt5
  rw [separant5_flowRow4To5]
  simp only [atJet, map_mul, MvPolynomial.eval_C]
  change ((4 : ℕ) : Polynomial Geom) * atJet (liftRow4To5 (separant f)) S ≠ 0
  rw [atJet_liftRow4To5]
  refine mul_ne_zero ?_ hreg
  have h4 : ((4 : ℕ) : Geom) ≠ 0 := by
    intro h0
    have hdvd : K1.p ∣ 4 := (CharP.cast_eq_zero_iff Geom K1.p 4).mp h0
    have hle : K1.p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hp : 4 < K1.p := by decide
    omega
  intro h0
  exact h4 (by simpa using congrArg (Polynomial.eval 0) h0)

/-! ### Weighted `Allowed3` Support Bounds for `valueCut5` -/

def Allowed3Row5 (a : BJHCap) (P : Row 5) : Prop :=
  ∀ m ∈ P.support, Allowed3 a m

theorem allowed3_mono {a b : BJHCap} (h1 : a.1 ≤ b.1) (h2 : a.2.1 ≤ b.2.1) (h3 : a.2.2 ≤ b.2.2)
    {m : Fin 5 →₀ ℕ} (hm : Allowed3 a m) : Allowed3 b m :=
  ⟨hm.1.trans h1, hm.2.1.trans h2, hm.2.2.trans h3⟩

theorem allowed3Row5_mono {a b : BJHCap} (h1 : a.1 ≤ b.1) (h2 : a.2.1 ≤ b.2.1) (h3 : a.2.2 ≤ b.2.2)
    {P : Row 5} (hP : Allowed3Row5 a P) : Allowed3Row5 b P :=
  fun m hm => allowed3_mono h1 h2 h3 (hP m hm)

theorem allowed3Row5_add {a : BJHCap} {P Q : Row 5}
    (hP : Allowed3Row5 a P) (hQ : Allowed3Row5 a Q) : Allowed3Row5 a (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

theorem allowed3Row5_sub {a : BJHCap} {P Q : Row 5}
    (hP : Allowed3Row5 a P) (hQ : Allowed3Row5 a Q) : Allowed3Row5 a (P - Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

theorem allowed3Row5_mul {a b : BJHCap} {P Q : Row 5}
    (hP : Allowed3Row5 a P) (hQ : Allowed3Row5 b Q) :
    Allowed3Row5 (bjhAdd a b) (P * Q) := by
  intro m hm
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  have hu' := hP u hu
  have hv' := hQ v hv
  simp only [Allowed3, bjhAdd, Finsupp.add_apply] at hu' hv' ⊢
  omega

theorem allowed3Row5_pow {a : BJHCap} {P : Row 5} (hP : Allowed3Row5 a P) (n : ℕ) :
    Allowed3Row5 (bjhScale n a) (P ^ n) := by
  induction n with
  | zero =>
    intro m hm
    rw [pow_zero] at hm
    have hm0 : m = 0 := by simpa [MvPolynomial.support_one] using hm
    subst hm0; simp [Allowed3]
  | succ n ih =>
    rw [pow_succ]
    have hmul := allowed3Row5_mul ih hP
    refine allowed3Row5_mono ?_ ?_ ?_ hmul <;> simp [bjhAdd, bjhScale, Nat.succ_mul]

theorem allowed3Row5_C (c : Polynomial Geom) : Allowed3Row5 (0, 0, 0) (MvPolynomial.C c) := by
  classical
  intro m hm
  by_cases hc : c = 0
  · simp [hc] at hm
  · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hm
    subst hm; simp [Allowed3]

theorem allowed3Row5_C_mul {a : BJHCap} (c : Polynomial Geom) {P : Row 5}
    (hP : Allowed3Row5 a P) : Allowed3Row5 a (MvPolynomial.C c * P) := by
  have h := allowed3Row5_mul (allowed3Row5_C c) hP
  exact allowed3Row5_mono (by simp [bjhAdd]) (by simp [bjhAdd]) (by simp [bjhAdd]) h

theorem allowed3Row5_pderiv {a : BJHCap} {P : Row 5} (hP : Allowed3Row5 a P) (i : Fin 5) :
    Allowed3Row5 (a.1 - 1, a.2.1 - i.val, if i = 4 then a.2.2 - 1 else a.2.2)
      (MvPolynomial.pderiv i P) := by
  intro m hm
  have hm' : m + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_pderiv] at hm
    intro hc; exact hm (by rw [hc, zero_mul])
  have h := hP _ hm'
  fin_cases i <;> simp [Allowed3, Finsupp.add_apply, Finsupp.single_apply] at h ⊢ <;> omega

theorem allowed3Row5_coeffDerivRow {a : BJHCap} {P : Row 5} (hP : Allowed3Row5 a P) :
    Allowed3Row5 a (Koala6978.Jet4.AlgGeo.coeffDerivRow P) := by
  intro m hm
  have hm' : m ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro hc
    have hcoeff : (Koala6978.Jet4.AlgGeo.coeffDerivRow P).coeff m = (P.coeff m).derivative :=
      Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow P m
    rw [hcoeff, hc, Polynomial.derivative_zero] at hm
    exact hm rfl
  exact hP m hm'

theorem allowed3Row5_partialFlow5 {a : BJHCap} {U : Row 5} (hU : Allowed3Row5 a U) :
    Allowed3Row5 (a.1, a.2.1 + 1, a.2.2 + 1) (partialFlow5 U) := by
  classical
  rcases a with ⟨ab, aj, ah⟩
  unfold partialFlow5
  refine allowed3Row5_add (allowed3Row5_mono (a := (ab, aj, ah)) (b := (ab, aj + 1, ah + 1))
    le_rfl (Nat.le_succ aj) (Nat.le_succ ah) (allowed3Row5_coeffDerivRow hU)) ?_
  intro m hm
  have hex : ∃ i : Fin 4, m ∈ (MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
      MvPolynomial.pderiv i.castSucc U * MvPolynomial.X i.succ).support := by
    by_contra! hall
    have hz : (∑ i : Fin 4, MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
        MvPolynomial.pderiv i.castSucc U * MvPolynomial.X i.succ).coeff m = 0 := by
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun i _ => MvPolynomial.notMem_support_iff.mp (hall i)
    exact (MvPolynomial.mem_support_iff.mp hm) hz
  obtain ⟨i, hi⟩ := hex
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hi)
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hv
  subst hv
  have hu' : u + Finsupp.single i.castSucc 1 ∈ U.support := by
    have h1 := MvPolynomial.support_mul _ _ hu
    obtain ⟨w1, hw1, w2, hw2, hw⟩ := Finset.mem_add.mp h1
    have hw10 : w1 = 0 := by
      by_cases hc : ((i.val + 1 : ℕ) : Polynomial Geom) = 0
      · simp [hc] at hw1
      · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hw1; exact hw1
    subst hw10; rw [zero_add] at hw; subst hw
    rw [MvPolynomial.mem_support_iff] at hw2 ⊢
    rw [MvPolynomial.coeff_pderiv] at hw2
    intro hc; exact hw2 (by rw [hc, zero_mul])
  have h := hU _ hu'
  fin_cases i <;> simp [Allowed3, Finsupp.add_apply, Finsupp.single_apply] at h ⊢ <;> omega

theorem allowed3Row5_flowNumerator5 {bf jf : ℕ} (hbf : 1 ≤ bf) (hjf : 4 ≤ jf)
    {f U : Row 5} (hf : Allowed3Row5 (bf, jf, 1) f) {bu ju hu : ℕ}
    (hU : Allowed3Row5 (bu, ju, hu) U) :
    Allowed3Row5 (bu + (bf - 1), ju + (jf - 3), hu + 1) (flowNumerator5 f U) := by
  unfold flowNumerator5
  refine allowed3Row5_sub ?_ ?_
  · have hsep := allowed3Row5_pderiv hf (4 : Fin 5)
    have hpf := allowed3Row5_partialFlow5 hU
    have hmul := allowed3Row5_mul hsep hpf
    refine allowed3Row5_mono ?_ ?_ ?_ hmul <;> simp [bjhAdd] <;> omega
  · have hpU := allowed3Row5_pderiv hU (4 : Fin 5)
    have hpff := allowed3Row5_partialFlow5 hf
    have hmul := allowed3Row5_mul hpU hpff
    by_cases h0 : MvPolynomial.pderiv (4 : Fin 5) U = 0
    · intro m hm; simp [h0] at hm
    · obtain ⟨u0, hu0⟩ := MvPolynomial.support_nonempty.mpr h0
      have hu0' : u0 + Finsupp.single (4 : Fin 5) 1 ∈ U.support := by
        rw [MvPolynomial.mem_support_iff] at hu0 ⊢
        rw [MvPolynomial.coeff_pderiv] at hu0
        intro hc; exact hu0 (by rw [hc, zero_mul])
      have hpos := hU _ hu0'
      simp only [Allowed3, Finsupp.add_apply, Finsupp.single_eq_same] at hpos
      refine allowed3Row5_mono ?_ ?_ ?_ hmul <;> simp [bjhAdd] <;> omega

theorem allowed3Row5_jetNumerator5 {bf jf : ℕ} (hbf : 1 ≤ bf) (hjf : 4 ≤ jf)
    {f : Row 5} (hf : Allowed3Row5 (bf, jf, 1) f) (k : ℕ) :
    Allowed3Row5 (1 + 2 * k * (bf - 1), k * (2 * jf - 7), k) (jetNumerator5 f k) := by
  induction k with
  | zero =>
    intro m hm
    unfold jetNumerator5 at hm
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    subst hm; simp [Allowed3]
  | succ k ih =>
    unfold jetNumerator5 clearedStep5
    have hsep : Allowed3Row5 (bf - 1, jf - 4, 0) (separant5 f) := by
      have h := allowed3Row5_pderiv hf (4 : Fin 5)
      exact allowed3Row5_mono (by simp) (by simp) (by simp) h
    refine allowed3Row5_sub ?_ ?_
    · have hfn := allowed3Row5_flowNumerator5 hbf hjf hf ih
      have hmul := allowed3Row5_mul hsep hfn
      refine allowed3Row5_mono ?_ ?_ ?_ hmul <;> simp [bjhAdd]
      · have : 2 * (k + 1) * (bf - 1) = 2 * k * (bf - 1) + (bf - 1) + (bf - 1) := by ring
        omega
      · have : (k + 1) * (2 * jf - 7) = k * (2 * jf - 7) + (jf - 4) + (jf - 3) := by
          rw [Nat.add_mul, one_mul]; omega
        omega
    · have hfn := allowed3Row5_flowNumerator5 hbf hjf hf hsep
      have hc := allowed3Row5_C_mul ((2 * k : ℕ) : Polynomial Geom) hfn
      have hmul := allowed3Row5_mul hc ih
      refine allowed3Row5_mono ?_ ?_ ?_ hmul <;> simp [bjhAdd]
      · have : 2 * (k + 1) * (bf - 1) = 2 * k * (bf - 1) + (bf - 1) + (bf - 1) := by ring
        omega
      · have : (k + 1) * (2 * jf - 7) = k * (2 * jf - 7) + (jf - 4) + (jf - 3) := by
          rw [Nat.add_mul, one_mul]; omega
        omega
      · omega

theorem allowed3_valueCut5 {L bf jf : ℕ} (hL : 4 ≤ L) (hbf : 1 ≤ bf) (hjf : 4 ≤ jf)
    {f : Row 5} (hf : Allowed3Row5 (bf, jf, 1) f) (x a : K) :
    ∀ m ∈ (toAlg5 (valueCut5 L f x a)).support,
      Allowed3 (1 + 2 * L * (bf - 1), max 4 (L * (2 * jf - 7)), L) m := by
  have hmap_supp : ∀ P : Row 5, ∀ m ∈ (toAlg5 (toGenericField5 P)).support, m ∈ P.support := by
    intro P m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro hc
    apply hm
    change (MvPolynomial.map (algebraMap K1_13_6.GenericField GeoField)
      (MvPolynomial.map polyToGeneric P)).coeff m = 0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
  have hC_mul_supp : ∀ (c : K1_13_6.GenericField) (P : GeoJets5) (m : Fin 5 →₀ ℕ),
      m ∈ (toAlg5 (MvPolynomial.C c * P)).support → m ∈ (toAlg5 P).support := by
    intro c P m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro hc; apply hm
    change (MvPolynomial.map genericToAlg (MvPolynomial.C c * P)).coeff m = 0
    rw [map_mul, MvPolynomial.map_C, MvPolynomial.coeff_C_mul]
    exact mul_eq_zero_of_right _ hc
  have hsep : Allowed3Row5 (bf - 1, jf - 4, 0) (separant5 f) := by
    have h := allowed3Row5_pderiv hf (4 : Fin 5)
    exact allowed3Row5_mono (by simp) (by simp) (by simp) h
  have hden : Allowed3Row5 (2 * L * (bf - 1), 2 * L * (jf - 4), 0) (chartDenom5 L f) := by
    unfold chartDenom5
    have hp := allowed3Row5_pow hsep (2 * L)
    exact allowed3Row5_mono (by simp [bjhScale]) (by simp [bjhScale]) (by simp [bjhScale]) hp
  intro m hm
  unfold valueCut5 at hm
  rw [map_add, map_sum] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · have h1' : m ∈ (toAlg5 (toGenericField5 (chartDenom5 L f))).support := hC_mul_supp _ _ m h1
    have hd := hden m (hmap_supp _ m h1')
    refine allowed3_mono (a := (2 * L * (bf - 1), 2 * L * (jf - 4), 0))
      (b := (1 + 2 * L * (bf - 1), max 4 (L * (2 * jf - 7)), L))
      (by omega) ?_ (Nat.zero_le L) hd
    have hmul : 2 * L * (jf - 4) ≤ L * (2 * jf - 7) := by
      have : 2 * (jf - 4) ≤ 2 * jf - 7 := by omega
      calc 2 * L * (jf - 4) = L * (2 * (jf - 4)) := by ring
        _ ≤ L * (2 * jf - 7) := Nat.mul_le_mul_left L this
    exact hmul.trans (le_max_right _ _)
  · have hex : ∃ i : Fin L, m ∈ (toAlg5 (MvPolynomial.C
        ((polyToGeneric (Polynomial.C (embed x)) - polyToGeneric Polynomial.X) ^ i.val) *
          toGenericField5 (chartNum5 L f i))).support := by
      by_contra! hall
      have hz : (∑ i : Fin L, toAlg5 (MvPolynomial.C
          ((polyToGeneric (Polynomial.C (embed x)) - polyToGeneric Polynomial.X) ^ i.val) *
            toGenericField5 (chartNum5 L f i))).coeff m = 0 := by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun i _ => MvPolynomial.notMem_support_iff.mp (hall i)
      exact (MvPolynomial.mem_support_iff.mp h2) hz
    obtain ⟨i, hi⟩ := hex
    have hi' : m ∈ (toAlg5 (toGenericField5 (chartNum5 L f i))).support := hC_mul_supp _ _ m hi
    have hnum := hmap_supp _ m hi'
    unfold chartNum5 at hnum
    split_ifs at hnum with hlt
    · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hnum)
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hv; subst hv
      have hu' := hden u hu
      have hmul : 2 * L * (jf - 4) + 4 ≤ max 4 (L * (2 * jf - 7)) := by
        by_cases hjf4 : jf = 4
        · subst hjf4; simp
        · have hle : 2 * L * (jf - 4) + 4 ≤ L * (2 * jf - 7) := by
            have h1' : 2 * (jf - 4) + 1 = 2 * jf - 7 := by omega
            have h2' : L * (2 * jf - 7) = 2 * L * (jf - 4) + L := by rw [← h1']; ring
            omega
          exact hle.trans (le_max_right _ _)
      have hX : Allowed3 (1, i.val, 1) (Finsupp.single (⟨i.val, hlt⟩ : Fin 5) 1) := by
        rcases i with ⟨iv, _⟩; dsimp only at hlt ⊢
        interval_cases iv <;> simp [Allowed3]
      simp only [Allowed3, Finsupp.add_apply] at hu' hX ⊢
      omega
    · have hc := allowed3Row5_C_mul (Polynomial.C (i.val.factorial : Geom)⁻¹)
        (allowed3Row5_mul (allowed3Row5_pow hsep (2 * (L - i.val)))
          (allowed3Row5_jetNumerator5 hbf hjf hf i.val))
      have hm' := hc m hnum
      have hiL : i.val ≤ L := i.isLt.le
      refine allowed3_mono ?_ ?_ ?_ hm' <;> simp only [bjhAdd, bjhScale]
      · have : 2 * (L - i.val) * (bf - 1) + (1 + 2 * i.val * (bf - 1)) = 1 + 2 * L * (bf - 1) := by
          have hsub : (L - i.val) + i.val = L := Nat.sub_add_cancel hiL
          calc _ = 1 + 2 * ((L - i.val) + i.val) * (bf - 1) := by ring
            _ = _ := by rw [hsub]
        omega
      · have : 2 * (L - i.val) * (jf - 4) + i.val * (2 * jf - 7) ≤ L * (2 * jf - 7) := by
          have h1' : 2 * (jf - 4) ≤ 2 * jf - 7 := by omega
          have h2' : 2 * (L - i.val) * (jf - 4) ≤ (L - i.val) * (2 * jf - 7) := by
            calc 2 * (L - i.val) * (jf - 4) = (L - i.val) * (2 * (jf - 4)) := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ h1'
          have h3' : (L - i.val) * (2 * jf - 7) + i.val * (2 * jf - 7) = L * (2 * jf - 7) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hiL]
          omega
        exact this.trans (le_max_right _ _)
      · omega

theorem allowed3Row5_liftRow4To5 {P : Row 4} {q : Shape} (hP : InBox (shape P) q) :
    Allowed3Row5 (q.b, q.j, 0) (liftRow4To5 P) := by
  intro m hm
  unfold liftRow4To5 at hm
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (support_rename_castSucc_subset _ hm)
  have hb : u 0 + u 1 + u 2 + u 3 ≤ q.b := by
    have h1 := (MvPolynomial.le_totalDegree hu).trans hP.1
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at h1
    exact h1
  have hj : u 1 + 2 * u 2 + 3 * u 3 ≤ q.j := by
    have h2 : u.sum (fun i a => i.val * a) ≤ indexDegree P :=
      Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) hu
    have h2' := h2.trans hP.2.1
    rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at h2'
    simpa [mul_comm] using h2'
  have h0 : u.mapDomain Fin.castSucc (0 : Fin 5) = u 0 := mapDomain_castSucc_apply u 0
  have h1 : u.mapDomain Fin.castSucc (1 : Fin 5) = u 1 := mapDomain_castSucc_apply u 1
  have h2 : u.mapDomain Fin.castSucc (2 : Fin 5) = u 2 := mapDomain_castSucc_apply u 2
  have h3 : u.mapDomain Fin.castSucc (3 : Fin 5) = u 3 := mapDomain_castSucc_apply u 3
  have h4 : u.mapDomain Fin.castSucc (4 : Fin 5) = 0 := mapDomain_castSucc_last u
  simp only [Allowed3, h0, h1, h2, h3, h4]
  omega

theorem allowed3Row5_flowRow4To5 {f : Row 4} {q : Shape} (hf : InBox (shape f) q) :
    Allowed3Row5 (q.b, q.j + 1, 1) (flowRow4To5 f) :=
  allowed3Row5_partialFlow5 (allowed3Row5_liftRow4To5 hf)

theorem toAlg5_toGenericField5_liftRow4To5 (P : Row 4) :
    toAlg5 (toGenericField5 (liftRow4To5 P)) = oldEmbedding (toGeneric P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [toAlg5, toGenericField5, liftRow4To5, oldEmbedding, toGeneric, polyToGeneric]
    rfl
  | add P Q ihP ihQ =>
    unfold liftRow4To5 at ihP ihQ ⊢
    rw [map_add, map_add, map_add, ihP, ihQ]
    simp [toGeneric, map_add]
  | mul_X P i ih =>
    simp only [liftRow4To5, map_mul, MvPolynomial.rename_X] at ih ⊢
    rw [ih]
    simp [toAlg5, toGenericField5, oldEmbedding, toGeneric]

theorem allowed3_hasseDeriv {a : BJHCap} {D : GeoJets5Alg}
    (hD : ∀ m ∈ D.support, Allowed3 a m) (α : Fin 5 →₀ ℕ) :
    ∀ m ∈ (hasseDeriv α D).support, Allowed3 a m := by
  intro m hm
  have hm' : m + α ∈ D.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv] at hm
    intro hc; exact hm (by rw [hc, mul_zero])
  have h := hD _ hm'
  simp only [Allowed3, Finsupp.add_apply] at h ⊢
  omega

theorem hasseDeriv_comp_vanishesTo {n : ℕ} {k : Type*} [CommRing k]
    {P : Ideal (MvPolynomial (Fin n) k)} {Q : MvPolynomial (Fin n) k} {l : ℕ}
    (hQ : VanishesTo P Q l) (α : Fin n →₀ ℕ) :
    VanishesTo P (hasseDeriv α Q) (l - α.sum fun _ c => c) := by
  intro β hβ
  have hcomp : hasseDeriv β (hasseDeriv α Q) =
      MvPolynomial.C ((∏ i : Fin n, Nat.choose (α i + β i) (α i) : ℕ) : k) *
        hasseDeriv (α + β) Q := by
    ext m
    rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv,
      MvPolynomial.coeff_C_mul, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
    have hadd : m + β + α = m + (α + β) := by rw [add_assoc, add_comm β α]
    rw [hadd]
    have hbin : (∏ i : Fin n, ((m i + β i + α i).choose (α i) : k)) *
        (∏ i : Fin n, ((m i + β i).choose (β i) : k)) =
        ((∏ i : Fin n, (α i + β i).choose (α i) : ℕ) : k) *
          (∏ i : Fin n, ((m i + (α i + β i)).choose (α i + β i) : k)) := by
      rw [Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hnat : (m i + β i + α i).choose (α i) * (m i + β i).choose (β i) =
          (α i + β i).choose (α i) * (m i + (α i + β i)).choose (α i + β i) := by
        have h1 := Nat.choose_mul (n := m i + (α i + β i)) (k := α i + β i) (s := α i)
          (by omega)
        have h2 : m i + (α i + β i) - α i = m i + β i := by omega
        have h3 : α i + β i - α i = β i := by omega
        have h4 : m i + β i + α i = m i + (α i + β i) := by omega
        rw [h2, h3] at h1
        rw [h4, ← h1]
        ring
      rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
    simp only [Finsupp.add_apply, Nat.cast_prod] at hbin ⊢
    calc (∏ i : Fin n, ((m i + β i).choose (β i) : k)) *
          ((∏ i : Fin n, ((m i + β i + α i).choose (α i) : k)) * Q.coeff (m + (α + β)))
        = ((∏ i : Fin n, ((m i + β i + α i).choose (α i) : k)) *
            (∏ i : Fin n, ((m i + β i).choose (β i) : k))) * Q.coeff (m + (α + β)) := by ring
      _ = ((∏ i : Fin n, ((α i + β i).choose (α i) : k)) *
            (∏ i : Fin n, ((m i + (α i + β i)).choose (α i + β i) : k))) * Q.coeff (m + (α + β)) := by
          rw [hbin]
      _ = _ := by ring
  rw [hcomp]
  apply P.mul_mem_left
  apply hQ (α + β)
  have hsum : (α + β).sum (fun _ c => c) = α.sum (fun _ c => c) + β.sum (fun _ c => c) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finsupp.add_apply _ _ _
  omega

/-- Local length lower bound for a prime `Z` minimal over `intersectionIdeal f Q` when `VanishesTo Z (toGeneric Q) r`. -/
theorem cycleLength_intersection_ge_of_vanishesTo {f Q : Row 4} (hf : Irreducible f)
    (hQ : ¬ f ∣ Q) {ZP : Ideal GeoJets} (hZ : (intersectionIdeal f Q).IsMinimalPrime ZP)
    {r : ℕ} (hvan : VanishesTo ZP (toGeneric Q) r) :
    (r : ℕ∞) ≤ K1_13_6.cycleLength (intersectionIdeal f Q) ZP hZ.isPrime := by
  have _ : ZP.IsPrime := hZ.isPrime
  have hle_f : Ideal.span ({toGeneric f} : Set GeoJets) ≤ ZP := by
    intro g hg
    exact hZ.1.2 (Ideal.mem_span_pair.mpr <| by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hg
      exact ⟨c, 0, by simp [mul_comm]⟩)
  obtain ⟨V, hVmin, hVZ⟩ := Ideal.exists_minimalPrimes_le hle_f
  have hVp : V.IsPrime := hVmin.1.1
  have hQnotV : toGeneric Q ∉ V := by
    intro hQV
    have hpair := K1_13_7_1.proper_generic f Q hf hQ
    have hf0 : toGeneric f ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero
    have hfV : toGeneric f ∈ V := hVmin.1.2 (Ideal.subset_span rfl)
    obtain ⟨p, hp_irr, hp_dvd, hpV⟩ : ∃ p : GeoJets, Irreducible p ∧ p ∣ toGeneric f ∧ p ∈ V := by
      -- Factor `toGeneric f` into irreducibles in the UFD `GeoJets`!
      obtain ⟨fs, hfs_irr, hfs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors (toGeneric f) hf0
      have hprodV : fs.prod ∈ V := by
        obtain ⟨u, hu⟩ := hfs_assoc
        have h1 : fs.prod * (u : GeoJets) ∈ V := hu ▸ hfV
        exact (hVp.mem_or_mem h1).resolve_right fun huV =>
          hVp.ne_top (Ideal.eq_top_of_isUnit_mem V huV u.isUnit)
      have hex : ∃ p ∈ fs, p ∈ V := by
        clear hfs_assoc hfV
        induction fs using Multiset.induction_on with
        | empty =>
          simp only [Multiset.prod_zero] at hprodV
          exact absurd (Ideal.eq_top_of_isUnit_mem V hprodV isUnit_one) hVp.ne_top
        | cons a s ih =>
          rw [Multiset.prod_cons] at hprodV
          rcases hVp.mem_or_mem hprodV with ha | hs
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨p, hp, hpV⟩ := ih (fun x hx => hfs_irr x (Multiset.mem_cons_of_mem hx)) hs
            exact ⟨p, Multiset.mem_cons_of_mem hp, hpV⟩
      obtain ⟨p, hp_mem, hpV⟩ := hex
      have hpirr : Irreducible p := (hfs_irr p hp_mem).irreducible
      have hpdvd : p ∣ toGeneric f := (Multiset.dvd_prod hp_mem).trans hfs_assoc.dvd
      exact ⟨p, hpirr, hpdvd, hpV⟩
    have hVeq : V = Ideal.span {p} := by
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hsp : (Ideal.span ({p} : Set GeoJets)).IsPrime :=
        (Ideal.span_singleton_prime hp_irr.ne_zero).mpr hp_prime
      have hf_in_p : Ideal.span ({toGeneric f} : Set GeoJets) ≤ Ideal.span {p} :=
        Ideal.span_singleton_le_span_singleton.mpr hp_dvd
      exact le_antisymm (hVmin.2 ⟨hsp, hf_in_p⟩ ((Ideal.span_singleton_le_iff_mem V).mpr hpV))
        ((Ideal.span_singleton_le_iff_mem V).mpr hpV)
    rw [hVeq, Ideal.mem_span_singleton] at hQV
    exact hp_irr.not_isUnit (hpair hp_dvd hQV)
  have hZminVQ : (V ⊔ Ideal.span {toGeneric Q}).IsMinimalPrime ZP := by
    have hQmem : toGeneric Q ∈ ZP := hZ.1.2 (Ideal.subset_span (by simp))
    refine ⟨⟨hZ.isPrime, sup_le hVZ ((Ideal.span_singleton_le_iff_mem _).mpr hQmem)⟩, fun W hW hWZ => ?_⟩
    apply hZ.2 ⟨hW.1, ?_⟩ hWZ
    rw [intersectionIdeal, Ideal.span_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact hW.2 (Ideal.mem_sup_left (hVmin.1.2 (Ideal.subset_span rfl)))
    · rw [Set.mem_singleton_iff.mp hg']; exact hW.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hord := mem_maximalIdeal_pow_of_vanishesTo hvan
  have hlen := principalCut_cycleLength_ge (P := V) (Q := toGeneric Q) hQnotV hZminVQ hord
  have hsub : intersectionIdeal f Q ≤ V ⊔ Ideal.span {toGeneric Q} := by
    rw [intersectionIdeal, Ideal.span_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact Ideal.mem_sup_left (hVmin.1.2 (Ideal.subset_span rfl))
    · rw [Set.mem_singleton_iff.mp hg']; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hmap := Ideal.map_mono (f := algebraMap GeoJets (Localization.AtPrime ZP)) hsub
  exact hlen.trans (Module.length_le_of_surjective (Submodule.factor hmap) (Submodule.factor_surjective hmap))

end
end BKK4Cut5D

/-! ## Section 4A: `Subcase 2c` Convex Cap, `O(1)` `fastBoxUB`, & `QTree77` Certificates -/

section Subcase2cCert

open Finset K1_13
open scoped BigOperators

/-! ### `O(1)` Closed-Form Upper Bound `fastBoxUB` on `ExpandedGateBox6970.ambCount` -/

private def s3Z (n : ℕ) : ℤ :=
  let t : ℤ := s1Z n
  t * t

private theorem s3Z_eq (n : ℕ) : s3Z n = ∑ t ∈ Finset.range n, ((t : ℤ) ^ 3) := by
  induction n with
  | zero => simp [s3Z, s1Z]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold s3Z s1Z
    push_cast
    obtain ⟨qa, hqa⟩ := two_dvd_mul_pred_int (n : ℤ)
    obtain ⟨qb, hqb⟩ := two_dvd_mul_pred_int ((n : ℤ) + 1)
    have hmul : ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) = (n : ℤ) * ((n : ℤ) - 1) + 2 * (n : ℤ) := by ring
    rw [hqa, hqb] at hmul ⊢
    rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hq : qb = qa + (n : ℤ) := by linarith only [hmul]
    have hsq : (n : ℤ) * (n : ℤ) = 2 * qa + (n : ℤ) := by linarith only [hqa]
    rw [hq]
    calc (qa + (n : ℤ)) * (qa + (n : ℤ))
        = qa * qa + (n : ℤ) * (2 * qa + (n : ℤ)) := by ring
      _ = qa * qa + (n : ℤ) * ((n : ℤ) * (n : ℤ)) := by rw [hsq]
      _ = qa * qa + (n : ℤ) ^ 3 := by ring

private theorem twentyfour_dvd_falling4 (a : ℤ) :
    (24 : ℤ) ∣ a * (a - 1) * (a - 2) * (a - 3) := by
  have h3 : (3 : ℤ) ∣ a * (a - 1) * (a - 2) * (a - 3) := by
    set q := a / 3
    have hq : a = 3 * q + a % 3 := (Int.mul_ediv_add_emod a 3).symm
    have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hm with h | h | h
    · refine ⟨q * (a - 1) * (a - 2) * (a - 3), ?_⟩
      have ha : a = 3 * q := by omega
      calc a * (a - 1) * (a - 2) * (a - 3) = (3 * q) * (a - 1) * (a - 2) * (a - 3) := by rw [ha]
        _ = 3 * (q * (a - 1) * (a - 2) * (a - 3)) := by ring
    · refine ⟨a * q * (a - 2) * (a - 3), ?_⟩
      have ha : a - 1 = 3 * q := by omega
      calc a * (a - 1) * (a - 2) * (a - 3) = a * (3 * q) * (a - 2) * (a - 3) := by rw [ha]
        _ = 3 * (a * q * (a - 2) * (a - 3)) := by ring
    · refine ⟨a * (a - 1) * q * (a - 3), ?_⟩
      have ha : a - 2 = 3 * q := by omega
      calc a * (a - 1) * (a - 2) * (a - 3) = a * (a - 1) * (3 * q) * (a - 3) := by rw [ha]
        _ = 3 * (a * (a - 1) * q * (a - 3)) := by ring
  have h8 : (8 : ℤ) ∣ a * (a - 1) * (a - 2) * (a - 3) := by
    set q := a / 4
    have hq : a = 4 * q + a % 4 := (Int.mul_ediv_add_emod a 4).symm
    have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · refine ⟨q * (a - 1) * (2 * q - 1) * (a - 3), ?_⟩
      have ha : a = 4 * q := by omega
      have hb : a - 2 = 2 * (2 * q - 1) := by omega
      calc a * (a - 1) * (a - 2) * (a - 3)
          = (4 * q) * (a - 1) * (2 * (2 * q - 1)) * (a - 3) := by rw [hb, ha]
        _ = 8 * (q * (a - 1) * (2 * q - 1) * (a - 3)) := by ring
    · refine ⟨a * q * (a - 2) * (2 * q - 1), ?_⟩
      have ha : a - 1 = 4 * q := by omega
      have hb : a - 3 = 2 * (2 * q - 1) := by omega
      calc a * (a - 1) * (a - 2) * (a - 3)
          = a * (4 * q) * (a - 2) * (2 * (2 * q - 1)) := by rw [ha, hb]
        _ = 8 * (a * q * (a - 2) * (2 * q - 1)) := by ring
    · refine ⟨(2 * q + 1) * (a - 1) * q * (a - 3), ?_⟩
      have ha : a - 2 = 4 * q := by omega
      have hb : a = 2 * (2 * q + 1) := by omega
      calc a * (a - 1) * (a - 2) * (a - 3)
          = (2 * (2 * q + 1)) * (a - 1) * (4 * q) * (a - 3) := by rw [ha, hb]
        _ = 8 * ((2 * q + 1) * (a - 1) * q * (a - 3)) := by ring
    · refine ⟨a * (2 * q + 1) * (a - 2) * q, ?_⟩
      have ha : a - 3 = 4 * q := by omega
      have hb : a - 1 = 2 * (2 * q + 1) := by omega
      calc a * (a - 1) * (a - 2) * (a - 3)
          = a * (2 * (2 * q + 1)) * (a - 2) * (4 * q) := by rw [hb, ha]
        _ = 8 * (a * (2 * q + 1) * (a - 2) * q) := by ring
  obtain ⟨u, hu⟩ := h3
  obtain ⟨v, hv⟩ := h8
  exact ⟨3 * v - u, by linarith only [hu, hv]⟩

private theorem six_dvd_falling3 (a : ℤ) : (6 : ℤ) ∣ a * (a - 1) * (a - 2) := by
  have h2 : (2 : ℤ) ∣ a * (a - 1) * (a - 2) := by
    obtain ⟨k, hk⟩ := two_dvd_mul_pred_int a
    exact ⟨k * (a - 2), by rw [hk]; ring⟩
  have h3 : (3 : ℤ) ∣ a * (a - 1) * (a - 2) := by
    set q := a / 3
    have hq : a = 3 * q + a % 3 := (Int.mul_ediv_add_emod a 3).symm
    have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hm with h | h | h
    · refine ⟨q * (a - 1) * (a - 2), ?_⟩
      have ha : a = 3 * q := by omega
      calc a * (a - 1) * (a - 2) = (3 * q) * (a - 1) * (a - 2) := by rw [ha]
        _ = 3 * (q * (a - 1) * (a - 2)) := by ring
    · refine ⟨a * q * (a - 2), ?_⟩
      have ha : a - 1 = 3 * q := by omega
      calc a * (a - 1) * (a - 2) = a * (3 * q) * (a - 2) := by rw [ha]
        _ = 3 * (a * q * (a - 2)) := by ring
    · refine ⟨a * (a - 1) * q, ?_⟩
      have ha : a - 2 = 3 * q := by omega
      calc a * (a - 1) * (a - 2) = a * (a - 1) * (3 * q) := by rw [ha]
        _ = 3 * (a * (a - 1) * q) := by ring
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := h3
  exact ⟨2 * v - u, by linarith only [hu, hv]⟩

/-- Pure `O(1)` closed-form upper bound on `ExpandedGateBox6970.ambCount B J T` in `ℤ`. -/
def fastBoxUBZ (B J T : ℕ) : ℤ :=
  let b := min B 4024
  let j := min J 1679
  let t := min T 500
  let K := min (min t b) (j / 3) + 1
  let n1 := if b < j then min K ((j - b + 1) / 2) else 0
  let a : ℤ := (b : ℤ) + 4
  let b' : ℤ := (b : ℤ) + 4 - (n1 : ℤ)
  let p1 : ℤ := a * (a - 1) * (a - 2) * (a - 3) / 24 - b' * (b' - 1) * (b' - 2) * (b' - 3) / 24
  let d0 : ℤ := (K : ℤ) - (n1 : ℤ)
  let d1 : ℤ := s1Z K - s1Z n1
  let d2 : ℤ := s2Z K - s2Z n1
  let d3 : ℤ := s3Z K - s3Z n1
  let A : ℤ := 2 * (b : ℤ) - (j : ℤ) + 2
  let C : ℤ := (j : ℤ) + 2
  let num2 : ℤ := A * C * C * d0 + (C * C - 6 * A * C) * d1 + (9 * A - 6 * C) * d2 + 9 * d3
  p1 + num2 / 8

def fastBoxUB (B J T : ℕ) : ℕ := (fastBoxUBZ B J T).toNat

private theorem card_simplex3_le (B : ℕ) :
    ((((Finset.range (B + 1)).sigma fun m2 =>
        (Finset.range (B - m2 + 1)).sigma fun m1 =>
          Finset.range (B - m2 - m1 + 1)).card : ℕ) : ℤ) =
      ((B : ℤ) + 3) * ((B : ℤ) + 2) * ((B : ℤ) + 1) / 6 := by
  have h1 : ((Finset.range (B + 1)).sigma fun m2 =>
      (Finset.range (B - m2 + 1)).sigma fun m1 =>
        Finset.range (B - m2 - m1 + 1)).card =
      ∑ m2 ∈ Finset.range (B + 1), ∑ m1 ∈ Finset.range (B - m2 + 1), (B - m2 - m1 + 1) := by
    simp [Finset.card_sigma, Finset.card_range]
  rw [h1]
  clear h1
  induction B with
  | zero => simp
  | succ B ih =>
    have hsplit : ∑ m2 ∈ Finset.range (B + 2), ∑ m1 ∈ Finset.range (B + 1 - m2 + 1),
        (B + 1 - m2 - m1 + 1) =
        (∑ m2 ∈ Finset.range (B + 1), ∑ m1 ∈ Finset.range (B - m2 + 1), (B - m2 - m1 + 1)) +
          ∑ m2 ∈ Finset.range (B + 2), (B + 2 - m2) := by
      have hsub : ∀ m2 ∈ Finset.range (B + 1),
          ∑ m1 ∈ Finset.range (B + 1 - m2 + 1), (B + 1 - m2 - m1 + 1) =
            (∑ m1 ∈ Finset.range (B - m2 + 1), (B - m2 - m1 + 1)) + (B + 2 - m2) := by
        intro m2 hm2
        have hle : m2 ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm2)
        have heq : B + 1 - m2 + 1 = (B - m2 + 1) + 1 := by omega
        rw [heq, Finset.sum_range_succ]
        have hstep : ∑ m1 ∈ Finset.range (B - m2 + 1), (B + 1 - m2 - m1 + 1) =
            (∑ m1 ∈ Finset.range (B - m2 + 1), (B - m2 - m1 + 1)) + (B - m2 + 1) := by
          calc ∑ m1 ∈ Finset.range (B - m2 + 1), (B + 1 - m2 - m1 + 1)
              = ∑ m1 ∈ Finset.range (B - m2 + 1), ((B - m2 - m1 + 1) + 1) := by
                  refine Finset.sum_congr rfl fun m1 hm1 => ?_
                  have := Finset.mem_range.mp hm1; omega
            _ = (∑ m1 ∈ Finset.range (B - m2 + 1), (B - m2 - m1 + 1)) +
                  ∑ _ ∈ Finset.range (B - m2 + 1), 1 := Finset.sum_add_distrib
            _ = _ := by simp
        rw [hstep]
        omega
      rw [Finset.sum_range_succ (n := B + 1), Finset.sum_range_succ (n := B + 1)]
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib]
      simp only [Nat.sub_self, zero_add, Finset.sum_range_one, Nat.sub_zero]
      omega
    have htri : ((∑ m2 ∈ Finset.range (B + 2), (B + 2 - m2) : ℕ) : ℤ) =
        ((B : ℤ) + 3) * ((B : ℤ) + 2) / 2 := by
      have hrev : ∑ m2 ∈ Finset.range (B + 2), (B + 2 - m2) =
          ∑ k ∈ Finset.range (B + 2), (k + 1) := by
        refine Finset.sum_bij (fun m2 _ => B + 1 - m2) ?_ ?_ ?_ ?_
        · intro m2 hm2; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm2; omega)
        · intro a ha b hb hab
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
        · intro k hk; exact ⟨B + 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), by have := Finset.mem_range.mp hk; omega⟩
        · intro m2 hm2; have := Finset.mem_range.mp hm2; omega
      have h2nat : 2 * ∑ m2 ∈ Finset.range (B + 2), (B + 2 - m2) = (B + 3) * (B + 2) := by
        rw [hrev, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
          Finset.sum_range_id]
        have hev : 2 ∣ (B + 2) * (B + 1) := (Nat.even_mul_pred_self (B + 2)).two_dvd
        obtain ⟨k, hk⟩ := hev
        rw [show B + 2 - 1 = B + 1 from rfl, hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
        have : (B + 3) * (B + 2) = (B + 2) * (B + 1) + 2 * (B + 2) := by ring
        omega
      have h2z : (2 : ℤ) * ((∑ m2 ∈ Finset.range (B + 2), (B + 2 - m2) : ℕ) : ℤ) =
          ((B : ℤ) + 3) * ((B : ℤ) + 2) := by exact_mod_cast h2nat
      obtain ⟨q, hq⟩ := two_dvd_mul_pred_int ((B : ℤ) + 3)
      have hq' : ((B : ℤ) + 3) * ((B : ℤ) + 2) = 2 * q := by
        simpa [show ((B : ℤ) + 3) - 1 = (B : ℤ) + 2 by ring] using hq
      rw [hq', Int.mul_ediv_cancel_left _ (by decide)]
      linarith only [h2z, hq']
    have hstep1 : ((B : ℤ) + 1 + 3) * ((B : ℤ) + 1 + 2) * ((B : ℤ) + 1 + 1) =
        ((B : ℤ) + 3) * ((B : ℤ) + 2) * ((B : ℤ) + 1) + 3 * (((B : ℤ) + 3) * ((B : ℤ) + 2)) := by ring
    change ((∑ m2 ∈ Finset.range (B + 2), ∑ m1 ∈ Finset.range (B + 1 - m2 + 1),
        (B + 1 - m2 - m1 + 1) : ℕ) : ℤ) =
      (((B + 1 : ℕ) : ℤ) + 3) * (((B + 1 : ℕ) : ℤ) + 2) * (((B + 1 : ℕ) : ℤ) + 1) / 6
    rw [hsplit, Nat.cast_add, ih, htri]
    push_cast
    obtain ⟨qa, hqa⟩ := six_dvd_falling3 ((B : ℤ) + 3)
    obtain ⟨qb, hqb⟩ := six_dvd_falling3 ((B : ℤ) + 4)
    obtain ⟨qc, hqc⟩ := two_dvd_mul_pred_int ((B : ℤ) + 3)
    have hqa' : ((B : ℤ) + 3) * ((B : ℤ) + 2) * ((B : ℤ) + 1) = 6 * qa := by
      simpa [show ((B : ℤ) + 3) - 1 = (B : ℤ) + 2 by ring,
             show ((B : ℤ) + 3) - 2 = (B : ℤ) + 1 by ring] using hqa
    have hqb' : ((B : ℤ) + 1 + 3) * ((B : ℤ) + 1 + 2) * ((B : ℤ) + 1 + 1) = 6 * qb := by
      simpa [show ((B : ℤ) + 4) - 1 = (B : ℤ) + 3 by ring,
             show ((B : ℤ) + 4) - 2 = (B : ℤ) + 2 by ring,
             show (B : ℤ) + 1 + 3 = (B : ℤ) + 4 by ring,
             show (B : ℤ) + 1 + 2 = (B : ℤ) + 3 by ring,
             show (B : ℤ) + 1 + 1 = (B : ℤ) + 2 by ring] using hqb
    have hqc' : ((B : ℤ) + 3) * ((B : ℤ) + 2) = 2 * qc := by
      simpa [show ((B : ℤ) + 3) - 1 = (B : ℤ) + 2 by ring] using hqc
    rw [hqa', hqb', hqc', Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    rw [hqa', hqb', hqc'] at hstep1
    omega

private theorem card_strip3_le (B J : ℕ) (hJB : J ≤ B) :
    8 * ((((Finset.range (J / 2 + 1)).sigma fun m2 =>
        (Finset.range (J - 2 * m2 + 1)).sigma fun m1 =>
          Finset.range (B - m2 - m1 + 1)).card : ℕ) : ℤ) ≤
      (2 * (B : ℤ) - (J : ℤ) + 2) * ((J : ℤ) + 2) ^ 2 := by
  have h1 : ((Finset.range (J / 2 + 1)).sigma fun m2 =>
      (Finset.range (J - 2 * m2 + 1)).sigma fun m1 =>
        Finset.range (B - m2 - m1 + 1)).card =
      ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1), (B - m2 - m1 + 1) := by
    simp [Finset.card_sigma, Finset.card_range]
  rw [h1]
  have hinner (m2 : ℕ) (hm2 : m2 ∈ Finset.range (J / 2 + 1)) :
      2 * ∑ m1 ∈ Finset.range (J - 2 * m2 + 1), (B - m2 - m1 + 1) =
        (J - 2 * m2 + 1) * (2 * B - J + 2) := by
    have hm2' : 2 * m2 ≤ J := by have := Finset.mem_range.mp hm2; omega
    set R := J - 2 * m2
    have hR : R + m2 ≤ B := by omega
    have hsum : ∑ m1 ∈ Finset.range (R + 1), (B - m2 - m1 + 1) =
        ∑ k ∈ Finset.range (R + 1), ((B - m2 - R + 1) + k) := by
      refine Finset.sum_bij (fun m1 _ => R - m1) ?_ ?_ ?_ ?_
      · intro m1 hm1; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm1; omega)
      · intro a ha b hb hab
        have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
      · intro k hk; exact ⟨R - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), by have := Finset.mem_range.mp hk; omega⟩
      · intro m1 hm1; have := Finset.mem_range.mp hm1; omega
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Finset.sum_range_id]
    have hev : 2 ∣ (R + 1) * R := (Nat.even_mul_pred_self (R + 1)).two_dvd
    obtain ⟨k, hk⟩ := hev
    have hdiv : (R + 1) * R / 2 = k := by rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
    rw [show R + 1 - 1 = R from rfl, hdiv]
    have : 2 * ((R + 1) * (B - m2 - R + 1) + k) = (R + 1) * (2 * (B - m2 - R + 1) + R) := by
      calc 2 * ((R + 1) * (B - m2 - R + 1) + k) = 2 * ((R + 1) * (B - m2 - R + 1)) + 2 * k := by ring
        _ = 2 * ((R + 1) * (B - m2 - R + 1)) + (R + 1) * R := by rw [← hk]
        _ = (R + 1) * (2 * (B - m2 - R + 1) + R) := by ring
    rw [this]
    congr 1; omega
  have h2sum : 2 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
      (B - m2 - m1 + 1) =
      (∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1)) * (2 * B - J + 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl hinner
  have hodd_sum : 4 * ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1) ≤ (J + 2) ^ 2 := by
    have hex : ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1) =
        (J / 2 + 1) * (J + 1 - J / 2) := by
      have hstep : ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1) +
          2 * ∑ m2 ∈ Finset.range (J / 2 + 1), m2 =
          ∑ _ ∈ Finset.range (J / 2 + 1), (J + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m2 hm2 => ?_
        have := Finset.mem_range.mp hm2; omega
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id] at hstep
      have hev : 2 ∣ (J / 2 + 1) * (J / 2) := (Nat.even_mul_pred_self (J / 2 + 1)).two_dvd
      obtain ⟨k, hk⟩ := hev
      have hdiv : (J / 2 + 1) * (J / 2) / 2 = k := by rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
      rw [show J / 2 + 1 - 1 = J / 2 from rfl, hdiv] at hstep
      have hmul : (J / 2 + 1) * (J + 1) = (J / 2 + 1) * (J + 1 - J / 2) + (J / 2 + 1) * (J / 2) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    rw [hex]
    set q := J / 2
    have hq : J = 2 * q + J % 2 := (Nat.div_add_mod J 2).symm
    have hm : J % 2 = 0 ∨ J % 2 = 1 := by omega
    rcases hm with h | h
    · have hJ : J = 2 * q := by omega
      have h1' : J + 1 - q = q + 1 := by omega
      rw [h1']
      have : (J + 2) ^ 2 = 4 * ((q + 1) * (q + 1)) := by rw [hJ]; ring
      omega
    · have hJ : J = 2 * q + 1 := by omega
      have h1' : J + 1 - q = q + 2 := by omega
      rw [h1']
      have : (J + 2) ^ 2 = 4 * ((q + 1) * (q + 2)) + 1 := by rw [hJ]; ring
      omega
  have h8nat : 8 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
      (B - m2 - m1 + 1) ≤ (2 * B - J + 2) * (J + 2) ^ 2 := by
    calc 8 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
          (B - m2 - m1 + 1)
        = 4 * (2 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
            (B - m2 - m1 + 1)) := by ring
      _ = (4 * ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1)) * (2 * B - J + 2) := by
            rw [h2sum]; ring
      _ ≤ (J + 2) ^ 2 * (2 * B - J + 2) := Nat.mul_le_mul_right _ hodd_sum
      _ = (2 * B - J + 2) * (J + 2) ^ 2 := mul_comm _ _
  have h8z : ((8 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
      (B - m2 - m1 + 1) : ℕ) : ℤ) ≤ (((2 * B - J + 2) * (J + 2) ^ 2 : ℕ) : ℤ) :=
    Nat.cast_le.mpr h8nat
  have hcast : (((2 * B - J + 2) : ℕ) : ℤ) = 2 * (B : ℤ) - (J : ℤ) + 2 := by omega
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, hcast] using h8z

/-- Exact proof that `ExpandedGateBox6970.ambCount B J T ≤ fastBoxUB B J T` for ALL `(B, J, T)`! -/
theorem ambCount_le_fastBoxUB (B J T : ℕ) :
    ExpandedGateBox6970.ambCount B J T ≤ fastBoxUB B J T := by
  let b := min B 4024
  let j := min J 1679
  let t := min T 500
  let K := min (min t b) (j / 3) + 1
  let n1 := if b < j then min K ((j - b + 1) / 2) else 0
  have hn1_le : n1 ≤ K := by dsimp [n1]; split_ifs <;> omega
  have hK_le : K ≤ b + 1 := by dsimp [K]; omega
  let fib (k : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    if k < n1 then
      (Finset.range (b - k + 1)).sigma fun m2 =>
        (Finset.range (b - k - m2 + 1)).sigma fun m1 =>
          Finset.range (b - k - m2 - m1 + 1)
    else
      (Finset.range ((j - 3 * k) / 2 + 1)).sigma fun m2 =>
        (Finset.range (j - 3 * k - 2 * m2 + 1)).sigma fun m1 =>
          Finset.range (b - k - m2 - m1 + 1)
  let dom : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) := (Finset.range K).sigma fib
  have hcard_le : ExpandedGateBox6970.ambCount B J T ≤ dom.card := by
    unfold ExpandedGateBox6970.ambCount
    refine Finset.card_le_card_of_injOn
      (fun m => ⟨m 3, ⟨m 2, ⟨m 1, m 0⟩⟩⟩) ?_ ?_
    · intro m hm
      obtain ⟨hcol, hfit⟩ := Finset.mem_filter.mp hm
      have hcol' := ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp hcol
      have hb_m : m 0 + m 1 + m 2 + m 3 ≤ b := by
        have h1 := hfit.1; have h2 := hcol'.1
        rw [ExpandedColumns6970.sumGrade] at h1 h2; dsimp [b]; omega
      have hj_m : m 1 + 2 * m 2 + 3 * m 3 ≤ j := by
        have h1 := hfit.2.1; have h2 := hcol'.2.1
        rw [ExpandedColumns6970.sumOld] at h1 h2; dsimp [j]; omega
      have ht_m : m 3 ≤ t := by
        have h1 := hfit.2.2; have h2 := hcol'.2.2.1; dsimp [t]; omega
      rw [Finset.mem_coe]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [K]; omega), ?_⟩
      dsimp only [fib]
      split_ifs
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [b, j, t] at *; omega),
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [b, j, t] at *; omega),
            Finset.mem_range.mpr (by dsimp [b, j, t] at *; omega)⟩⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [b, j, t] at *; omega),
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [b, j, t] at *; omega),
            Finset.mem_range.mpr (by dsimp [b, j, t] at *; omega)⟩⟩
    · intro m1 _ m2 _ heq
      have h3 : m1 3 = m2 3 := congrArg Sigma.fst heq
      have h2 : m1 2 = m2 2 := by simpa using congrArg (fun x => x.2.1) heq
      have h1 : m1 1 = m2 1 := by simpa using congrArg (fun x => x.2.2.1) heq
      have h0 : m1 0 = m2 0 := by simpa using congrArg (fun x => x.2.2.2) heq
      ext i; fin_cases i <;> assumption
  have hdom_split : (dom.card : ℤ) =
      (∑ k ∈ Finset.range n1, ((fib k).card : ℤ)) +
        ∑ k ∈ Finset.Ico n1 K, ((fib k).card : ℤ) := by
    rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_range_add_sum_Ico _ hn1_le]
  have hp1_eq : ∑ k ∈ Finset.range n1, ((fib k).card : ℤ) =
      ((b : ℤ) + 4) * ((b : ℤ) + 3) * ((b : ℤ) + 2) * ((b : ℤ) + 1) / 24 -
        ((b : ℤ) + 4 - (n1 : ℤ)) * ((b : ℤ) + 3 - (n1 : ℤ)) *
          ((b : ℤ) + 2 - (n1 : ℤ)) * ((b : ℤ) + 1 - (n1 : ℤ)) / 24 := by
    have hpt (k : ℕ) (hk : k ∈ Finset.range n1) :
        ((fib k).card : ℤ) =
          (((b : ℤ) + 4 - (k : ℤ)) * ((b : ℤ) + 3 - (k : ℤ)) *
            ((b : ℤ) + 2 - (k : ℤ)) * ((b : ℤ) + 1 - (k : ℤ)) / 24) -
          (((b : ℤ) + 4 - ((k + 1 : ℕ) : ℤ)) * ((b : ℤ) + 3 - ((k + 1 : ℕ) : ℤ)) *
            ((b : ℤ) + 2 - ((k + 1 : ℕ) : ℤ)) * ((b : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)) / 24) := by
      have hklt : k < n1 := Finset.mem_range.mp hk
      have hkb : k ≤ b := by omega
      dsimp only [fib]; rw [if_pos hklt, card_simplex3_le]
      have hbk : ((b - k : ℕ) : ℤ) = (b : ℤ) - (k : ℤ) := by omega
      rw [hbk]
      set x : ℤ := (b : ℤ) + 4 - (k : ℤ)
      obtain ⟨q1, hq1⟩ := twentyfour_dvd_falling4 x
      obtain ⟨q2, hq2⟩ := twentyfour_dvd_falling4 (x - 1)
      obtain ⟨q3, hq3⟩ := six_dvd_falling3 (x - 1)
      have h1 : x * (x - 1) * (x - 2) * (x - 3) = 24 * q1 := hq1
      have h2 : (x - 1) * (x - 2) * (x - 3) * (x - 4) = 24 * q2 := by
        simpa [show (x - 1) - 1 = x - 2 by ring, show (x - 1) - 2 = x - 3 by ring,
               show (x - 1) - 3 = x - 4 by ring] using hq2
      have h3 : (x - 1) * (x - 2) * (x - 3) = 6 * q3 := by
        simpa [show (x - 1) - 1 = x - 2 by ring, show (x - 1) - 2 = x - 3 by ring] using hq3
      have hcast1 : ((b : ℤ) - (k : ℤ) + 3) * ((b : ℤ) - (k : ℤ) + 2) * ((b : ℤ) - (k : ℤ) + 1) =
          (x - 1) * (x - 2) * (x - 3) := by dsimp [x]; ring
      have hcast2 : ((b : ℤ) + 4 - (k : ℤ)) * ((b : ℤ) + 3 - (k : ℤ)) *
          ((b : ℤ) + 2 - (k : ℤ)) * ((b : ℤ) + 1 - (k : ℤ)) =
          x * (x - 1) * (x - 2) * (x - 3) := by dsimp [x]; ring
      have hcast3 : ((b : ℤ) + 4 - ((k + 1 : ℕ) : ℤ)) * ((b : ℤ) + 3 - ((k + 1 : ℕ) : ℤ)) *
          ((b : ℤ) + 2 - ((k + 1 : ℕ) : ℤ)) * ((b : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)) =
          (x - 1) * (x - 2) * (x - 3) * (x - 4) := by push_cast; dsimp [x]; ring
      rw [hcast1, hcast2, hcast3, h1, h2, h3,
        Int.mul_ediv_cancel_left _ (by decide),
        Int.mul_ediv_cancel_left _ (by decide),
        Int.mul_ediv_cancel_left _ (by decide)]
      have htel : x * (x - 1) * (x - 2) * (x - 3) - (x - 1) * (x - 2) * (x - 3) * (x - 4) =
          4 * ((x - 1) * (x - 2) * (x - 3)) := by ring
      linarith only [htel, h1, h2, h3]
    rw [Finset.sum_congr rfl hpt]
    let g (k : ℕ) : ℤ :=
      ((b : ℤ) + 4 - (k : ℤ)) * ((b : ℤ) + 3 - (k : ℤ)) *
        ((b : ℤ) + 2 - (k : ℤ)) * ((b : ℤ) + 1 - (k : ℤ)) / 24
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (g k - g (k + 1)) = g 0 - g m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    simpa [g] using htel n1
  have hp2_le : 8 * ∑ k ∈ Finset.Ico n1 K, ((fib k).card : ℤ) ≤
      (2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2) ^ 2 * ((K : ℤ) - (n1 : ℤ)) +
        (((j : ℤ) + 2) ^ 2 - 6 * (2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2)) * (s1Z K - s1Z n1) +
        (9 * (2 * (b : ℤ) - (j : ℤ) + 2) - 6 * ((j : ℤ) + 2)) * (s2Z K - s2Z n1) +
        9 * (s3Z K - s3Z n1) := by
    rw [Finset.mul_sum]
    have hpt (k : ℕ) (hk : k ∈ Finset.Ico n1 K) :
        8 * ((fib k).card : ℤ) ≤
          (2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2) ^ 2 +
            (((j : ℤ) + 2) ^ 2 - 6 * (2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2)) * (k : ℤ) +
            (9 * (2 * (b : ℤ) - (j : ℤ) + 2) - 6 * ((j : ℤ) + 2)) * ((k : ℤ) ^ 2) +
            9 * ((k : ℤ) ^ 3) := by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      have hjb : j - 3 * k ≤ b - k := by
        dsimp [n1, K] at hk1 hk2; split_ifs at hk1 <;> omega
      have hkb : k ≤ b := by dsimp [K] at hk2; omega
      have hkj : 3 * k ≤ j := by dsimp [K] at hk2; omega
      dsimp only [fib]; rw [if_neg (by omega : ¬ k < n1)]
      have hc := card_strip3_le (b - k) (j - 3 * k) hjb
      refine hc.trans (le_of_eq ?_)
      have hbk : ((b - k : ℕ) : ℤ) = (b : ℤ) - (k : ℤ) := by omega
      have hjk : ((j - 3 * k : ℕ) : ℤ) = (j : ℤ) - 3 * (k : ℤ) := by omega
      rw [hbk, hjk]; ring
    have hsum_le := Finset.sum_le_sum hpt
    have hIco_s1 : ∑ k ∈ Finset.Ico n1 K, (k : ℤ) = s1Z K - s1Z n1 := by
      have := Finset.sum_range_add_sum_Ico (fun t : ℕ => (t : ℤ)) hn1_le
      rw [← s1Z_eq K, ← s1Z_eq n1] at this; omega
    have hIco_s2 : ∑ k ∈ Finset.Ico n1 K, ((k : ℤ) ^ 2) = s2Z K - s2Z n1 := by
      have := Finset.sum_range_add_sum_Ico (fun t : ℕ => ((t : ℤ) ^ 2)) hn1_le
      rw [← s2Z_eq K, ← s2Z_eq n1] at this; omega
    have hIco_s3 : ∑ k ∈ Finset.Ico n1 K, ((k : ℤ) ^ 3) = s3Z K - s3Z n1 := by
      have := Finset.sum_range_add_sum_Ico (fun t : ℕ => ((t : ℤ) ^ 3)) hn1_le
      rw [← s3Z_eq K, ← s3Z_eq n1] at this; omega
    have hcard_Ico : (((Finset.Ico n1 K).card : ℕ) : ℤ) = (K : ℤ) - (n1 : ℤ) := by
      rw [Nat.card_Ico]; omega
    refine hsum_le.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hIco_s1, hIco_s2, hIco_s3, hcard_Ico]
    ring
  have hp2_div : ∑ k ∈ Finset.Ico n1 K, ((fib k).card : ℤ) ≤
      ((2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2) * ((j : ℤ) + 2) * ((K : ℤ) - (n1 : ℤ)) +
        (((j : ℤ) + 2) * ((j : ℤ) + 2) - 6 * (2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2)) * (s1Z K - s1Z n1) +
        (9 * (2 * (b : ℤ) - (j : ℤ) + 2) - 6 * ((j : ℤ) + 2)) * (s2Z K - s2Z n1) +
        9 * (s3Z K - s3Z n1)) / 8 := by
    apply Int.le_ediv_of_mul_le (by decide : (0 : ℤ) < 8)
    have hsq : ((j : ℤ) + 2) ^ 2 = ((j : ℤ) + 2) * ((j : ℤ) + 2) := sq _
    rw [hsq] at hp2_le
    linarith only [hp2_le]
  have hdom_le : (dom.card : ℤ) ≤ fastBoxUBZ B J T := by
    rw [hdom_split]
    unfold fastBoxUBZ
    dsimp only [b, j, t, K, n1] at *
    have hsub1 : ((b : ℤ) + 4 - (n1 : ℤ) - 1) = (b : ℤ) + 3 - (n1 : ℤ) := by ring
    have hsub2 : ((b : ℤ) + 4 - (n1 : ℤ) - 2) = (b : ℤ) + 2 - (n1 : ℤ) := by ring
    have hsub3 : ((b : ℤ) + 4 - (n1 : ℤ) - 3) = (b : ℤ) + 1 - (n1 : ℤ) := by ring
    have ha1 : ((b : ℤ) + 4 - 1) = (b : ℤ) + 3 := by ring
    have ha2 : ((b : ℤ) + 4 - 2) = (b : ℤ) + 2 := by ring
    have ha3 : ((b : ℤ) + 4 - 3) = (b : ℤ) + 1 := by ring
    rw [hsub1, hsub2, hsub3, ha1, ha2, ha3, ← hp1_eq]
    linarith only [hp2_div]
  have hfinal_z : (ExpandedGateBox6970.ambCount B J T : ℤ) ≤ fastBoxUBZ B J T :=
    (Nat.cast_le.mpr hcard_le).trans hdom_le
  unfold fastBoxUB
  omega

/-! ### Exact `tiltedSurface` Linearity & `QTree77` Checker (`6` Schedules, `335` Boxes, `3,432` Leaves) -/

abbrev taylorLen77 : ℕ := K1_13.taylorLength

private inductive PolyDeg4 : ℕ → (ℤ → ℤ → ℤ → ℤ → ℤ) → Prop where
  | const (n : ℕ) (c : ℤ) : PolyDeg4 n (fun _ _ _ _ => c)
  | add {n f g} : PolyDeg4 n f → PolyDeg4 n g → PolyDeg4 n (fun b j t h => f b j t h + g b j t h)
  | cmul {n} (c : ℤ) {f} : PolyDeg4 n f → PolyDeg4 n (fun b j t h => c * f b j t h)
  | mulB {n f} : PolyDeg4 n f → PolyDeg4 (n + 1) (fun b j t h => b * f b j t h)
  | mulJ {n f} : PolyDeg4 n f → PolyDeg4 (n + 1) (fun b j t h => j * f b j t h)
  | mulT {n f} : PolyDeg4 n f → PolyDeg4 (n + 1) (fun b j t h => t * f b j t h)
  | mulH {n f} : PolyDeg4 n f → PolyDeg4 (n + 1) (fun b j t h => h * f b j t h)

private theorem PolyDeg4.mono {m n : ℕ} {f : ℤ → ℤ → ℤ → ℤ → ℤ} (hmn : m ≤ n)
    (hf : PolyDeg4 m f) : PolyDeg4 n f := by
  induction hf generalizing n with
  | const _ c => exact .const n c
  | add _ _ ih1 ih2 => exact .add (ih1 hmn) (ih2 hmn)
  | cmul c _ ih => exact .cmul c (ih hmn)
  | mulB _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .mulB (ih (by omega))
  | mulJ _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .mulJ (ih (by omega))
  | mulT _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .mulT (ih (by omega))
  | mulH _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .mulH (ih (by omega))

/-! ### Exact `O(1)`-Flat + Pure-`Nat` Taper Verification of All `335` Boxes & `6` Schedules -/

end Subcase2cCert

/-! ## Section 4B: `Subcase2cPool` — Checker Soundness, PR #714 Generic Layers, & Global Pool Bound -/

section Subcase2cPool

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox Contact extend embed OrderAt atJet indexDegree)
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open K1_13_6 (GeoJets GenericField GeoField genericCoeffs toGeneric separant partialFlow flowNumerator
  intersectionIdeal divisorIdeal cycleLength CanonicalChart Invariant markIdeal)
open ExpandedColumns6970 (jetColumns jetExponents)
open scoped BigOperators

theorem jetColumns_card_77 : ExpandedColumns6970.jetColumns.card = 427286700047 :=
  ExpandedShape6970.jet_count

/-! ### 4B.2 PR #714 Generic-Field Layer Filtration & `cofactor_rank_generic` -/

private def jetWeight77 (m : JetExp) : ℕ :=
  m.sum (fun i a => (bankDegree6977 - i.val) * a)

private def bankSub77 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | PR714BankRow77 w T P}
  zero_mem' := by
    refine ⟨⟨by simp [shape], by simp [shape, indexDegree], by simp [shape]⟩,
      fun m hm => by simp at hm, fun m hm => by simp at hm, fun i S _ => by simp [atJet]⟩
  add_mem' {P Q} hP hQ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_add P Q).trans (max_le hP.1.1 hQ.1.1)
    · change indexDegree (P + Q) ≤ 1679
      unfold indexDegree
      refine Finset.sup_le fun m hm => ?_
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmP | hmQ
      · exact (Finset.le_sup (f := fun m : JetExp => m.sum fun i a => i.val * a) hmP).trans hP.1.2.1
      · exact (Finset.le_sup (f := fun m : JetExp => m.sum fun i a => i.val * a) hmQ).trans hQ.1.2.1
    · exact (MvPolynomial.degreeOf_add_le 3 P Q).trans (max_le hP.1.2.2 hQ.1.2.2)
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have hdeg (R : Row 4) (hR : PR714TrueWeight77 R T) : (R.coeff m).natDegree + jetWeight77 m ≤ T ∨ R.coeff m = 0 := by
        by_cases h : m ∈ R.support
        · exact Or.inl (hR m h)
        · exact Or.inr (MvPolynomial.notMem_support_iff.mp h)
      have hp := hdeg P hP.2.1; have hq := hdeg Q hQ.2.1
      change ((P.coeff m) + (Q.coeff m)).natDegree + jetWeight77 m ≤ T
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact (Nat.add_le_add_right (Polynomial.natDegree_add_le _ _) _).trans (by omega)
      · rw [hq, add_zero]; exact hp
      · rw [hp, zero_add]; exact hq
      · exfalso; exact (MvPolynomial.mem_support_iff.mp hm) (by simp [hp, hq])
    · intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hP.2.2.1 m h
      · exact hQ.2.2.1 m h
    · intro i S hS
      change (Polynomial.X - Polynomial.C (embed (node i))) ^ 3000 ∣ atJet (P + Q) S
      rw [atJet, map_add]; exact dvd_add (hP.2.2.2 i S hS) (hQ.2.2.2 i S hS)
  smul_mem' c P hP := by
    have hsmul : c • P = MvPolynomial.C (Polynomial.C c) * P := by
      ext m k; simp [MvPolynomial.coeff_C_mul]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · refine Finset.sup_le fun m hm => ?_
      exact (MvPolynomial.le_totalDegree (MvPolynomial.support_smul hm)).trans hP.1.1
    · change indexDegree (c • P) ≤ ExpandedPrimary6970.primaryBox.j
      rw [K1_13_1.indexDegree_eq]
      refine Finset.sup_le fun m hm => ?_
      have hP' : MvPolynomial.weightedTotalDegree (fun i : Fin 4 => i.val) P ≤ ExpandedPrimary6970.primaryBox.j := by
        rw [← K1_13_1.indexDegree_eq]; exact hP.1.2.1
      exact (MvPolynomial.le_weightedTotalDegree _ (MvPolynomial.support_smul hm)).trans hP'
    · change (c • P).degreeOf 3 ≤ ExpandedPrimary6970.primaryBox.t
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      exact (MvPolynomial.le_degreeOf_of_mem_support 3 (MvPolynomial.support_smul hm)).trans hP.1.2.2
    · intro m hm
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff m)) _).trans
        (hP.2.1 m (MvPolynomial.support_smul hm))
    · intro m hm; exact hP.2.2.1 m (MvPolynomial.support_smul hm)
    · intro i S hS
      change (Polynomial.X - Polynomial.C (embed (node i))) ^ 3000 ∣ atJet (c • P) S
      rw [hsmul, atJet, map_mul, MvPolynomial.eval_C]
      exact dvd_mul_of_dvd_right (hP.2.2.2 i S hS) _

private def wideCoeffArray77 (T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[Polynomial Geom] Polynomial Geom).restrictScalars Geom)

private instance finiteBank77 (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub77 w T) := by
  classical
  let f : bankSub77 w T →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
    (wideCoeffArray77 T).comp (bankSub77 w T).subtype
  apply Module.Finite.of_injective f
  intro P Q h
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hz : f (P - Q) = 0 := by rw [map_sub f P Q, h, sub_self]
  apply MvPolynomial.ext
  intro m
  change ((P - Q).val).coeff m = 0
  by_contra hnz
  have hm := MvPolynomial.mem_support_iff.mpr hnz
  have hT : (((P - Q).val).coeff m).natDegree ≤ T :=
    (Nat.le_add_right _ _).trans ((P - Q).property.2.1 m hm)
  let u : Fin 4 → Fin 4025 := fun i => ⟨m i, Nat.lt_succ_of_le <|
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
      (((P - Q).val).degreeOf_le_totalDegree i).trans (P - Q).property.1.1⟩
  apply hnz
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k < T + 1
  · have hval := congrFun hz (u, ⟨k, hk⟩)
    change (((P - Q).val).coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
    have hum : (fun i => (u i).val) = Finsupp.equivFunOnFinite m := rfl
    rw [hum, Finsupp.equivFunOnFinite.symm_apply_apply m] at hval
    exact hval
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem pr714_order_of_contact_77 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ pr714Cutoff77)
    (hw : PR714TrueWeight77 P T) (hc : Contact w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6977)
    {H : Finset I} (hH : agreement6977 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (PR714RequiredOrder77 T) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  let L : Polynomial Geom := ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i))
  have hLmonic : L.Monic := Polynomial.monic_prod_of_monic A _ fun i _ => Polynomial.monic_X_sub_C (x i)
  have hLdeg : L.natDegree = A.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)]
    simp [Polynomial.natDegree_X_sub_C]
  apply K1_13_3_1.order_of_locator_lines P S L hLmonic.ne_zero
  intro V hV j hj
  let U := L * V
  have hU : U.natDegree ≤ agreement6977 + 3 :=
    Polynomial.natDegree_mul_le.trans (by rw [hLdeg, hA]; exact Nat.add_le_add_left hV _)
  let Q := K1_13_3_1.line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ 3000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = K1_13_3_1.line P S U from rfl, K1_13_3_1.eval_line]
    apply hc
    have hL0 : L.eval (x i) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have hU0 : U.eval (x i) = 0 := by simp [U, hL0]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hj' : j ≤ (pr714Cutoff77 - T) / pr714Width77 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (pr714Cutoff77 - T) pr714Width77
  rw [Nat.mul_comm _ pr714Width77] at hq
  have hjle : T + pr714Width77 * j ≤ pr714Cutoff77 := by
    calc T + pr714Width77 * j ≤ T + pr714Width77 * ((pr714Cutoff77 - T) / pr714Width77) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left pr714Width77 hj') T
      _ ≤ T + (pr714Cutoff77 - T) := Nat.add_le_add_left hq T
      _ = pr714Cutoff77 := Nat.add_sub_of_le hT
  have hline : (Q.coeff j).natDegree ≤ T + pr714Width77 * j := by
    dsimp only [Q]
    unfold K1_13_3_1.line
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hprod_deg : ((∏ i : Fin 4, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
        Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff j).natDegree ≤
        m.sum (fun i a => (bankDegree6977 - i.val) * a) + pr714Width77 * j := by
      -- Every monomial of degree `j` in `X` selects `j` copies of `hasseDeriv i U` (deg ≤ agreement6977 + 3 - i)
      -- and the rest `hasseDeriv i S` (deg ≤ bankDegree6977 - i); each swap increases deg by ≤ agreement6977 + 3 - bankDegree6977 = pr714Width77!
      have hgen : ∀ (s : Finset (Fin 4)) (k : ℕ),
          ((∏ i ∈ s, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
            Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff k).natDegree ≤
            (∑ i ∈ s, (bankDegree6977 - i.val) * m i) + pr714Width77 * k := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro k
          by_cases hk : k = 0
          · subst hk; simp
          · simp [Polynomial.coeff_one, hk]
        | insert a s ha ih =>
          intro k
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul]
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro p hp
          have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
          have hpow : ∀ (e r : ℕ),
              (((Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X) ^ e).coeff r).natDegree ≤
                (bankDegree6977 - a.val) * e + pr714Width77 * r := by
            intro e
            induction e with
            | zero =>
              intro r
              by_cases hr : r = 0
              · subst hr; simp
              · simp [Polynomial.coeff_one, hr]
            | succ e ihe =>
              intro r
              set base := Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X
              have hS' : (Polynomial.hasseDeriv a.val S).natDegree ≤ bankDegree6977 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le S a.val).trans (Nat.sub_le_sub_right hS a.val)
              have hU' : (Polynomial.hasseDeriv a.val U).natDegree ≤ agreement6977 + 3 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le U a.val).trans (Nat.sub_le_sub_right hU a.val)
              have hsplit : base ^ (e + 1) =
                  base ^ e * Polynomial.C (Polynomial.hasseDeriv a.val S) +
                  (base ^ e * Polynomial.X) * Polynomial.C (Polynomial.hasseDeriv a.val U) := by
                rw [pow_succ]; dsimp only [base]; ring
              rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · refine Polynomial.natDegree_mul_le.trans ?_
                have := ihe r; rw [Nat.mul_succ]; omega
              · cases r with
                | zero => simp [Polynomial.coeff_mul_X_zero]
                | succ r' =>
                  rw [Polynomial.coeff_mul_X]
                  refine Polynomial.natDegree_mul_le.trans ?_
                  have := ihe r'
                  have hwa : agreement6977 + 3 - a.val ≤ (bankDegree6977 - a.val) + pr714Width77 := by
                    have : a.val < 4 := a.isLt; unfold pr714Width77 agreement6977 bankDegree6977; omega
                  rw [Nat.mul_succ, Nat.mul_succ]; omega
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := hpow (m a) p.1
          have h2 := ih p.2
          calc _ ≤ ((bankDegree6977 - a.val) * m a + pr714Width77 * p.1) +
                ((∑ i ∈ s, (bankDegree6977 - i.val) * m i) + pr714Width77 * p.2) := Nat.add_le_add h1 h2
            _ = ((bankDegree6977 - a.val) * m a + ∑ i ∈ s, (bankDegree6977 - i.val) * m i) +
                pr714Width77 * (p.1 + p.2) := by ring
            _ = _ := by rw [hp_eq]
      have hfin := hgen Finset.univ j
      have hsum_eq : ∑ i : Fin 4, (bankDegree6977 - i.val) * m i = m.sum (fun i a => (bankDegree6977 - i.val) * a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rwa [hsum_eq] at hfin
    refine Polynomial.natDegree_mul_le.trans ?_
    have hwm : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T := hw m hm
    exact (Nat.add_le_add_left hprod_deg (P.coeff m).natDegree).trans (by omega)
  have hdegree : (Q.coeff j).natDegree < 3000 * A.card := by
    rw [hA]
    exact (hline.trans hjle).trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact K1_13_3_1.line_contacts_zero Q A x hx 3000 hcontact j hdegree

private theorem pr714_symbol_families_77 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, pr714SourceRank77 ≤ ∑ T ∈ Finset.range (pr714Cutoff77 + 1), r T ∧
      ∀ T ≤ pr714Cutoff77, ∃ e : Fin (r T) → Row 4,
        (∀ i, PR714BankRow77 w T (e i)) ∧
        LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i)) := by
  classical
  let symLin : Row 4 →ₗ[Geom] K1_13_3.Symbol :=
    { toFun := K1_13_3.symbolAt x
      map_add' := map_add (K1_13_3.symbolAt x)
      map_smul' := fun c P => by
        change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
          c • MvPolynomial.map (Polynomial.evalRingHom x) P
        ext m; simp [MvPolynomial.coeff_map, Polynomial.eval_smul] }
  let bankEval (T : ℕ) : bankSub77 w T →ₗ[Geom] K1_13_3.Symbol := symLin.comp (bankSub77 w T).subtype
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  have hlinDeg : linF.natDegree = 1 := Polynomial.natDegree_X_sub_C x
  have hsupp (P : Row 4) : (MvPolynomial.C linF * P).support = P.support := by
    ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero, hlinNe, false_or]
  have hdiv (P : Row 4) (h0 : K1_13_3.symbolAt x P = 0) : ∃ Q : Row 4, MvPolynomial.C linF * Q = P := by
    have hdvd (m : JetExp) : linF ∣ P.coeff m := by
      rw [show linF = Polynomial.X - Polynomial.C x from rfl, Polynomial.dvd_iff_isRoot]
      simpa [K1_13_3.symbolAt, MvPolynomial.coeff_map] using congrArg (fun R : K1_13_3.Symbol => R.coeff m) h0
    choose q hq using hdvd
    refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (q m), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp [hq m]
      · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
      · intro h'; exact (h' hm).elim
    · rw [Finset.sum_eq_zero (fun n hn => by
        have hnm : n ≠ m := fun e => hm (e ▸ hn); simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
      exact (MvPolynomial.notMem_support_iff.mp hm).symm
  have hmul_iff (T : ℕ) (P : Row 4) :
      PR714BankRow77 w (T + 1) (MvPolynomial.C linF * P) ↔ PR714BankRow77 w T P := by
    have hshape : shape (MvPolynomial.C linF * P) = shape P := by
      unfold shape indexDegree
      simp only [MvPolynomial.totalDegree_eq, MvPolynomial.weightedTotalDegree, MvPolynomial.degreeOf_eq_sup, hsupp]
    constructor
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape ▸ hb, ?_, fun m hm => hj m ((hsupp P).symm ▸ hm), ?_⟩
      · intro m hm
        have h := hw m ((hsupp P).symm ▸ hm)
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm), hlinDeg] at h
        omega
      · intro i S hS
        have hci := hc i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C] at hci
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C (embed (node i))) ^ 3000) linF := by
          apply IsCoprime.pow_left
          have hne : x - embed (node i) ≠ 0 := sub_ne_zero.mpr (hx i)
          refine ⟨Polynomial.C (x - embed (node i))⁻¹, -Polynomial.C (x - embed (node i))⁻¹, ?_⟩
          have h1 : (Polynomial.X - Polynomial.C (embed (node i))) - linF =
              Polynomial.C (x - embed (node i)) := by
            dsimp [linF]; rw [map_sub]; ring
          calc Polynomial.C (x - embed (node i))⁻¹ * (Polynomial.X - Polynomial.C (embed (node i))) +
                -Polynomial.C (x - embed (node i))⁻¹ * linF
              = Polynomial.C (x - embed (node i))⁻¹ *
                  ((Polynomial.X - Polynomial.C (embed (node i))) - linF) := by ring
            _ = Polynomial.C (x - embed (node i))⁻¹ * Polynomial.C (x - embed (node i)) := by rw [h1]
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
        exact hcop.dvd_of_dvd_mul_left hci
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape.symm ▸ hb, ?_, fun m hm => hj m ((hsupp P) ▸ hm), ?_⟩
      · intro m hm
        have hm' : m ∈ P.support := (hsupp P) ▸ hm
        have h := hw m hm'
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm'), hlinDeg]
        omega
      · intro i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C]
        exact dvd_mul_of_dvd_right (hc i S hS) _
  have hker0 : LinearMap.ker (bankEval 0) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro P hP
    obtain ⟨Q, hQ⟩ := hdiv P.val hP
    apply Subtype.ext; change P.val = 0; rw [← hQ]
    suffices Q = 0 by simp [this]
    apply MvPolynomial.ext; intro m; by_contra hnz
    have hm : m ∈ P.val.support := by rw [← hQ, hsupp]; exact MvPolynomial.mem_support_iff.mpr hnz
    have h := P.property.2.1 m hm
    rw [← hQ, MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe hnz, hlinDeg] at h
    omega
  have hkerS (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval (T + 1))) =
      Module.finrank Geom (bankSub77 w T) := by
    have h0 : K1_13_3.symbolAt x (MvPolynomial.C linF) = 0 := by
      simp only [K1_13_3.symbolAt, linF, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    let mulR : Row 4 →ₗ[Geom] Row 4 :=
      { toFun := fun P => MvPolynomial.C linF * P
        map_add' := fun P Q => mul_add _ _ _
        map_smul' := fun c P => by
          simp only [RingHom.id_apply]
          apply MvPolynomial.ext; intro m
          simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Polynomial.smul_eq_C_mul]
          ring }
    have hker_mem (P : bankSub77 w T) :
        (⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩ : bankSub77 w (T + 1)) ∈
          LinearMap.ker (bankEval (T + 1)) := by
      rw [LinearMap.mem_ker]
      dsimp only [bankEval, symLin, mulR, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, h0, zero_mul]
    let L : bankSub77 w T →ₗ[Geom] LinearMap.ker (bankEval (T + 1)) :=
      { toFun := fun P => ⟨⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩, hker_mem P⟩
        map_add' := fun P Q => Subtype.ext (Subtype.ext (mulR.map_add P.val Q.val))
        map_smul' := fun c P => Subtype.ext (Subtype.ext (mulR.map_smul c P.val)) }
    have hL : Function.Bijective L := by
      have hnz : (MvPolynomial.C linF : Row 4) ≠ 0 := by simpa [MvPolynomial.C_eq_zero] using hlinNe
      constructor
      · intro P Q h
        apply Subtype.ext
        have heq := congrArg (fun V : LinearMap.ker (bankEval (T + 1)) => V.val.val) h
        change MvPolynomial.C linF * P.val = MvPolynomial.C linF * Q.val at heq
        exact mul_left_cancel₀ hnz heq
      · intro P
        have h : K1_13_3.symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
        obtain ⟨Q, hQ⟩ := hdiv P.val.val h
        have hmem : PR714BankRow77 w (T + 1) (MvPolynomial.C linF * Q) := by
          rw [hQ]; exact P.val.property
        refine ⟨⟨Q, (hmul_iff T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
    exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub77 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub77 w 0) (V₂ := K1_13_3.Symbol) (bankEval 0)
        rw [hker0, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub77 w (T + 1)) (V₂ := K1_13_3.Symbol) (bankEval (T + 1))
        rw [hkerS, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := pr714_primary_rank_77 w
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub77 w pr714Cutoff77)) :=
      LinearIndependent.of_comp (bankSub77 w pr714Cutoff77).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => K1_13_3.symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

private theorem orderAt_C_mul {n : ℕ} (c : Polynomial Geom) (P : Row n) (S : Polynomial Geom) {r : ℕ}
    (h : OrderAt P S r) : OrderAt (MvPolynomial.C c * P) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (MvPolynomial.C c * P) S = MvPolynomial.C c * K1_13.shiftJet P S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [hsh] at hm
  have hm' : m ∈ (K1_13.shiftJet P S).support := by
    apply MvPolynomial.mem_support_iff.mpr; intro h0
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact h m hm'

private theorem orderAt_add {n : ℕ} {P Q : Row n} {S : Polynomial Geom} {r : ℕ}
    (hP : OrderAt P S r) (hQ : OrderAt Q S r) : OrderAt (P + Q) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (P + Q) S = K1_13.shiftJet P S + K1_13.shiftJet Q S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_add]
  rw [hsh] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private theorem orderAt_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Row n) (S : Polynomial Geom) {r : ℕ}
    (h : ∀ i ∈ s, OrderAt (f i) S r) : OrderAt (∑ i ∈ s, f i) S r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp [K1_13.shiftJet] at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderAt_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem linearIndependent_generic_of_symbolAt {r : ℕ} (x : Geom) (e : Fin r → Row 4)
    (hli : LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i))) :
    LinearIndependent GenericField (fun i => MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push_neg at hne
  -- Clear denominators of `c : Fin r → GenericField` into `p : Fin r → Polynomial Geom`!
  have hex_frac (i : Fin r) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
      c i = IsLocalization.mk' GenericField num den := by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
    exact ⟨num, den, h.symm⟩
  choose num den hden using hex_frac
  let D : Polynomial Geom := ∏ i : Fin r, (den i).1
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
  let p (i : Fin r) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
  have hp_eq (i : Fin r) : algebraMap (Polynomial Geom) GenericField (p i) =
      algebraMap (Polynomial Geom) GenericField D * c i := by
    rw [hden i]
    have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
      (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
    have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
        (nonZeroDivisors.ne_zero (den i).2)
    apply mul_right_cancel₀ hden_ne
    calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
        = algebraMap (Polynomial Geom) GenericField (num i) *
            (algebraMap (Polynomial Geom) GenericField (den i).1 *
              algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
          simp only [p, map_mul]; ring
      _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
          rw [← map_mul, ← hD_split]
      _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
            IsLocalization.mk' GenericField (num i) (den i)) := by
          rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
      _ = _ := by ring
  have hsum_row : ∑ i : Fin r, MvPolynomial.C (p i) * e i = 0 := by
    apply MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
    rw [map_zero, map_sum]
    have hterm (i : Fin r) : MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (MvPolynomial.C (p i) * e i) =
        MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) *
          (c i • MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i)) := by
      rw [map_mul, MvPolynomial.map_C, hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, hc, mul_zero]
  have hp_ne : ∃ i : Fin r, p i ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, fun h0 => hi ?_⟩
    have := hp_eq i
    rw [h0, map_zero] at this
    have hDa : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
    exact (mul_eq_zero.mp this.symm).resolve_left hDa
  -- Divide out the minimum multiplicity of `(X - x)` across all nonzero `p i`!
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  let nz := Finset.univ.filter fun i : Fin r => p i ≠ 0
  have hnz_ne : nz.Nonempty := by obtain ⟨i, hi⟩ := hp_ne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let mult (q : Polynomial Geom) : ℕ := q.rootMultiplicity x
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image nz (fun i => mult (p i)) hnz_ne
  set k := mult (p i₀)
  have hdvd (i : Fin r) : linF ^ k ∣ p i := by
    by_cases h0 : p i = 0
    · rw [h0]; exact dvd_zero _
    · have hk : k ≤ (p i).rootMultiplicity x := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      exact (pow_dvd_pow linF hk).trans (Polynomial.pow_rootMultiplicity_dvd (p i) x)
  choose q hq using hdvd
  have hsum_q : ∑ i : Fin r, MvPolynomial.C (q i) * e i = 0 := by
    have hpow_ne : (MvPolynomial.C (linF ^ k) : Row 4) ≠ 0 := by
      simpa [MvPolynomial.C_eq_zero] using pow_ne_zero k hlinNe
    apply mul_left_cancel₀ hpow_ne
    rw [mul_zero, Finset.mul_sum]
    convert hsum_row using 2 with i
    rw [← mul_assoc, ← MvPolynomial.C_mul, ← hq i]
  have hqi0 : (q i₀).eval x ≠ 0 := by
    intro hroot
    have hlin_dvd : linF ∣ q i₀ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hpow1 : linF ^ (k + 1) ∣ p i₀ := by
      rw [hq i₀, pow_succ]; exact mul_dvd_mul_left (linF ^ k) hlin_dvd
    have hp0 : p i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    have hle := (Polynomial.le_rootMultiplicity_iff hp0).mpr hpow1
    dsimp [k, mult] at hle
    omega
  have hsym0 : ∑ i : Fin r, ((q i).eval x) • K1_13_3.symbolAt x (e i) = 0 := by
    have h0 := congrArg (K1_13_3.symbolAt x) hsum_q
    rw [map_zero, map_sum] at h0
    convert h0 using 2 with i
    rw [map_mul, MvPolynomial.smul_eq_C_mul]
    congr 1
    simp [K1_13_3.symbolAt, MvPolynomial.map_C]
  exact hqi0 (Fintype.linearIndependent_iff.mp hli (fun i => (q i).eval x) hsym0 i₀)

/-- PR #714 Generic-Field layer filtration at `69.77`: gives `d : ℕ → ℕ` with
    `pr714LayerNeed77 ≤ ∑ r ∈ Icc 1 11670, d r`, `∀ r, d r ≤ 427286700047`, and for each `r ∈ Icc 1 11670`,
    a `GenericField`-subspace `U r ⊆ restrictSupport GenericField jetColumns` of dimension `d r`
    whose nonzero elements clear denominators to `Row 4` polynomials of `OrderAt ≥ r`! -/
theorem pr714_generic_layers_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) :
    ∃ (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField)),
      pr714LayerNeed77 ≤ ∑ r ∈ Finset.Icc 1 11670, d r ∧
      (∀ r, d r ≤ 427286700047) ∧
      ∀ r ∈ Finset.Icc 1 11670,
        Module.finrank GenericField (U r) = d r ∧
        (∀ P ∈ U r, P.support ⊆ jetColumns) ∧
        ∀ P ∈ U r, P ≠ 0 →
          ∃ Q : Row 4, Q ≠ 0 ∧ Q.support = P.support ∧
            (∃ c : Polynomial Geom, c ≠ 0 ∧
              MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) Q =
                MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) ∧
            (∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r) := by
  classical
  let used : Finset Geom := Finset.univ.image fun i : I => embed (node i)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset used
  have hx' : ∀ i : I, x ≠ embed (node i) := fun i h =>
    hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  obtain ⟨rT, hsumT, heT⟩ := pr714_symbol_families_77 w x hx'
  -- Group T ∈ [0 .. pr714Cutoff77] by residue `u = (pr714Cutoff77 - T) % pr714Width77`!
  -- Generalize `N, W, R` so Lean never reduces `Finset.range 538986000` in `whnf`!
  have hpart_gen : ∀ (N W R : ℕ), 0 < W → N / W + 1 ≤ R →
      ∑ T ∈ Finset.range (N + 1), rT T ≤
      ∑ u ∈ Finset.range W, ∑ r ∈ Finset.Icc 1 R,
        (if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0) := by
    intro N W R hW hR
    let phi (T : ℕ) : ℕ × ℕ := ((N - T) % W, (N - T) / W + 1)
    let valG (u r : ℕ) : ℕ := if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0
    have hmaps : ∀ T ∈ Finset.range (N + 1), phi T ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R) := by
      intro T hT
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [phi]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW),
        Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩⟩
      have : (N - T) / W ≤ N / W := Nat.div_le_div_right (by omega)
      omega
    have hinj : Set.InjOn phi (Finset.range (N + 1) : Set ℕ) := by
      intro T1 h1 T2 h2 heq
      have h1le : T1 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h1); omega
      have h2le : T2 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h2); omega
      have hm : (N - T1) % W = (N - T2) % W := congrArg Prod.fst heq
      have hd : (N - T1) / W = (N - T2) / W := by
        have := congrArg Prod.snd heq; dsimp only [phi] at this; omega
      have h1' := Nat.div_add_mod (N - T1) W
      have h2' := Nat.div_add_mod (N - T2) W
      rw [hd, hm] at h1'
      omega
    have hval_phi (T : ℕ) (hT : T ∈ Finset.range (N + 1)) : valG (phi T).1 (phi T).2 = rT T := by
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [valG, phi]
      have hdm : ((N - T) / W) * W + (N - T) % W = N - T := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (N - T) W
      have hsub1 : (N - T) / W + 1 - 1 = (N - T) / W := rfl
      rw [hsub1, hdm, if_pos (by omega), show N - (N - T) = T by omega]
    rw [← Finset.sum_product']
    calc ∑ T ∈ Finset.range (N + 1), rT T
        = ∑ T ∈ Finset.range (N + 1), valG (phi T).1 (phi T).2 :=
            Finset.sum_congr rfl fun T hT => (hval_phi T hT).symm
      _ = ∑ p ∈ (Finset.range (N + 1)).image phi, valG p.1 p.2 :=
            (Finset.sum_image (f := fun p : ℕ × ℕ => valG p.1 p.2) hinj).symm
      _ ≤ ∑ p ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R), valG p.1 p.2 :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
  let Tof (u r : ℕ) : ℕ := pr714Cutoff77 - ((r - 1) * pr714Width77 + u)
  let val (u r : ℕ) : ℕ :=
    if (r - 1) * pr714Width77 + u ≤ pr714Cutoff77 then rT (Tof u r) else 0
  have hpart : ∑ T ∈ Finset.range (pr714Cutoff77 + 1), rT T ≤
      ∑ u ∈ Finset.range pr714Width77, ∑ r ∈ Finset.Icc 1 11670, val u r :=
    hpart_gen pr714Cutoff77 pr714Width77 11670
      (by norm_num [pr714Width77]) (by norm_num [pr714Cutoff77, pr714Width77])
  have hex_u : ∃ u ∈ Finset.range pr714Width77,
      pr714LayerNeed77 ≤ ∑ r ∈ Finset.Icc 1 11670, val u r := by
    by_contra hno; push_neg at hno
    have hlt : ∑ u ∈ Finset.range pr714Width77, ∑ r ∈ Finset.Icc 1 11670, val u r ≤
        pr714Width77 * (pr714LayerNeed77 - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range pr714Width77, (pr714LayerNeed77 - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = pr714Width77 * (pr714LayerNeed77 - 1) := by simp
    have hgt := pr714_ceil_gt_77
    omega
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < pr714Width77 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 11670 then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 11670)
      (hle : (r - 1) * pr714Width77 + u₀ ≤ pr714Cutoff77) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; rw [if_pos hr, if_pos hle]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 11670 then
      if hle : (r - 1) * pr714Width77 + u₀ ≤ pr714Cutoff77 then
        Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; rw [if_pos hr, if_neg hle]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; rw [if_neg hr]); omega)
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let U (r : ℕ) : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    Submodule.span GenericField (Set.range (fun i : Fin (d r) => toG (rowGen r i)))
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 11670) (i : Fin (d r)) :
      PR714BankRow77 w (Tof u₀ r) (rowGen r i) ∧ (r - 1) * pr714Width77 + u₀ ≤ pr714Cutoff77 := by
    have hle : (r - 1) * pr714Width77 + u₀ ≤ pr714Cutoff77 := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; rw [if_pos hr, if_neg h]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; rw [dif_pos hr, dif_pos hle]
    exact (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 11670) :
      LinearIndependent GenericField (fun i : Fin (d r) => toG (rowGen r i)) := by
    by_cases hle : (r - 1) * pr714Width77 + u₀ ≤ pr714Cutoff77
    · apply linearIndependent_generic_of_symbolAt x
      have hspec := (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).2
      have heq : (fun i : Fin (d r) => K1_13_3.symbolAt x (rowGen r i)) =
          (fun j => K1_13_3.symbolAt x (Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) j)) ∘
            (Fin.cast (hd_eq r hr hle)) := by
        funext i; dsimp only [rowGen, Function.comp]; rw [dif_pos hr, dif_pos hle]
      rw [heq]
      exact hspec.comp _ (Fin.cast_injective _)
    · have hd0 : d r = 0 := by dsimp only [d, val]; rw [if_pos hr, if_neg hle]
      rw [Fintype.linearIndependent_iff]; intro g _ i; exfalso; have := i.isLt; omega
  have hsupp_gen (r : ℕ) (hr : r ∈ Finset.Icc 1 11670) (P : MvPolynomial (Fin 4) GenericField) (hP : P ∈ U r) :
      P.support ⊆ jetColumns := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨i, rfl⟩ m hm
      have hm' : m ∈ (rowGen r i).support := MvPolynomial.support_map_subset _ _ hm
      exact ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr ((hrow_props r hr i).1.2.2.1 m hm')
    · intro m hm; simp at hm
    · intro a b _ _ ha hb m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha ·) (hb ·)
    · intro c a _ ha m hm
      exact ha (MvPolynomial.support_smul hm)
  refine ⟨d, U, ?_, ?_, ?_⟩
  · refine hsum_u₀.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r hr => (if_pos hr).symm
  · intro r
    by_cases hr : r ∈ Finset.Icc 1 11670
    · let W := MvPolynomial.restrictSupport GenericField (jetColumns : Set JetExp)
      have hleW : U r ≤ W := fun P hP => (MvPolynomial.mem_restrictSupport_iff GenericField).mpr
        fun m hm => hsupp_gen r hr P hP hm
      letI : Module.Finite GenericField W := MvPolynomial.restrictSupport_finite jetColumns.finite_toSet
      have hfin : Module.finrank GenericField (U r) ≤ Module.finrank GenericField W :=
        Submodule.finrank_mono hleW
      rw [MvPolynomial.finrank_restrictSupport_finset, jetColumns_card_77] at hfin
      have hdim : Module.finrank GenericField (U r) = d r := by
        rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin]
      omega
    · dsimp only [d]; rw [if_neg hr]; exact Nat.zero_le _
  · intro r hr
    refine ⟨by rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin], hsupp_gen r hr, ?_⟩
    intro P hP hPne
    rw [Submodule.mem_span_range_iff_exists_fun] at hP
    obtain ⟨c, hc⟩ := hP
    -- Clear denominators of `c : Fin (d r) → GenericField` into `p : Fin (d r) → Polynomial Geom`!
    have hex_frac (i : Fin (d r)) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
        c i = IsLocalization.mk' GenericField num den := by
      obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
      exact ⟨num, den, h.symm⟩
    choose num den hden using hex_frac
    let D : Polynomial Geom := ∏ i : Fin (d r), (den i).1
    have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
    let p (i : Fin (d r)) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
    have hp_eq (i : Fin (d r)) : algebraMap (Polynomial Geom) GenericField (p i) =
        algebraMap (Polynomial Geom) GenericField D * c i := by
      rw [hden i]
      have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
        (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
      have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
          (nonZeroDivisors.ne_zero (den i).2)
      apply mul_right_cancel₀ hden_ne
      calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
          = algebraMap (Polynomial Geom) GenericField (num i) *
              (algebraMap (Polynomial Geom) GenericField (den i).1 *
                algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
            simp only [p, map_mul]; ring
        _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
            rw [← map_mul, ← hD_split]
        _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
              IsLocalization.mk' GenericField (num i) (den i)) := by
            rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
        _ = _ := by ring
    let Q : Row 4 := ∑ i : Fin (d r), MvPolynomial.C (p i) * rowGen r i
    have hQmap : toG Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) * P := by
      simp only [Q, toG, map_sum, map_mul, MvPolynomial.map_C]
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
    have hDgen_ne : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
    have hQne : Q ≠ 0 := by
      intro h0; dsimp only [toG] at hQmap; rw [h0, map_zero] at hQmap
      exact mul_ne_zero (by simpa [MvPolynomial.C_eq_zero] using hDgen_ne) hPne hQmap.symm
    have hQsupp : Q.support = P.support := by
      ext m
      have hinj := IsFractionRing.injective (Polynomial Geom) GenericField
      simp only [MvPolynomial.mem_support_iff, ne_eq]
      have hc' := congrArg (fun R => R.coeff m) hQmap
      simp only [toG, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at hc'
      constructor
      · intro hqm hpm; apply hqm
        have : algebraMap (Polynomial Geom) GenericField (Q.coeff m) = 0 := by rw [hc', hpm, mul_zero]
        exact hinj (this.trans (map_zero _).symm)
      · intro hpm hqm; apply hpm
        rw [hqm, map_zero] at hc'
        exact (mul_eq_zero.mp hc'.symm).resolve_left hDgen_ne
    refine ⟨Q, hQne, hQsupp, ⟨D, hDne, hQmap⟩, ?_⟩
    intro γ hγ
    apply orderAt_sum
    intro i _
    apply orderAt_C_mul
    obtain ⟨hbank, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hm.hits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6977 :=
      Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := pr714_order_of_contact_77 w (rowGen r i) (by dsimp [Tof]; omega)
      hbank.2.1 hbank.2.2.2 hSdeg hTγ_card hhits'
    have hreq : PR714RequiredOrder77 (Tof u₀ r) = r := by
      unfold PR714RequiredOrder77; dsimp only [Tof]
      have hsub : pr714Cutoff77 - (pr714Cutoff77 - ((r - 1) * pr714Width77 + u₀)) =
          (r - 1) * pr714Width77 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left pr714Width77 (r - 1)),
        Nat.mul_div_cancel _ (by decide : 0 < pr714Width77), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord

/-! ### 4B.3 2D Regular Local Ring Multiplicity (`orderAtPrime`, `orderAtPrime_mul`, `cycleLength_ge_mul_orderAtPrime`) -/

private theorem local_ring_2d_reg_gen (ZP : Ideal GeoJets) [ZP.IsPrime] (hZht : ZP.height = 2) :
    ∃ x y : Localization.AtPrime ZP,
      Ideal.span ({x, y} : Set (Localization.AtPrime ZP)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ∧
      x ≠ 0 ∧ (∀ a : Localization.AtPrime ZP, x ∣ y * a → x ∣ a) := by
  classical
  let R := Localization.AtPrime ZP
  let m := IsLocalRing.maximalIdeal R
  obtain ⟨d, hd2, g, hg⟩ :=
    Koala6978.Jet4.AlgGeo.exists_generators_maximalIdeal_of_height_le ZP (h := 2) (by rw [hZht]; exact le_rfl)
  change Ideal.span (Set.range g) = m at hg
  have hkrull : ringKrullDim R = (2 : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height ZP R, hZht]; rfl
  have hm_not_princ : ∀ p : R, m ≠ Ideal.span {p} := by
    intro p hmp
    -- Since `ZP.height = 2`, pick a strict prime chain `⊥ < Q < ZP`, localize to `⊥ < Q_R < m`!
    obtain ⟨c, hclast, hclen⟩ := Ideal.exists_ltSeries_length_eq_height ZP
    rw [hZht] at hclen
    have hcl2 : c.length = 2 := by exact_mod_cast hclen
    let Q0 := (c ⟨1, by omega⟩).asIdeal
    have hQ0_prime : Q0.IsPrime := (c ⟨1, by omega⟩).isPrime
    have hbot_lt_Q0 : (⊥ : Ideal GeoJets) < Q0 := by
      have h01 : (c ⟨0, by omega⟩).asIdeal < Q0 := c.step ⟨0, by omega⟩
      exact lt_of_le_of_lt bot_le h01
    have hQ0_lt_ZP : Q0 < ZP := by
      have h12 : Q0 < (c ⟨2, by omega⟩).asIdeal := c.step ⟨1, by omega⟩
      have hlast2 : (c ⟨2, by omega⟩).asIdeal = ZP := by
        have hidx : (⟨2, by omega⟩ : Fin (c.length + 1)) = Fin.last c.length := Fin.ext (by simp [hcl2])
        rw [hidx]
        exact congrArg PrimeSpectrum.asIdeal hclast
      exact hlast2 ▸ h12
    let Q := Q0.map (algebraMap GeoJets R)
    have hQ_disj : Disjoint (ZP.primeCompl : Set GeoJets) (Q0 : Set GeoJets) :=
      Set.disjoint_left.mpr fun s hs hsQ => hs (hQ0_lt_ZP.le hsQ)
    have hQ_prime : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint ZP.primeCompl R Q0 hQ0_prime hQ_disj
    have hQ_lt_m : Q < m := by
      refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hQ_prime.ne_top) fun heq => hQ0_lt_ZP.ne ?_
      have hcom : Q.comap (algebraMap GeoJets R) = Q0 := by
        apply le_antisymm
        · intro u hu
          rw [Ideal.mem_comap] at hu
          obtain ⟨⟨⟨w, hwQ0⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff ZP.primeCompl R).mp hu
          have hmem : s.1 * u ∈ Q0 := by
            have hmul : algebraMap GeoJets R (s.1 * u) = algebraMap GeoJets R w := by
              rw [map_mul]
              exact (mul_comm _ _).trans hs
            have hinj := IsLocalization.injective R (fun t ht => mem_nonZeroDivisors_of_ne_zero fun ht0 =>
              (Ideal.mem_primeCompl_iff.mp ht) (ht0 ▸ ZP.zero_mem))
            exact (hinj hmul) ▸ hwQ0
          exact (hQ0_prime.mem_or_mem hmem).resolve_left fun hsQ0 => s.2 (hQ0_lt_ZP.le hsQ0)
        · exact Ideal.le_comap_map
      rw [← hcom, heq]
      apply le_antisymm
      · intro u hu; by_contra hnot
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          (Ideal.eq_top_of_isUnit_mem m hu (IsLocalization.map_units R (⟨u, hnot⟩ : ZP.primeCompl)))
      · intro u hu
        rw [Ideal.mem_comap, show m = ZP.map (algebraMap GeoJets R) from (Localization.AtPrime.map_eq_maximalIdeal (I := ZP)).symm]
        exact Ideal.mem_map_of_mem _ hu
    have hQ_ne_bot : Q ≠ ⊥ := by
      obtain ⟨u, huQ, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot_lt_Q0.ne'
      intro hbot
      have h0 : algebraMap GeoJets R u = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ huQ)
      exact hu0 (IsLocalization.injective R (fun s hs => mem_nonZeroDivisors_of_ne_zero fun hs0 =>
        (Ideal.mem_primeCompl_iff.mp hs) (hs0 ▸ ZP.zero_mem)) (h0.trans (map_zero _).symm))
    have hp_not_Q : p ∉ Q := fun hpQ => hQ_lt_m.not_ge (hmp ▸ (Ideal.span_singleton_le_iff_mem Q).mpr hpQ)
    have hQ_le_pow : ∀ n : ℕ, Q ≤ m ^ n := by
      intro n; induction n with
      | zero => simp [Ideal.one_eq_top]
      | succ n ih =>
        intro z hz
        have hzm : z ∈ Ideal.span {p} := hmp ▸ hQ_lt_m.le hz
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hzm
        have hwQ : w ∈ Q := (hQ_prime.mem_or_mem hz).resolve_left hp_not_Q
        rw [pow_succ']
        exact Ideal.mul_mem_mul (hmp ▸ Ideal.mem_span_singleton_self p) (ih hwQ)
    have hQ_bot : Q ≤ ⊥ := by
      rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal R).ne_top]
      exact le_iInf hQ_le_pow
    exact hQ_ne_bot (le_bot_iff.mp hQ_bot)
  have hd_eq2 : d = 2 := by
    by_contra hne
    have hd1 : d ≤ 1 := by omega
    cases d with
    | zero =>
      have : m = Ideal.span {(0 : R)} := by
        rw [← hg]; simp [Set.range_eq_empty_iff.mpr inferInstance]
      exact hm_not_princ 0 this
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0
      have hrange : Set.range g = {g 0} := by
        ext z; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ => by rw [Fin.eq_zero i] at hi; exact hi.symm, fun h => ⟨0, h.symm⟩⟩
      exact hm_not_princ (g 0) (by rw [← hg, hrange])
  subst hd_eq2
  let x := g 0
  let y := g 1
  have hspan : Ideal.span ({x, y} : Set R) = m := by
    rw [← hg]; congr 1; ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hxne : x ≠ 0 := by
    intro hx0; apply hm_not_princ y
    rw [← hspan, hx0]
    exact le_antisymm (Ideal.span_le.mpr (by rintro z (rfl | rfl); exact Ideal.zero_mem _; exact Ideal.subset_span rfl))
      (Ideal.span_mono (by intro z hz; exact Or.inr hz))
  -- Prove `∀ a, x ∣ y * a → x ∣ a` directly via UFD `GeoJets` (zero `IsLocalization.uniqueFactorizationMonoid` needed)!
  refine ⟨x, y, hspan, hxne, ?_⟩
  intro a ⟨b, hab⟩
  obtain ⟨⟨x₀, sx⟩, hx_eq⟩ := IsLocalization.mk'_surjective ZP.primeCompl x
  obtain ⟨⟨y₀, sy⟩, hy_eq⟩ := IsLocalization.mk'_surjective ZP.primeCompl y
  obtain ⟨⟨a₀, sa⟩, ha_eq⟩ := IsLocalization.mk'_surjective ZP.primeCompl a
  obtain ⟨⟨b₀, sb⟩, hb_eq⟩ := IsLocalization.mk'_surjective ZP.primeCompl b
  dsimp only at hx_eq hy_eq ha_eq hb_eq
  rw [← hx_eq, ← hy_eq, ← ha_eq, ← hb_eq] at hab
  rw [← hx_eq, ← ha_eq]
  rw [← hx_eq] at hxne
  rw [← hx_eq, ← hy_eq] at hspan
  have hφ_inj : Function.Injective (algebraMap GeoJets R) :=
    IsLocalization.injective R (fun s hs => mem_nonZeroDivisors_of_ne_zero fun hs0 =>
      (Ideal.mem_primeCompl_iff.mp hs) (hs0 ▸ ZP.zero_mem))
  have hx₀ne : x₀ ≠ 0 := fun h0 => hxne (by rw [h0, IsLocalization.mk'_zero])
  -- Clear denominators: `y₀ * a₀ * (sx * sb) = x₀ * b₀ * (sy * sa)` in `GeoJets`!
  have heqG : y₀ * a₀ * (sx.1 * sb.1) = x₀ * b₀ * (sy.1 * sa.1) := by
    apply hφ_inj
    have hsx : IsLocalization.mk' R x₀ sx * algebraMap GeoJets R sx.1 = algebraMap GeoJets R x₀ := IsLocalization.mk'_spec R x₀ sx
    have hsy : IsLocalization.mk' R y₀ sy * algebraMap GeoJets R sy.1 = algebraMap GeoJets R y₀ := IsLocalization.mk'_spec R y₀ sy
    have hsa : IsLocalization.mk' R a₀ sa * algebraMap GeoJets R sa.1 = algebraMap GeoJets R a₀ := IsLocalization.mk'_spec R a₀ sa
    have hsb : IsLocalization.mk' R b₀ sb * algebraMap GeoJets R sb.1 = algebraMap GeoJets R b₀ := IsLocalization.mk'_spec R b₀ sb
    simp only [map_mul]
    calc algebraMap GeoJets R y₀ * algebraMap GeoJets R a₀ * (algebraMap GeoJets R sx.1 * algebraMap GeoJets R sb.1)
        = (IsLocalization.mk' R y₀ sy * IsLocalization.mk' R a₀ sa) *
            (algebraMap GeoJets R sy.1 * algebraMap GeoJets R sa.1 * algebraMap GeoJets R sx.1 * algebraMap GeoJets R sb.1) := by
          rw [← hsy, ← hsa]; ring
      _ = (IsLocalization.mk' R x₀ sx * IsLocalization.mk' R b₀ sb) *
            (algebraMap GeoJets R sy.1 * algebraMap GeoJets R sa.1 * algebraMap GeoJets R sx.1 * algebraMap GeoJets R sb.1) := by rw [hab]
      _ = algebraMap GeoJets R x₀ * algebraMap GeoJets R b₀ * (algebraMap GeoJets R sy.1 * algebraMap GeoJets R sa.1) := by
          rw [← hsx, ← hsb]; ring
  -- No prime `p ∈ ZP` divides both `x₀` and `y₀` (else `m = (x, y) ≤ (φ p)` ⇒ `m` principal)!
  have hno_common : ∀ p : GeoJets, Prime p → p ∈ ZP → p ∣ x₀ → ¬ p ∣ y₀ := by
    intro p hp hpZ hpx hpy
    have hpxR : algebraMap GeoJets R p ∣ IsLocalization.mk' R x₀ sx := by
      obtain ⟨q, rfl⟩ := hpx
      refine ⟨IsLocalization.mk' R q sx, ?_⟩
      have hu := IsLocalization.map_units R sx
      apply hu.mul_right_cancel
      rw [IsLocalization.mk'_spec, mul_assoc, IsLocalization.mk'_spec, map_mul]
    have hpyR : algebraMap GeoJets R p ∣ IsLocalization.mk' R y₀ sy := by
      obtain ⟨q, rfl⟩ := hpy
      refine ⟨IsLocalization.mk' R q sy, ?_⟩
      have hu := IsLocalization.map_units R sy
      apply hu.mul_right_cancel
      rw [IsLocalization.mk'_spec, mul_assoc, IsLocalization.mk'_spec, map_mul]
    have hmle : m ≤ Ideal.span {algebraMap GeoJets R p} := by
      rw [← hspan, Ideal.span_le]
      rintro z (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr hpxR
      · exact Ideal.mem_span_singleton.mpr hpyR
    have hpm : algebraMap GeoJets R p ∈ m :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R ZP p).mpr hpZ
    exact hm_not_princ (algebraMap GeoJets R p) (le_antisymm hmle ((Ideal.span_singleton_le_iff_mem m).mpr hpm))
  -- Factor `x₀` via `UniqueFactorizationMonoid.exists_prime_factors`: every factor `p ∈ ZP` divides `a₀`, every `p ∉ ZP` is a unit in `R`!
  have hfin : algebraMap GeoJets R x₀ ∣ algebraMap GeoJets R a₀ := by
    have hgen : ∀ (s : Multiset GeoJets) (a₁ : GeoJets),
        (∀ p ∈ s, Prime p) →
        (∀ p : GeoJets, Prime p → p ∈ ZP → p ∣ s.prod → ¬ p ∣ y₀) →
        s.prod ∣ y₀ * a₁ * (sx.1 * sb.1) → algebraMap GeoJets R s.prod ∣ algebraMap GeoJets R a₁ := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro a₁ _ _ _
        simp
      | cons p s ih =>
        intro a₁ hprimes hnc hdvd
        rw [Multiset.prod_cons] at hnc hdvd ⊢
        have hp_prime : Prime p := hprimes p (Multiset.mem_cons_self p s)
        have hs_primes : ∀ q ∈ s, Prime q := fun q hq => hprimes q (Multiset.mem_cons_of_mem hq)
        have hs_nc : ∀ q : GeoJets, Prime q → q ∈ ZP → q ∣ s.prod → ¬ q ∣ y₀ :=
          fun q hqp hqZ hqw => hnc q hqp hqZ (dvd_mul_of_dvd_right hqw p)
        by_cases hpZ : p ∈ ZP
        · have hp_not_y : ¬ p ∣ y₀ := hnc p hp_prime hpZ (dvd_mul_right p s.prod)
          have hp_not_s : ¬ p ∣ sx.1 * sb.1 := fun hd =>
            (ZP.primeCompl.mul_mem sx.2 sb.2) (ZP.mem_of_dvd hd hpZ)
          have hp_dvd_a : p ∣ a₁ := by
            rcases hp_prime.dvd_or_dvd (dvd_trans (dvd_mul_right p s.prod) hdvd) with hya | hsx_b
            · exact (hp_prime.dvd_or_dvd hya).resolve_left hp_not_y
            · exact absurd hsx_b hp_not_s
          obtain ⟨a', rfl⟩ := hp_dvd_a
          have hdvd' : s.prod ∣ y₀ * a' * (sx.1 * sb.1) := by
            obtain ⟨q, hq⟩ := hdvd
            refine ⟨q, mul_left_cancel₀ hp_prime.ne_zero ?_⟩
            linear_combination hq
          have hih := ih a' hs_primes hs_nc hdvd'
          rw [map_mul, map_mul]; exact mul_dvd_mul_left _ hih
        · have hpu : IsUnit (algebraMap GeoJets R p) := IsLocalization.map_units R (⟨p, hpZ⟩ : ZP.primeCompl)
          have hih := ih a₁ hs_primes hs_nc (dvd_trans (dvd_mul_left s.prod p) hdvd)
          rw [map_mul]; exact hpu.mul_left_dvd.mpr hih
    obtain ⟨f, hf_prime, hf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors x₀ hx₀ne
    have hprod_dvd : algebraMap GeoJets R f.prod ∣ algebraMap GeoJets R a₀ :=
      hgen f a₀ hf_prime
        (fun p hp hpZ hpf => hno_common p hp hpZ (hpf.trans hf_assoc.dvd))
        (hf_assoc.dvd.trans ⟨b₀ * (sy.1 * sa.1), by linear_combination heqG⟩)
    exact (hf_assoc.symm.map (algebraMap GeoJets R)).dvd.trans hprod_dvd
  obtain ⟨q, hq⟩ := hfin
  have hsx_u := IsLocalization.map_units R sx
  obtain ⟨ua, hua⟩ := IsLocalization.map_units R sa
  refine ⟨q * algebraMap GeoJets R sx.1 * ((ua⁻¹ : Rˣ) : R), ?_⟩
  apply (hua ▸ ua.isUnit).mul_right_cancel
  rw [IsLocalization.mk'_spec, mul_assoc, mul_assoc, ← hua, Units.inv_mul, mul_one]
  have hsx := IsLocalization.mk'_spec R x₀ sx
  calc algebraMap GeoJets R a₀ = algebraMap GeoJets R x₀ * q := hq
    _ = (IsLocalization.mk' R x₀ sx * algebraMap GeoJets R sx.1) * q := by rw [hsx]
    _ = IsLocalization.mk' R x₀ sx * (q * algebraMap GeoJets R sx.1) := by ring

private theorem span_two_pow_decomp {R : Type*} [CommRing R] (x y : R) :
    ∀ d : ℕ, ∀ z ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1),
      ∃ u ∈ (Ideal.span ({x, y} : Set R)) ^ d, ∃ r : R, z = x * u + r * y ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro z hz
    rw [pow_one, Ideal.mem_span_pair] at hz
    obtain ⟨a, b, rfl⟩ := hz
    exact ⟨a, by simp, b, by ring⟩
  | succ d ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro w hw t ht
      rw [Ideal.mem_span_pair] at ht
      obtain ⟨a, b, rfl⟩ := ht
      obtain ⟨u, hu, r, rfl⟩ := ih w hw
      refine ⟨(a * x + b * y) * u + a * r * y ^ (d + 1), ?_, b * r, by ring⟩
      apply Ideal.add_mem
      · rw [pow_succ']; exact Ideal.mul_mem_mul (Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩) hu
      · have hy : y ^ (d + 1) ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1) :=
          Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) (d + 1)
        exact Ideal.mul_mem_left _ (a * r) hy
    · rintro _ _ ⟨u1, hu1, r1, rfl⟩ ⟨u2, hu2, r2, rfl⟩
      exact ⟨u1 + u2, Ideal.add_mem _ hu1 hu2, r1 + r2, by ring⟩

private theorem reg_seq_homog_vanish {R : Type*} [CommRing R] [IsDomain R]
    {x y : R} (hx : x ≠ 0) (hreg : ∀ a : R, x ∣ y * a → x ∣ a) :
    ∀ (d : ℕ) (c : Fin (d + 1) → R),
      (∑ i : Fin (d + 1), c i * x ^ (d - i.val) * y ^ i.val) ∈
        (Ideal.span ({x, y} : Set R)) ^ (d + 1) →
      ∀ i : Fin (d + 1), c i ∈ Ideal.span ({x, y} : Set R) := by
  have hreg_pow : ∀ (k : ℕ) (a : R), x ∣ y ^ k * a → x ∣ a := by
    intro k
    induction k with
    | zero => intro a h; simpa using h
    | succ k ih => intro a h; apply ih; apply hreg; rwa [pow_succ', mul_assoc] at h
  intro d
  induction d with
  | zero =>
    intro c hc i
    rw [Fin.eq_zero i]
    simpa [pow_one] using hc
  | succ d ih =>
    intro c hc
    obtain ⟨u, hu, r, hdecomp⟩ := span_two_pow_decomp x y (d + 1) _ hc
    -- Split off the last term `i = Fin.last (d + 1)` (`c (last) * y^(d+1)`)!
    rw [Fin.sum_univ_castSucc] at hdecomp
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc] at hdecomp
    have hfront_dvd : ∃ w : R, ∑ i : Fin (d + 1), c i.castSucc * x ^ (d + 1 - i.val) * y ^ i.val = x * w := by
      refine ⟨∑ i : Fin (d + 1), c i.castSucc * x ^ (d - i.val) * y ^ i.val, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      have hsub : d + 1 - i.val = (d - i.val) + 1 := by omega
      rw [hsub, pow_succ]; ring
    obtain ⟨w, hw⟩ := hfront_dvd
    have hdvd_last : x ∣ y ^ (d + 1) * (c (Fin.last (d + 1)) - r * y) := by
      refine ⟨u - w, ?_⟩
      have h1 : x * w + c (Fin.last (d + 1)) * y ^ (d + 1) = x * u + r * y ^ (d + 2) := hw ▸ hdecomp
      have h2 : y ^ (d + 2) = y ^ (d + 1) * y := pow_succ y (d + 1)
      rw [h2] at h1
      linear_combination h1
    have hlast_sub : x ∣ c (Fin.last (d + 1)) - r * y := hreg_pow (d + 1) _ hdvd_last
    obtain ⟨p, hp⟩ := hlast_sub
    have hclast_eq : c (Fin.last (d + 1)) = x * p + r * y := by linear_combination hp
    have hclast_mem : c (Fin.last (d + 1)) ∈ Ideal.span ({x, y} : Set R) := by
      rw [hclast_eq]; exact Ideal.mem_span_pair.mpr ⟨p, r, by ring⟩
    -- Cancel `x` from `x * w + (x * p + r * y) * y^(d+1) = x * u + r * y^(d+2)`!
    have hw_eq : w = u - p * y ^ (d + 1) := by
      apply mul_left_cancel₀ hx
      have h1 : x * w + c (Fin.last (d + 1)) * y ^ (d + 1) = x * u + r * y ^ (d + 2) := hw ▸ hdecomp
      rw [hclast_eq, show y ^ (d + 2) = y ^ (d + 1) * y from pow_succ y (d + 1)] at h1
      linear_combination h1
    have hw_mem : w ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1) := by
      rw [hw_eq]
      exact Ideal.sub_mem _ hu (Ideal.mul_mem_left _ p (Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) (d + 1)))
    -- Note `w = ∑ i : Fin (d + 1), c i.castSucc * x ^ (d - i.val) * y ^ i.val`!
    have hw_def : w = ∑ i : Fin (d + 1), c i.castSucc * x ^ (d - i.val) * y ^ i.val := by
      apply mul_left_cancel₀ hx
      rw [← hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      have hsub : d + 1 - i.val = (d - i.val) + 1 := by omega
      rw [hsub, pow_succ]; ring
    have hih := ih (fun i => c i.castSucc) (hw_def ▸ hw_mem)
    intro i
    refine Fin.lastCases hclast_mem (fun j => hih j) i

private theorem mem_span_two_pow_iff {R : Type*} [CommRing R] (x y : R) :
    ∀ (d : ℕ) (z : R), z ∈ (Ideal.span ({x, y} : Set R)) ^ d ↔
      ∃ c : Fin (d + 1) → R, z = ∑ i : Fin (d + 1), c i * x ^ (d - i.val) * y ^ i.val := by
  intro d
  induction d with
  | zero =>
    intro z; simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff]
    exact ⟨fun _ => z, by simp⟩
  | succ d ih =>
    intro z
    constructor
    · intro hz
      obtain ⟨u, hu, r, rfl⟩ := span_two_pow_decomp x y d z hz
      obtain ⟨c, rfl⟩ := (ih u).mp hu
      refine ⟨Fin.lastCases r c, ?_⟩
      rw [Finset.mul_sum]
      symm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last,
        Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      have hsub : d + 1 - i.val = (d - i.val) + 1 := by omega
      rw [hsub, pow_succ]; ring
    · rintro ⟨c, rfl⟩
      apply Ideal.sum_mem
      intro i _
      have hx : x ^ (d + 1 - i.val) ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1 - i.val) :=
        Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl)) _
      have hy : y ^ i.val ∈ (Ideal.span ({x, y} : Set R)) ^ i.val :=
        Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) _
      have hm := Ideal.mul_mem_mul hx hy
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.isLt)] at hm
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ (c i) hm

/-- In a 2D regular local domain `(R, m)` with `m = (x, y)` regular, `m`-adic order is additive! -/
private theorem reg_seq_2d_order_mul {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {x y : R} (hm : Ideal.span ({x, y} : Set R) = IsLocalRing.maximalIdeal R)
    (hx : x ≠ 0) (hreg : ∀ a : R, x ∣ y * a → x ∣ a)
    {u v : ℕ} {a b : R}
    (ha : a ∈ (IsLocalRing.maximalIdeal R) ^ u) (han : a ∉ (IsLocalRing.maximalIdeal R) ^ (u + 1))
    (hb : b ∈ (IsLocalRing.maximalIdeal R) ^ v) (hbn : b ∉ (IsLocalRing.maximalIdeal R) ^ (v + 1)) :
    a * b ∉ (IsLocalRing.maximalIdeal R) ^ (u + v + 1) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let κ := IsLocalRing.ResidueField R
  let π : R →+* κ := IsLocalRing.residue R
  have hkerπ (r : R) : π r = 0 ↔ r ∈ m := IsLocalRing.residue_eq_zero_iff r
  rw [← hm] at ha han hb hbn ⊢
  obtain ⟨ca, rfl⟩ := (mem_span_two_pow_iff x y u a).mp ha
  obtain ⟨cb, rfl⟩ := (mem_span_two_pow_iff x y v b).mp hb
  -- Leading homogeneous polynomials `Pa, Pb ∈ κ[T]` of degree ≤ u, v:
  let Pa : Polynomial κ := ∑ i : Fin (u + 1), Polynomial.monomial i.val (π (ca i))
  let Pb : Polynomial κ := ∑ j : Fin (v + 1), Polynomial.monomial j.val (π (cb j))
  have hPa_ne : Pa ≠ 0 := by
    intro h0; apply han
    have hca : ∀ i : Fin (u + 1), ca i ∈ Ideal.span ({x, y} : Set R) := by
      intro i; rw [hm, ← hkerπ]
      have hc := congrArg (fun P : Polynomial κ => P.coeff i.val) h0
      simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa using hc
      · intro j _ hji; simp [Fin.val_ne_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    apply Ideal.sum_mem; intro i _
    have h1 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl) : x ∈ Ideal.span ({x, y} : Set R)) (u - i.val)
    have h2 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl) : y ∈ Ideal.span ({x, y} : Set R)) i.val
    have h3 := Ideal.mul_mem_mul (Ideal.mul_mem_mul (hca i) h1) h2
    rwa [← pow_succ', ← pow_add, show u - i.val + 1 + i.val = u + 1 by have := i.isLt; omega] at h3
  have hPb_ne : Pb ≠ 0 := by
    intro h0; apply hbn
    have hcb : ∀ j : Fin (v + 1), cb j ∈ Ideal.span ({x, y} : Set R) := by
      intro j; rw [hm, ← hkerπ]
      have hc := congrArg (fun P : Polynomial κ => P.coeff j.val) h0
      simp only [Pb, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single j] at hc
      · simpa using hc
      · intro k _ hkj; simp [Fin.val_ne_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    apply Ideal.sum_mem; intro j _
    have h1 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl) : x ∈ Ideal.span ({x, y} : Set R)) (v - j.val)
    have h2 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl) : y ∈ Ideal.span ({x, y} : Set R)) j.val
    have h3 := Ideal.mul_mem_mul (Ideal.mul_mem_mul (hcb j) h1) h2
    rwa [← pow_succ', ← pow_add, show v - j.val + 1 + j.val = v + 1 by have := j.isLt; omega] at h3
  -- Define convolution coefficients `cc : Fin (u + v + 1) → R`:
  let cc (k : Fin (u + v + 1)) : R :=
    ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter (fun p => p.1.val + p.2.val = k.val),
      ca p.1 * cb p.2
  have hprod_eq : (∑ i : Fin (u + 1), ca i * x ^ (u - i.val) * y ^ i.val) *
      (∑ j : Fin (v + 1), cb j * x ^ (v - j.val) * y ^ j.val) =
      ∑ k : Fin (u + v + 1), cc k * x ^ (u + v - k.val) * y ^ k.val := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hmaps : ∀ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))),
        (⟨p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ : Fin (u + v + 1)) ∈ Finset.univ :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cc, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p; simp [Fin.ext_iff]
    · have hpk : p.1.val + p.2.val = k.val := (Finset.mem_filter.mp hp).2
      have h1 : u - p.1.val + (v - p.2.val) = u + v - k.val := by
        have := p.1.isLt; have := p.2.isLt; omega
      calc ca p.1 * x ^ (u - p.1.val) * y ^ p.1.val * (cb p.2 * x ^ (v - p.2.val) * y ^ p.2.val)
          = ca p.1 * cb p.2 * (x ^ (u - p.1.val) * x ^ (v - p.2.val)) * (y ^ p.1.val * y ^ p.2.val) := by ring
        _ = ca p.1 * cb p.2 * x ^ (u + v - k.val) * y ^ k.val := by rw [← pow_add, ← pow_add, h1, hpk]
  intro hmem
  rw [hprod_eq] at hmem
  have hcc_mem := reg_seq_homog_vanish hx hreg (u + v) cc hmem
  -- Then `Pa * Pb = ∑ k, monomial k (π (cc k)) = 0` in the domain `κ[T]`, contradiction!
  have hPaPb0 : Pa * Pb = 0 := by
    have hmul : Pa * Pb = ∑ k : Fin (u + v + 1), Polynomial.monomial k.val (π (cc k)) := by
      dsimp only [Pa, Pb]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hmaps : ∀ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))),
          (⟨p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ : Fin (u + v + 1)) ∈ Finset.univ :=
        fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmono_sum : ∀ (S : Finset (Fin (u + 1) × Fin (v + 1))) (f : Fin (u + 1) × Fin (v + 1) → R ⧸ m),
          Polynomial.monomial k.val (∑ p ∈ S, f p) = ∑ p ∈ S, Polynomial.monomial k.val (f p) :=
        fun S f => map_sum (Polynomial.monomial k.val) f S
      simp only [cc, map_sum, map_mul, hmono_sum]
      refine Finset.sum_congr ?_ fun p hp => ?_
      · ext p; simp [Fin.ext_iff]
      · have hpk : p.1.val + p.2.val = k.val := (Finset.mem_filter.mp hp).2
        rw [Polynomial.monomial_mul_monomial, hpk]
    rw [hmul]
    exact Finset.sum_eq_zero fun k _ => by
      have hck : cc k ∈ m := by change cc k ∈ IsLocalRing.maximalIdeal R; rw [← hm]; exact hcc_mem k
      rw [(hkerπ _).mpr hck, Polynomial.monomial_zero_right]
  exact mul_ne_zero hPa_ne hPb_ne hPaPb0

private theorem exists_not_mem_maxPow (ZP : Ideal GeoJets) [ZP.IsPrime] {P : GeoJets} (hP : P ≠ 0) :
    ∃ n : ℕ, algebraMap GeoJets (Localization.AtPrime ZP) P ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ (n + 1) := by
  by_contra hno; push_neg at hno
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing
    (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : algebraMap GeoJets (Localization.AtPrime ZP) P ∈
      ⨅ n : ℕ, (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ n := by
    rw [Ideal.mem_iInf]; intro n
    cases n with
    | zero => simp [Ideal.one_eq_top]
    | succ k => exact hno k
  rw [hbot, Ideal.mem_bot] at hmem
  exact hP (IsLocalization.injective (Localization.AtPrime ZP)
    (fun s hs => mem_nonZeroDivisors_of_ne_zero fun h0 => (Ideal.mem_primeCompl_iff.mp hs) (h0 ▸ ZP.zero_mem))
    (hmem.trans (map_zero _).symm))

/-- `m`-adic order of `P ∈ GeoJets` at a prime `ZP`: largest `v` with `algebraMap P ∈ m_Z ^ v` (0 if `P = 0`). -/
noncomputable def orderAtPrime (ZP : Ideal GeoJets) [ZP.IsPrime] (P : GeoJets) : ℕ := by
  classical
  exact if hP : P = 0 then 0 else Nat.find (exists_not_mem_maxPow ZP hP)

theorem mem_maxPow_orderAtPrime (ZP : Ideal GeoJets) [ZP.IsPrime] {P : GeoJets} (hP : P ≠ 0) :
    algebraMap GeoJets (Localization.AtPrime ZP) P ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ (orderAtPrime ZP P) := by
  classical
  unfold orderAtPrime; rw [dif_neg hP]
  cases hv : Nat.find (exists_not_mem_maxPow ZP hP) with
  | zero => simp [Ideal.one_eq_top]
  | succ k =>
    have hlt : k < Nat.find (exists_not_mem_maxPow ZP hP) := by omega
    have hnot := Nat.find_min (exists_not_mem_maxPow ZP hP) hlt
    push_neg at hnot
    exact hnot

theorem not_mem_maxPow_orderAtPrime_succ (ZP : Ideal GeoJets) [ZP.IsPrime] {P : GeoJets} (hP : P ≠ 0) :
    algebraMap GeoJets (Localization.AtPrime ZP) P ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ (orderAtPrime ZP P + 1) := by
  classical
  unfold orderAtPrime; rw [dif_neg hP]
  exact Nat.find_spec (exists_not_mem_maxPow ZP hP)

theorem le_orderAtPrime_of_mem_maxPow (ZP : Ideal GeoJets) [ZP.IsPrime] {P : GeoJets} (hP : P ≠ 0)
    {v : ℕ} (hmem : algebraMap GeoJets (Localization.AtPrime ZP) P ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ v) :
    v ≤ orderAtPrime ZP P := by
  by_contra hlt
  have hle : orderAtPrime ZP P + 1 ≤ v := by omega
  exact not_mem_maxPow_orderAtPrime_succ ZP hP (Ideal.pow_le_pow_right hle hmem)

theorem orderAtPrime_ge_one_iff (ZP : Ideal GeoJets) [ZP.IsPrime] {P : GeoJets} (hP : P ≠ 0) :
    1 ≤ orderAtPrime ZP P ↔ P ∈ ZP := by
  constructor
  · intro h1
    have hm := Ideal.pow_le_pow_right h1 (mem_maxPow_orderAtPrime ZP hP)
    rw [pow_one] at hm
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime ZP) ZP P).mp hm
  · intro hZ
    apply le_orderAtPrime_of_mem_maxPow ZP hP
    rw [pow_one]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime ZP) ZP P).mpr hZ

theorem orderAtPrime_mul (ZP : Ideal GeoJets) [ZP.IsPrime] (hZht : ZP.height = 2)
    {P Q : GeoJets} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    orderAtPrime ZP (P * Q) = orderAtPrime ZP P + orderAtPrime ZP Q := by
  obtain ⟨x, y, hm, hx, hreg⟩ := local_ring_2d_reg_gen ZP hZht
  have hle : orderAtPrime ZP P + orderAtPrime ZP Q ≤ orderAtPrime ZP (P * Q) := by
    apply le_orderAtPrime_of_mem_maxPow ZP (mul_ne_zero hP hQ)
    rw [map_mul, pow_add]
    exact Ideal.mul_mem_mul (mem_maxPow_orderAtPrime ZP hP) (mem_maxPow_orderAtPrime ZP hQ)
  have hge : orderAtPrime ZP (P * Q) ≤ orderAtPrime ZP P + orderAtPrime ZP Q := by
    by_contra hgt
    have hmem := Ideal.pow_le_pow_right (show orderAtPrime ZP P + orderAtPrime ZP Q + 1 ≤ orderAtPrime ZP (P * Q) by omega)
      (mem_maxPow_orderAtPrime ZP (mul_ne_zero hP hQ))
    rw [map_mul] at hmem
    exact reg_seq_2d_order_mul hm hx hreg
      (mem_maxPow_orderAtPrime ZP hP) (not_mem_maxPow_orderAtPrime_succ ZP hP)
      (mem_maxPow_orderAtPrime ZP hQ) (not_mem_maxPow_orderAtPrime_succ ZP hQ) hmem
  omega

/-- Any `GeoField`-derivation on `GeoJets` extends to `Localization.AtPrime ZP` and drops `m_Z`-order by ≤ 1! -/
theorem orderAtPrime_pderiv_ge (ZP : Ideal GeoJets) [ZP.IsPrime] (i : Fin 4)
    {P : GeoJets} (hP : P ≠ 0) (hPd : MvPolynomial.pderiv i P ≠ 0) :
    orderAtPrime ZP P - 1 ≤ orderAtPrime ZP (MvPolynomial.pderiv i P) := by
  let R := Localization.AtPrime ZP
  let m := IsLocalRing.maximalIdeal R
  let φ := algebraMap GeoJets R
  let d : Derivation GeoField GeoJets GeoJets := MvPolynomial.pderiv i
  -- Lift `d` to a derivation `D : R → R` via quotient rule `D(u/s) = (s * d u - u * d s) / s^2`!
  have hmem_D : ∀ (v : ℕ) (a : R), a ∈ m ^ v →
      ∀ (u : GeoJets) (s : ZP.primeCompl), a = IsLocalization.mk' R u s →
        IsLocalization.mk' R (s.1 * d u - u * d s.1) (s * s) ∈ m ^ (v - 1) := by
    intro v
    induction v with
    | zero => intro _ _ _ _ _; simp [Ideal.one_eq_top]
    | succ v ih =>
      -- `m^(v+1)` is generated by products `a * b` with `a ∈ m^v, b ∈ m`; check quotient rule on sums & products!
      intro z hz
      cases v with
      | zero => intro _ _ _; simp [Ideal.one_eq_top]
      | succ k =>
        -- Write `D_elem (u, s) = mk' (s*d u - u*d s) (s^2)`; well-defined on `R`!
        have hwd : ∀ (u1 u2 : GeoJets) (s1 s2 : ZP.primeCompl),
            IsLocalization.mk' R u1 s1 = IsLocalization.mk' R u2 s2 →
            IsLocalization.mk' R (s1.1 * d u1 - u1 * d s1.1) (s1 * s1) =
              IsLocalization.mk' R (s2.1 * d u2 - u2 * d s2.1) (s2 * s2) := by
          intro u1 u2 s1 s2 heq
          rw [IsLocalization.mk'_eq_iff_eq] at heq ⊢
          have heq' : s2.1 * u1 = s1.1 * u2 := by
            have hinj := IsLocalization.injective R
              (fun s hs => mem_nonZeroDivisors_of_ne_zero fun h0 => (Ideal.mem_primeCompl_iff.mp hs) (h0 ▸ ZP.zero_mem))
            exact hinj (by simpa only [map_mul, mul_comm] using heq)
          have hder := congrArg d heq'
          simp only [Derivation.leibniz, smul_eq_mul] at hder
          have hcalc : (s2.1 * s2.1) * (s1.1 * d u1 - u1 * d s1.1) =
              (s1.1 * s1.1) * (s2.1 * d u2 - u2 * d s2.1) := by
            linear_combination s1.1 * s2.1 * hder - (s2.1 * d s1.1 + s1.1 * d s2.1) * heq'
          have hφ := congrArg φ hcalc
          simp only [map_mul, map_sub, Submonoid.coe_mul] at hφ ⊢
          linear_combination hφ
        -- Define `D : R → R` using `IsLocalization.mk'_surjective` and prove `D(a+b) = D a + D b`, `D(a*b) = a*D b + b*D a`!
        let D (a : R) : R :=
          let p := Classical.choose (IsLocalization.mk'_surjective ZP.primeCompl a)
          IsLocalization.mk' R (p.2.1 * d p.1 - p.1 * d p.2.1) (p.2 * p.2)
        have hD_mk (u : GeoJets) (s : ZP.primeCompl) :
            D (IsLocalization.mk' R u s) = IsLocalization.mk' R (s.1 * d u - u * d s.1) (s * s) := by
          dsimp only [D]
          exact hwd _ u _ s (Classical.choose_spec (IsLocalization.mk'_surjective ZP.primeCompl _))
        have hD_zero : D 0 = 0 := by
          have h0 : (0 : R) = IsLocalization.mk' R 0 (1 : ZP.primeCompl) :=
            (IsLocalization.mk'_zero (1 : ZP.primeCompl)).symm
          rw [h0, hD_mk]; simp [IsLocalization.mk'_zero]
        have hD_add (a b : R) : D (a + b) = D a + D b := by
          obtain ⟨⟨u1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective ZP.primeCompl a
          obtain ⟨⟨u2, s2⟩, rfl⟩ := IsLocalization.mk'_surjective ZP.primeCompl b
          rw [← IsLocalization.mk'_add, hD_mk, hD_mk, hD_mk, ← IsLocalization.mk'_add]
          rw [IsLocalization.mk'_eq_iff_eq]
          congr 1
          simp only [Submonoid.coe_mul, Derivation.leibniz, map_add, map_sub, smul_eq_mul]
          ring
        have hD_mul (a b : R) : D (a * b) = a * D b + b * D a := by
          obtain ⟨⟨u1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective ZP.primeCompl a
          obtain ⟨⟨u2, s2⟩, rfl⟩ := IsLocalization.mk'_surjective ZP.primeCompl b
          rw [← IsLocalization.mk'_mul, hD_mk, hD_mk, hD_mk, ← IsLocalization.mk'_mul,
            ← IsLocalization.mk'_mul, ← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq]
          congr 1
          simp only [Submonoid.coe_mul, Derivation.leibniz, map_add, map_sub, smul_eq_mul]
          ring
        have hD_pow : ∀ (n : ℕ) (a : R), a ∈ m ^ (n + 1) → D a ∈ m ^ n := by
          intro n
          induction n with
          | zero => intro _ _; simp [Ideal.one_eq_top]
          | succ n ihn =>
            intro a ha
            rw [pow_succ] at ha
            refine Submodule.mul_induction_on ha ?_ ?_
            · intro x hx y hy
              rw [hD_mul]
              apply Ideal.add_mem
              · exact Ideal.mul_mem_right _ _ hx
              · rw [pow_succ']; exact Ideal.mul_mem_mul hy (ihn x hx)
            · intro x y hx hy; rw [hD_add]; exact Ideal.add_mem _ hx hy
        intro u s hzs
        rw [← hD_mk, ← hzs]
        exact hD_pow (k + 1) z hz
  apply le_orderAtPrime_of_mem_maxPow ZP hPd
  have h1 := hmem_D (orderAtPrime ZP P) (φ P) (mem_maxPow_orderAtPrime ZP hP) P 1 (by simp [IsLocalization.mk'_one, φ])
  simpa [IsLocalization.mk'_one, d] using h1

/-- Exact colength `length(R / m^M) = M * (M + 1) / 2` and `length(R / (a, m^M))` in a 2D regular local ring! -/
private theorem length_mod_maxPow_2d (ZP : Ideal GeoJets) [ZP.IsPrime] (hZht : ZP.height = 2) :
    ∀ M : ℕ, Module.length (Localization.AtPrime ZP)
      ((Localization.AtPrime ZP) ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ M) =
      ((M * (M + 1) / 2 : ℕ) : ℕ∞) := by
  classical
  let R := Localization.AtPrime ZP
  let m := IsLocalRing.maximalIdeal R
  let κ := IsLocalRing.ResidueField R
  obtain ⟨x, y, hm, hx, hreg⟩ := local_ring_2d_reg_gen ZP hZht
  change Ideal.span ({x, y} : Set R) = m at hm
  intro M
  induction M with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    simp [Module.length_eq_zero_iff.mpr this]
  | succ M ih =>
    -- Short exact sequence: `0 → (m^M / m^(M+1)) → (R / m^(M+1)) → (R / m^M) → 0`!
    let K : Submodule R (R ⧸ m ^ (M + 1)) := Submodule.map (m ^ (M + 1)).mkQ (m ^ M)
    have hquot : Nonempty (((R ⧸ m ^ (M + 1)) ⧸ K) ≃ₗ[R] (R ⧸ m ^ M)) := by
      have hle : m ^ (M + 1) ≤ m ^ M := Ideal.pow_le_pow_right (Nat.le_succ M)
      exact ⟨Submodule.quotientQuotientEquivQuotient (m ^ (M + 1)) (m ^ M) hle⟩
    have hadd : Module.length R (R ⧸ m ^ (M + 1)) =
        Module.length R K + Module.length R (R ⧸ m ^ M) := by
      have h := Module.length_eq_add_of_exact (K.subtype) (K.mkQ)
        (Submodule.subtype_injective K) (Submodule.mkQ_surjective K)
        (LinearMap.exact_subtype_mkQ K)
      rw [h, (LinearEquiv.length_eq (Classical.choice hquot))]
    -- Show `K ≅ (Fin (M + 1) → κ)` as an `R`-module (so `Module.length R K = M + 1`)!
    have hK_len : Module.length R K = ((M + 1 : ℕ) : ℕ∞) := by
      let f : (Fin (M + 1) → R) →ₗ[R] K :=
        { toFun := fun c => ⟨(m ^ (M + 1)).mkQ (∑ i : Fin (M + 1), c i * x ^ (M - i.val) * y ^ i.val),
            Submodule.mem_map_of_mem (by
              rw [← hm]; exact (mem_span_two_pow_iff x y M _).mpr ⟨c, rfl⟩)⟩
          map_add' := fun a b => by
            apply Subtype.ext; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]; rfl
          map_smul' := fun r a => by
            apply Subtype.ext
            change (m ^ (M + 1)).mkQ (∑ i : Fin (M + 1), (r * a i) * x ^ (M - i.val) * y ^ i.val) =
              r • (m ^ (M + 1)).mkQ (∑ i : Fin (M + 1), a i * x ^ (M - i.val) * y ^ i.val)
            simp_rw [mul_assoc, ← Finset.mul_sum, ← smul_eq_mul, map_smul] }
      have hfsurj : Function.Surjective f := by
        rintro ⟨z, hz⟩
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
        rw [← hm] at hw
        obtain ⟨c, rfl⟩ := (mem_span_two_pow_iff x y M w).mp hw
        exact ⟨c, rfl⟩
      have hfker : LinearMap.ker f = Submodule.pi Set.univ (fun _ : Fin (M + 1) => m) := by
        ext c
        dsimp only [f]
        simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff, ZeroMemClass.coe_zero,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_pi, Set.mem_univ, true_implies]
        constructor
        · intro hc i
          rw [← hm] at hc ⊢
          exact reg_seq_homog_vanish hx hreg M c hc i
        · intro hc
          rw [← hm]
          apply Ideal.sum_mem; intro i _
          have h1 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl) : x ∈ Ideal.span ({x, y} : Set R)) (M - i.val)
          have h2 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl) : y ∈ Ideal.span ({x, y} : Set R)) i.val
          have h3 := Ideal.mul_mem_mul (Ideal.mul_mem_mul (hm.symm ▸ hc i) h1) h2
          rwa [← pow_succ', ← pow_add, show M - i.val + 1 + i.val = M + 1 by have := i.isLt; omega] at h3
      let qPi : ((Fin (M + 1) → R) ⧸ Submodule.pi Set.univ (fun _ : Fin (M + 1) => m)) ≃ₗ[R]
          (Fin (M + 1) → R ⧸ m) := by
        let φ : (Fin (M + 1) → R) →ₗ[R] (Fin (M + 1) → R ⧸ m) :=
          { toFun := fun c i => m.mkQ (c i)
            map_add' := fun a b => by ext i; exact map_add m.mkQ (a i) (b i)
            map_smul' := fun r a => by ext i; exact map_smul m.mkQ r (a i) }
        have hkerφ : LinearMap.ker φ = Submodule.pi Set.univ (fun _ : Fin (M + 1) => m) := by
          ext c
          rw [LinearMap.mem_ker, Submodule.mem_pi, _root_.funext_iff]
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Set.mem_univ, forall_true_left,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hsurjφ : Function.Surjective φ := fun d => by
          choose c hc using fun i => Submodule.mkQ_surjective m (d i)
          exact ⟨c, funext hc⟩
        exact (Submodule.quotEquivOfEq _ _ hkerφ.symm).trans (φ.quotKerEquivOfSurjective hsurjφ)
      let g : (Fin (M + 1) → R ⧸ m) ≃ₗ[R] K :=
        ((Submodule.quotEquivOfEq _ _ hfker).trans qPi).symm.trans
          (f.quotKerEquivOfSurjective hfsurj)
      rw [← LinearEquiv.length_eq g]
      have hsimple : IsSimpleModule R (R ⧸ m) := by
        letI : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
        letI : Field (R ⧸ m) := Ideal.Quotient.field m
        haveI : Nontrivial (Submodule R (R ⧸ m)) :=
          ⟨⟨⊥, ⊤, fun h => by
            have h1 : (1 : R ⧸ m) ∈ (⊥ : Submodule R (R ⧸ m)) := by rw [h]; trivial
            exact one_ne_zero ((Submodule.mem_bot R).mp h1)⟩⟩
        haveI : IsSimpleOrder (Submodule R (R ⧸ m)) := ⟨fun N => by
        by_cases hN : N = ⊥
        · exact Or.inl hN
        · right
          obtain ⟨z, hzN, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
          rw [eq_top_iff]
          intro w _
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (w * z⁻¹)
          have hrz : r • z = w := by
            change Ideal.Quotient.mk m r * z = w
            rw [hr, inv_mul_cancel_right₀ hz0]
          exact hrz ▸ N.smul_mem r hzN⟩
        exact ⟨⟩
      have hlen_fin : ∀ n : ℕ, Module.length R (Fin n → R ⧸ m) = (n : ℕ∞) := by
        intro n; induction n with
        | zero =>
          haveI : Subsingleton (Fin 0 → R ⧸ m) := ⟨fun a b => funext fun i => i.elim0⟩
          simp [Module.length_eq_zero_iff]
        | succ n ihn =>
          let finj : (R ⧸ m) →ₗ[R] (Fin (n + 1) → R ⧸ m) :=
            { toFun := fun x => Fin.cons x 0
              map_add' := fun a b => by ext i; refine Fin.cases ?_ ?_ i <;> simp
              map_smul' := fun r a => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
          let gproj : (Fin (n + 1) → R ⧸ m) →ₗ[R] (Fin n → R ⧸ m) :=
            { toFun := fun v => Fin.tail v
              map_add' := fun a b => by ext i; simp [Fin.tail]
              map_smul' := fun r a => by ext i; simp [Fin.tail] }
          have hfinj : Function.Injective finj := fun a b h => by
            have := congrFun h 0; simpa [finj] using this
          have hgsurj : Function.Surjective gproj := fun v => ⟨Fin.cons 0 v, by ext i; simp [gproj]⟩
          have hex : Function.Exact finj gproj := fun v => by
            constructor
            · intro hv
              refine ⟨v 0, ?_⟩
              ext i; refine Fin.cases (by simp [finj]) (fun j => ?_) i
              have := congrFun hv j; simpa [finj, gproj, Fin.tail] using this.symm
            · rintro ⟨x, rfl⟩; ext i; simp [finj, gproj]
          rw [Module.length_eq_add_of_exact finj gproj hfinj hgsurj hex,
            Module.length_eq_one_iff.mpr hsimple, ihn]
          push_cast; ring
      exact hlen_fin (M + 1)
    rw [hadd, hK_len, ih]
    norm_cast
    have htri : (M + 1) + M * (M + 1) / 2 = (M + 1) * (M + 2) / 2 := by
      have hev : 2 ∣ M * (M + 1) := (Nat.even_mul_succ_self M).two_dvd
      obtain ⟨k, hk⟩ := hev
      have h1 : M * (M + 1) / 2 = k := by rw [hk, Nat.mul_div_cancel_left k (by decide)]
      have h2 : (M + 1) * (M + 2) = 2 * (k + M + 1) := by linarith
      rw [h1, h2, Nat.mul_div_cancel_left _ (by decide)]; omega
    exact htri

/-- **Core 2D Regular Local Ring Intersection Multiplicity Theorem:**
    For height-2 prime `ZP` of `GeoJets`, `f, Q' ∈ Row 4` with `f ≠ 0, Q' ≠ 0`, `f ∤ Q'`,
    `cycleLength (intersectionIdeal f Q') ZP ≥ orderAtPrime ZP (toGeneric f) * orderAtPrime ZP (toGeneric Q')`! -/
theorem cycleLength_ge_mul_orderAtPrime (ZP : Ideal GeoJets) (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (f Q' : Row 4) (hf0 : toGeneric f ≠ 0) (hQ'0 : toGeneric Q' ≠ 0) :
    ((orderAtPrime ZP (toGeneric f) * orderAtPrime ZP (toGeneric Q') : ℕ) : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q') ZP hZ := by
  classical
  letI : ZP.IsPrime := hZ
  let R := Localization.AtPrime ZP
  let m := IsLocalRing.maximalIdeal R
  let φ := algebraMap GeoJets R
  let a := φ (toGeneric f)
  let b := φ (toGeneric Q')
  set v := orderAtPrime ZP (toGeneric f)
  set k := orderAtPrime ZP (toGeneric Q')
  by_cases hv0 : v = 0
  · simp [hv0]
  by_cases hk0 : k = 0
  · simp [hk0]
  -- Let `L := (intersectionIdeal f Q').map φ = Ideal.span {a, b}`.
  -- Show `length(R / (a, m^M)) = v * M - v * (v - 1) / 2` for `M ≥ v`!
  have hlen_a (M : ℕ) (hMv : v ≤ M) :
      Module.length R (R ⧸ (Ideal.span {a} ⊔ m ^ M)) = ((v * M - v * (v - 1) / 2 : ℕ) : ℕ∞) := by
    -- Short exact sequence: `0 → R / (m^M : a) → R / m^M → R / (a, m^M) → 0`!
    -- Step 1: `(m^M : a) = m^(M - v)` by `orderAtPrime_mul`!
    have hcolon_iff (r : R) : r ∈ (m ^ M).colon (Ideal.span {a}) ↔ r * a ∈ m ^ M := by
      rw [Submodule.mem_colon]
      constructor
      · intro h; simpa [smul_eq_mul] using h a (Ideal.mem_span_singleton_self a)
      · intro h p hp; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
        rw [smul_eq_mul, show r * (a * q) = (r * a) * q by ring]; exact Ideal.mul_mem_right q _ h
    have hcolon : (m ^ M).colon (Ideal.span {a}) = m ^ (M - v) := by
      apply le_antisymm
      · intro r hr
        rw [hcolon_iff] at hr
        by_contra hnot
        -- Write `r = mk' u s` so `u ≠ 0` and `orderAtPrime ZP u < M - v`!
        obtain ⟨⟨u, s⟩, hr_def⟩ := IsLocalization.mk'_surjective ZP.primeCompl r
        dsimp only at hr_def; subst hr_def
        have hu0 : u ≠ 0 := by
          intro h0; apply hnot; rw [h0, IsLocalization.mk'_zero]; exact Ideal.zero_mem _
        have hsu : IsUnit (φ s.1) := IsLocalization.map_units R s
        have hr_eq : IsLocalization.mk' R u s * φ s.1 = φ u := IsLocalization.mk'_spec R u s
        have hu_not : φ u ∉ m ^ (M - v) := by
          intro hu; apply hnot
          obtain ⟨us, hus⟩ := hsu
          have hmul : IsLocalization.mk' R u s = φ u * ((us⁻¹ : Rˣ) : R) := by
            rw [← hr_eq, mul_assoc, ← hus, Units.mul_inv, mul_one]
          rw [hmul]; exact Ideal.mul_mem_right _ _ hu
        have hord_u : orderAtPrime ZP u < M - v := by
          by_contra hge
          exact hu_not (Ideal.pow_le_pow_right (by omega) (mem_maxPow_orderAtPrime ZP hu0))
        have hprod_mem : φ (u * toGeneric f) ∈ m ^ M := by
          rw [map_mul, ← hr_eq, mul_right_comm]
          exact Ideal.mul_mem_right _ _ (by simpa [mul_comm] using hr)
        have hord_prod := le_orderAtPrime_of_mem_maxPow ZP (mul_ne_zero hu0 hf0) hprod_mem
        rw [orderAtPrime_mul ZP hZht hu0 hf0] at hord_prod
        omega
      · intro r hr
        rw [hcolon_iff, show M = (M - v) + v by omega, pow_add]
        exact Ideal.mul_mem_mul hr (mem_maxPow_orderAtPrime ZP hf0)
    -- Map `mul_a : R →ₗ[R] (R ⧸ m^M)` sends `r ↦ mk (r * a)`; ker = `(m^M : a) = m^(M - v)`, range = `(a, m^M) / m^M`!
    let mul_a : R →ₗ[R] (R ⧸ m ^ M) :=
      (m ^ M).mkQ.comp (LinearMap.mulRight R a)
    have hker : LinearMap.ker mul_a = m ^ (M - v) := by
      ext r
      rw [LinearMap.mem_ker, ← hcolon, hcolon_iff]
      change (m ^ M).mkQ (r * a) = 0 ↔ r * a ∈ m ^ M
      exact Submodule.Quotient.mk_eq_zero (m ^ M)
    have hrange : LinearMap.range mul_a = Submodule.map (m ^ M).mkQ (Ideal.span {a} ⊔ m ^ M) := by
      ext z; obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (m ^ M) z
      simp only [mul_a, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.mulRight_apply,
        Submodule.mem_map, Submodule.mkQ_apply, Submodule.Quotient.eq]
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨r * a, Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨r, mul_comm r a⟩), hr⟩
      · rintro ⟨w', hw', hww'⟩
        rw [Submodule.mem_sup] at hw'
        obtain ⟨u, hu, t, ht, rfl⟩ := hw'
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
        refine ⟨r, ?_⟩
        have heq : a * r - w = (a * r + t - w) - t := by ring
        rw [mul_comm r a, heq]
        exact Ideal.sub_mem _ hww' ht
    have hquot_eq : Nonempty (((R ⧸ m ^ M) ⧸ LinearMap.range mul_a) ≃ₗ[R] (R ⧸ (Ideal.span {a} ⊔ m ^ M))) := by
      rw [hrange]
      exact ⟨Submodule.quotientQuotientEquivQuotient (m ^ M) (Ideal.span {a} ⊔ m ^ M) le_sup_right⟩
    have hrange_eq : Nonempty ((R ⧸ m ^ (M - v)) ≃ₗ[R] LinearMap.range mul_a) :=
      ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans mul_a.quotKerEquivRange⟩
    have hadd := Module.length_eq_add_of_exact (LinearMap.range mul_a).subtype (LinearMap.range mul_a).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    rw [← LinearEquiv.length_eq (Classical.choice hrange_eq),
      LinearEquiv.length_eq (Classical.choice hquot_eq),
      length_mod_maxPow_2d ZP hZht M, length_mod_maxPow_2d ZP hZht (M - v)] at hadd
    -- Solve `((M*(M+1)/2 : ℕ) : ℕ∞) = (( (M-v)*(M-v+1)/2 : ℕ) : ℕ∞) + L`!
    have hsub : (M - v) * (M - v + 1) / 2 + (v * M - v * (v - 1) / 2) = M * (M + 1) / 2 := by
      have he1 : 2 ∣ M * (M + 1) := (Nat.even_mul_succ_self M).two_dvd
      have he2 : 2 ∣ (M - v) * (M - v + 1) := (Nat.even_mul_succ_self (M - v)).two_dvd
      have he3 : 2 ∣ v * (v - 1) := (Nat.even_mul_pred_self v).two_dvd
      obtain ⟨c1, hc1⟩ := he1; obtain ⟨c2, hc2⟩ := he2; obtain ⟨c3, hc3⟩ := he3
      have h1 : M * (M + 1) / 2 = c1 := by rw [hc1, Nat.mul_div_cancel_left _ (by decide)]
      have h2 : (M - v) * (M - v + 1) / 2 = c2 := by rw [hc2, Nat.mul_div_cancel_left _ (by decide)]
      have h3 : v * (v - 1) / 2 = c3 := by rw [hc3, Nat.mul_div_cancel_left _ (by decide)]
      rw [h1, h2, h3]
      have hcast : ((M - v : ℕ) : ℤ) = (M : ℤ) - (v : ℤ) := by omega
      have hcastv : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
      have h2z : 2 * ((c2 : ℤ) + ((v : ℤ) * (M : ℤ) - (c3 : ℤ))) = 2 * (c1 : ℤ) := by
        have hz1 : (M : ℤ) * ((M : ℤ) + 1) = 2 * (c1 : ℤ) := by exact_mod_cast hc1
        have hz2 : ((M : ℤ) - (v : ℤ)) * ((M : ℤ) - (v : ℤ) + 1) = 2 * (c2 : ℤ) := by
          rw [← hcast]; exact_mod_cast hc2
        have hz3 : (v : ℤ) * ((v : ℤ) - 1) = 2 * (c3 : ℤ) := by rw [← hcastv]; exact_mod_cast hc3
        linarith
      have hc3le : c3 ≤ v * M := by
        have : 2 * c3 ≤ 2 * (v * M) := by nlinarith [hc3]
        omega
      omega
    have hfin : Module.length R (R ⧸ (Ideal.span {a} ⊔ m ^ M)) ≠ ⊤ := by
      intro htop; rw [htop, add_top] at hadd; exact ENat.coe_ne_top _ hadd
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hfin
    change Module.length R (R ⧸ (Ideal.span {a} ⊔ m ^ M)) = (n : ℕ∞) at hn
    rw [hn] at hadd ⊢
    norm_cast at hadd ⊢
    omega
  -- Now compare `R / (a, b)` with `R / (a, b, m^(v + k))`!
  -- `b * m^v ⊆ m^(v + k)`, so multiplication by `b` induces a surjection `R / (a, m^v) ↠ ((a, b, m^(v+k)) / (a, m^(v+k)))`!
  let I := Ideal.span {a} ⊔ m ^ (v + k)
  let J := Ideal.span {a, b} ⊔ m ^ (v + k)
  let L := (intersectionIdeal f Q').map φ
  have hL_eq : L = Ideal.span {a, b} := by
    unfold L intersectionIdeal
    rw [Ideal.map_span]; congr 1; simp [a, b, φ]
  have hL_le_J : L ≤ J := by rw [hL_eq]; exact le_sup_left
  -- Surjection `R / L ↠ R / J` gives `length(R / J) ≤ length(R / L) = cycleLength`!
  have hlen_J_le : Module.length R (R ⧸ J) ≤ cycleLength (intersectionIdeal f Q') ZP hZ := by
    change Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ L)
    exact Module.length_le_of_surjective (Submodule.factor hL_le_J) (Submodule.factor_surjective hL_le_J)
  -- Exact sequence: `0 → J / I → R / I → R / J → 0`!
  have hI_le_J : I ≤ J := sup_le_sup (Ideal.span_mono (by intro z hz; exact Or.inl hz)) le_rfl
  let K' : Submodule R (R ⧸ I) := Submodule.map I.mkQ J
  have hquot' : Nonempty (((R ⧸ I) ⧸ K') ≃ₗ[R] (R ⧸ J)) :=
    ⟨Submodule.quotientQuotientEquivQuotient I J hI_le_J⟩
  have hadd' : Module.length R (R ⧸ I) = Module.length R K' + Module.length R (R ⧸ J) := by
    have h := Module.length_eq_add_of_exact K'.subtype K'.mkQ
      (Submodule.subtype_injective K') (Submodule.mkQ_surjective K') (LinearMap.exact_subtype_mkQ K')
    rw [h, LinearEquiv.length_eq (Classical.choice hquot')]
  -- Surjection `R / (a, m^v) ↠ K'` via `r ↦ mk_I (r * b)`!
  let mul_b : R →ₗ[R] K' :=
    { toFun := fun r => ⟨I.mkQ (r * b), Submodule.mem_map_of_mem (Ideal.mem_sup_left
        (Ideal.mem_span_pair.mpr ⟨0, r, by ring⟩))⟩
      map_add' := fun r1 r2 => by apply Subtype.ext; simp [add_mul]
      map_smul' := fun c r => by
        apply Subtype.ext
        change I.mkQ ((c * r) * b) = c • I.mkQ (r * b)
        rw [mul_assoc, ← smul_eq_mul, map_smul] }
  have hmulb_surj : Function.Surjective mul_b := by
    rintro ⟨z, hz⟩
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    rw [Submodule.mem_sup] at hw
    obtain ⟨u, hu, t, ht, rfl⟩ := hw
    rw [Ideal.mem_span_pair] at hu
    obtain ⟨p, q, rfl⟩ := hu
    refine ⟨q, Subtype.ext ?_⟩
    change I.mkQ (q * b) = I.mkQ (p * a + q * b + t)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hdiff : q * b - (p * a + q * b + t) = -(p * a) - t := by ring
    rw [hdiff]
    exact Ideal.sub_mem _ (Submodule.neg_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨p, mul_comm p a⟩)))
      (Ideal.mem_sup_right ht)
  have hmulb_ker : Ideal.span {a} ⊔ m ^ v ≤ LinearMap.ker mul_b := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, Subtype.ext_iff]
      change I.mkQ (a * b) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩)
    · intro r hr
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change I.mkQ (r * b) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_sup_right (by rw [pow_add]; exact Ideal.mul_mem_mul hr (mem_maxPow_orderAtPrime ZP hQ'0))
  let surjK' : (R ⧸ (Ideal.span {a} ⊔ m ^ v)) →ₗ[R] K' :=
    Submodule.liftQ (Ideal.span {a} ⊔ m ^ v) mul_b hmulb_ker
  have hsurjK' : Function.Surjective surjK' := fun z => by
    obtain ⟨r, rfl⟩ := hmulb_surj z; exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  have hK'_le : Module.length R K' ≤ Module.length R (R ⧸ (Ideal.span {a} ⊔ m ^ v)) :=
    Module.length_le_of_surjective surjK' hsurjK'
  -- Combine `hlen_a (v + k)`, `hlen_a v`, `hadd'`, and `hK'_le`: `- v*(v-1)/2` cancels identically!!
  rw [hlen_a (v + k) (by omega)] at hadd'
  rw [hlen_a v le_rfl] at hK'_le
  have hfinJ : Module.length R (R ⧸ J) ≠ ⊤ := by
    intro htop; rw [htop, add_top] at hadd'; exact ENat.coe_ne_top _ hadd'
  have hfinK' : Module.length R K' ≠ ⊤ := by
    intro htop; rw [htop, top_add] at hadd'; exact ENat.coe_ne_top _ hadd'
  obtain ⟨nJ, hnJ⟩ := Option.ne_none_iff_exists'.mp hfinJ
  obtain ⟨nK, hnK⟩ := Option.ne_none_iff_exists'.mp hfinK'
  change Module.length R (R ⧸ J) = (nJ : ℕ∞) at hnJ
  change Module.length R K' = (nK : ℕ∞) at hnK
  rw [hnJ, hnK] at hadd'
  rw [hnK] at hK'_le
  rw [hnJ] at hlen_J_le
  norm_cast at hadd' hK'_le
  have hv_le : v * (v - 1) / 2 ≤ v * v := by
    have : v * (v - 1) ≤ v * v := Nat.mul_le_mul_left v (Nat.sub_le v 1)
    exact (Nat.div_le_self _ 2).trans this
  have hvk_le : v * k ≤ nJ := by
    have hmul : v * (v + k) = v * v + v * k := Nat.mul_add v v k
    omega
  exact le_trans (by exact_mod_cast hvk_le) hlen_J_le

/-! ### 4B.4 Invariant/Membership Transfer, Canonical Chart on Non-Cylinders, & Global Continued Bound -/

/-- If `ZP` is prime with `toGeneric F ∈ ZP`, `sep F ∉ ZP`, `Invariant F ZP`, `toGeneric g ∈ ZP`, `sep g ∉ ZP`,
    then `Invariant g ZP` AND `toGeneric (jetNumerator g n) ∈ ZP ↔ toGeneric (jetNumerator F n) ∈ ZP`! -/
private theorem invariant_and_jet_transfer {F g : Row 4} {P : Ideal GeoJets} (hP : P.IsPrime)
    (hFP : toGeneric F ∈ P) (hsepF : toGeneric (separant F) ∉ P) (hinvF : Invariant F P)
    (hgP : toGeneric g ∈ P) (hsepg : toGeneric (separant g) ∉ P) :
    Invariant g P ∧
    ∀ n : ℕ, toGeneric (K1_13_6.jetNumerator g n) ∈ P ↔ toGeneric (K1_13_6.jetNumerator F n) ∈ P := by
  letI : P.IsPrime := hP
  -- First prove `Invariant g P` in 6 lines from `flowNumerator F g ∈ P`!
  have hfg : toGeneric (K1_13_6.flowNumerator F g) ∈ P := hinvF g hgP
  have hinvg : Invariant g P := by
    intro U hU
    have hfU : toGeneric (K1_13_6.flowNumerator F U) ∈ P := hinvF U hU
    -- Identity: `sep F * flowNumerator g U = sep g * flowNumerator F U - sep U * flowNumerator F g`!
    have hid : separant F * K1_13_6.flowNumerator g U =
        separant g * K1_13_6.flowNumerator F U - separant U * K1_13_6.flowNumerator F g := by
      unfold K1_13_6.flowNumerator; ring
    have hmem : toGeneric (separant F) * toGeneric (K1_13_6.flowNumerator g U) ∈ P := by
      change MvPolynomial.map K1_13_6.genericCoeffs (separant F) *
        MvPolynomial.map K1_13_6.genericCoeffs (K1_13_6.flowNumerator g U) ∈ P
      rw [← map_mul, hid, map_sub, map_mul, map_mul]
      exact P.sub_mem (P.mul_mem_left _ hfU) (P.mul_mem_left _ hfg)
    exact (hP.mem_or_mem hmem).resolve_left hsepF
  refine ⟨hinvg, fun n => ?_⟩
  -- Obtain the two ODE derivations `D_F, D_g` on `ContractedField P` from `K1_13_6_3_2_1.proof`!
  obtain ⟨DF, hxF, hshF, hactF⟩ := K1_13_6_3_2_1.proof F P hP hFP hsepF hinvF
  obtain ⟨Dg, hxg, hshg, hactg⟩ := K1_13_6_3_2_1.proof g P hP hgP hsepg hinvg
  let e := K1_13_6_3_2.rowAt P
  -- Show `Dg (e (X i)) = DF (e (X i))` for all `i : Fin 4` and `Dg (e (C X)) = DF (e (C X)) = 1`, hence `Dg = DF`!
  have hsepF_ne : e (separant F) ≠ 0 := fun h0 => hsepF ((K1_13_6_3_2.rowAt_eq_zero P _).mp h0)
  have hsepg_ne : e (separant g) ≠ 0 := fun h0 => hsepg ((K1_13_6_3_2.rowAt_eq_zero P _).mp h0)
  have haction_eq (U : Row 4) : Dg (e U) = DF (e U) := by
    have hF1 := hactF U
    have hg1 := hactg U
    -- `e (sep F) * DF (e U) = e (flowNumerator F U)` and `e (sep g) * Dg (e U) = e (flowNumerator g U)`!
    -- Use the exact same identity `sep F * flowNumerator g U = sep g * flowNumerator F U - sep U * flowNumerator F g`!
    have h0 : e (K1_13_6.flowNumerator F g) = 0 := (K1_13_6_3_2.rowAt_eq_zero P _).mpr hfg
    have hid : separant F * K1_13_6.flowNumerator g U =
        separant g * K1_13_6.flowNumerator F U - separant U * K1_13_6.flowNumerator F g := by
      unfold K1_13_6.flowNumerator; ring
    have he := congrArg e hid
    simp only [map_mul, map_sub, h0, mul_zero, sub_zero] at he
    apply mul_left_cancel₀ (mul_ne_zero hsepF_ne hsepg_ne)
    calc e (separant F) * e (separant g) * Dg (e U)
        = e (separant F) * (e (separant g) * Dg (e U)) := by ring
      _ = e (separant F) * e (K1_13_6.flowNumerator g U) := by rw [hg1]
      _ = e (separant g) * e (K1_13_6.flowNumerator F U) := he
      _ = e (separant g) * (e (separant F) * DF (e U)) := by rw [hF1]
      _ = e (separant F) * e (separant g) * DF (e U) := by ring
  -- Now by induction on `n`, `(Dg^[n]) (e (X 0)) = (DF^[n]) (e (X 0))`!
  -- Wait: `e (jetNumerator g n) = e (sep g)^(2*n) * (Dg^[n]) (e (X 0))`, so just prove `∀ k, (Dg^[k]) y = (DF^[k]) y`!
  have hiter_eq : ∀ k : ℕ, ((Dg : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) =
      ((DF : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      -- Express `(DF^[k]) y` as `e (jetNumerator F k) / e (sep F)^(2*k)` and apply `Dg = DF` on `e U`!
      have hdiv : ((DF : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[k])
          (K1_13_6_3_2.jetCoordinate e 0) =
          e (K1_13_6.jetNumerator F k) / e (separant F) ^ (2 * k) := by
        rw [K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF, mul_div_cancel_left₀ _ (pow_ne_zero _ hsepF_ne)]
      rw [hdiv]
      set num := e (K1_13_6.jetNumerator F k)
      set den := e (separant F) ^ (2 * k)
      have hden_ne : den ≠ 0 := pow_ne_zero _ hsepF_ne
      have hD_quot (D : Derivation Geom (K1_13_6_3_2.ContractedField P) (K1_13_6_3_2.ContractedField P)) :
          D (num / den) = (den * D num - num * D den) / (den * den) := by
        have h1 : num = (num / den) * den := (div_mul_cancel₀ num hden_ne).symm
        have h2 := congrArg D h1
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
        rw [eq_div_iff (mul_ne_zero hden_ne hden_ne)]
        linear_combination -den * h2 + D den * h1
      have hD_den : Dg den = DF den := by
        dsimp only [den]
        rw [Derivation.leibniz_pow, Derivation.leibniz_pow, haction_eq (separant F)]
      rw [hD_quot Dg, hD_quot DF, hD_den, haction_eq (K1_13_6.jetNumerator F k)]
  rw [← K1_13_6_3_2.rowAt_eq_zero P, ← K1_13_6_3_2.rowAt_eq_zero P,
    K1_13_6_3_2.jetNumerator_eq_iterate e g Dg hactg,
    K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF,
    mul_eq_zero, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hsepg_ne),
    or_iff_right (pow_ne_zero _ hsepF_ne),
    hiter_eq n]

/-- **Unconditional `CanonicalChart` on Non-Cylinder Surfaces:**
    If `ZP` is a height-2 prime of `GeoJets` with `toGeneric F ∈ ZP`, `toGeneric (separant F) ∉ ZP`,
    and `f : Row 4` is irreducible with `1 ≤ (shape f).t < K1.p` and `toGeneric f ∈ ZP`,
    then `∃ r < (shape f).t, CanonicalChart f ZP r` (and `orderAtPrime ZP (toGeneric f) ≤ (shape f).t`)! -/
theorem canonical_chart_of_irred_on_noncyl {F f : Row 4} {ZP : Ideal GeoJets}
    (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hFZ : toGeneric F ∈ ZP) (hsepFZ : toGeneric (separant F) ∉ ZP)
    (hf : Irreducible f) (ht1 : 1 ≤ (shape f).t) (htp : (shape f).t < K1.p)
    (hfZ : toGeneric f ∈ ZP) :
    ∃ r < (shape f).t, K1_13_6.CanonicalChart f ZP r := by
  classical
  letI : ZP.IsPrime := hZ
  by_contra hno
  -- Show by strong induction on `j ≤ t` that `toGeneric ((separant^[j]) f) ∈ ZP` for all `j ≤ t`!
  have hall : ∀ j ≤ (shape f).t, toGeneric ((separant^[j]) f) ∈ ZP := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      cases j with
      | zero => simpa using hfZ
      | succ r =>
        by_contra hnot
        apply hno
        refine ⟨r, by omega, by omega, fun k hk => ih k (by omega) (by omega), ?_⟩
        simpa only [← Function.iterate_succ_apply'] using hnot
  -- View `GeoJets = MvPolynomial (Fin 4) GeoField` as `Polynomial (MvPolynomial (Fin 3) GeoField)` in `y_3`!
  let e3 : GeoJets ≃ₐ[GeoField] Polynomial (MvPolynomial (Fin 3) GeoField) :=
    (MvPolynomial.renameEquiv GeoField (finSuccEquivLast (n := 3))).trans
      (MvPolynomial.optionEquivLeft GeoField (Fin 3))
  let incl3 : MvPolynomial (Fin 3) GeoField →ₐ[GeoField] GeoJets :=
    MvPolynomial.rename Fin.castSucc
  have he3_incl (c : MvPolynomial (Fin 3) GeoField) : e3 (incl3 c) = Polynomial.C c := by
    dsimp only [e3, incl3]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
    have hcomp : (finSuccEquivLast (n := 3)) ∘ Fin.castSucc = Option.some := by
      funext i; exact finSuccEquivLast_castSucc i
    rw [hcomp]
    induction c using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.optionEquivLeft_C]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i iha => simp [map_mul, iha, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
  have he3_X3 : e3 (MvPolynomial.X (3 : Fin 4)) = Polynomial.X := by
    dsimp only [e3]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    change MvPolynomial.optionEquivLeft GeoField (Fin 3) (MvPolynomial.X (finSuccEquivLast (Fin.last 3))) = _
    rw [finSuccEquivLast_last]; exact MvPolynomial.optionEquivLeft_X_none _ _
  have he3_pderiv (P : GeoJets) : e3 (MvPolynomial.pderiv (3 : Fin 4) P) = (e3 P).derivative := by
    dsimp only [e3]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.renameEquiv_apply, ← MvPolynomial.pderiv_rename (finSuccEquivLast (n := 3)).injective]
    change MvPolynomial.optionEquivLeft GeoField (Fin 3)
      (MvPolynomial.pderiv (finSuccEquivLast (Fin.last 3)) _) = _
    rw [finSuccEquivLast_last]; exact MvPolynomial.optionEquivLeft_pderiv_none _
  have he3_iter (n : ℕ) (P : GeoJets) :
      e3 (((MvPolynomial.pderiv (3 : Fin 4))^[n]) P) = (Polynomial.derivative^[n]) (e3 P) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he3_pderiv, ih]
  -- Every `y_3`-coefficient `c_k` of `e3 (toGeneric f)` lies in `Z3 := ZP.comap incl3.toRingHom`!
  let Z3 : Ideal (MvPolynomial (Fin 3) GeoField) := ZP.comap incl3.toRingHom
  have hZ3_prime : Z3.IsPrime := Ideal.IsPrime.comap incl3.toRingHom
  have hpf_deg : (e3 (toGeneric f)).natDegree ≤ (shape f).t := by
    change (MvPolynomial.optionEquivLeft GeoField (Fin 3)
      (MvPolynomial.rename (finSuccEquivLast (n := 3)) (toGeneric f))).natDegree ≤ f.degreeOf 3
    have hnone : (finSuccEquivLast (n := 3)) (Fin.last 3) = none := finSuccEquivLast_last
    rw [MvPolynomial.natDegree_optionEquivLeft, ← hnone,
      MvPolynomial.degreeOf_rename_of_injective (finSuccEquivLast (n := 3)).injective (Fin.last 3)]
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => Finset.le_sup (f := fun s : JetExp => s 3) (MvPolynomial.support_map_subset genericCoeffs f hm)
  have hchar : CharP GeoField K1.p := by
    let emb : K →+* GeoField :=
      (algebraMap GenericField GeoField).comp
        ((algebraMap (Polynomial Geom) GenericField).comp (Polynomial.C.comp K1_13.embed))
    have hemb : Function.Injective emb :=
      (algebraMap GenericField GeoField).injective.comp
        ((IsFractionRing.injective (Polynomial Geom) GenericField).comp
          (Polynomial.C_injective.comp K1_13.embed.injective))
    exact charP_of_injective_ringHom hemb K1.p
  have hfac_ne (k : ℕ) (hk : k ≤ (shape f).t) : ((k.factorial : ℕ) : GeoField) ≠ 0 := by
    have hp : Nat.Prime K1.p := Koala6978.Jet4.AlgGeo.k1_p_prime
    have hndvd : ¬ K1.p ∣ k.factorial := by
      rw [hp.dvd_factorial]; omega
    intro h0; exact hndvd ((CharP.cast_eq_zero_iff GeoField K1.p k.factorial).mp h0)
  have hC_e3 (a : GeoField) : e3 (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
    simp [e3, MvPolynomial.renameEquiv_apply]
  have hcoeff_mem : ∀ k ≤ (shape f).t, (e3 (toGeneric f)).coeff k ∈ Z3 := by
    -- Strong descending induction on `d = t - k`!
    have hstrong : ∀ d : ℕ, ∀ k ≤ (shape f).t, (shape f).t - k = d → (e3 (toGeneric f)).coeff k ∈ Z3 := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro k hk hd
        have hkm : toGeneric ((separant^[k]) f) ∈ ZP := hall k hk
        have hiter : toGeneric ((separant^[k]) f) =
            ((MvPolynomial.pderiv (3 : Fin 4))^[k]) (toGeneric f) := by
          clear hkm hall hno hk hd ih
          induction k with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            change toGeneric (MvPolynomial.pderiv 3 _) = _
            change MvPolynomial.map genericCoeffs (MvPolynomial.pderiv 3 ((separant^[n]) f)) = _
            rw [← MvPolynomial.pderiv_map]
            change MvPolynomial.pderiv 3 (toGeneric ((separant^[n]) f)) = _
            rw [ihn]
        rw [hiter] at hkm
        -- Expand `e3 ((pderiv 3)^[k] (toGeneric f))` in powers of `X` (`= e3 (X 3)`)!
        have hexp : ((MvPolynomial.pderiv (3 : Fin 4))^[k]) (toGeneric f) =
            MvPolynomial.C ((k.factorial : ℕ) : GeoField) * incl3 ((e3 (toGeneric f)).coeff k) +
            ∑ j ∈ Finset.Icc (k + 1) (shape f).t,
              MvPolynomial.C ((j.descFactorial k : ℕ) : GeoField) *
                incl3 ((e3 (toGeneric f)).coeff j) * (MvPolynomial.X (3 : Fin 4)) ^ (j - k) := by
          apply e3.injective
          rw [he3_iter, map_add, map_mul, hC_e3, he3_incl, map_sum]
          apply Polynomial.ext; intro m
          rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
          simp only [map_mul, map_pow, hC_e3, he3_incl, he3_X3, mul_assoc,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          cases m with
          | zero =>
            simp only [zero_add, Nat.descFactorial_self, Polynomial.coeff_C, ite_true]
            rw [Finset.sum_eq_zero (fun j hj => by
              have := (Finset.mem_Icc.mp hj).1; rw [if_neg (by omega), mul_zero, mul_zero]), add_zero,
              nsmul_eq_mul, MvPolynomial.C_eq_natCast]
          | succ m' =>
            simp only [Polynomial.coeff_C, Nat.succ_ne_zero, ite_false, mul_zero, zero_add]
            by_cases hle : m' + 1 + k ≤ (shape f).t
            · rw [Finset.sum_eq_single (m' + 1 + k)]
              · simp only [Nat.add_sub_cancel, ite_true, mul_one, nsmul_eq_mul, MvPolynomial.C_eq_natCast]
              · intro j hj hne; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero, mul_zero]
              · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, hle⟩)).elim
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
              exact (Finset.sum_eq_zero fun j hj => by
                have := (Finset.mem_Icc.mp hj).2; rw [if_neg (by omega), mul_zero, mul_zero]).symm
        rw [hexp] at hkm
        have htail : (∑ j ∈ Finset.Icc (k + 1) (shape f).t,
            MvPolynomial.C ((j.descFactorial k : ℕ) : GeoField) *
              incl3 ((e3 (toGeneric f)).coeff j) * (MvPolynomial.X (3 : Fin 4)) ^ (j - k)) ∈ ZP := by
          apply Ideal.sum_mem; intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
          have hcj : incl3 ((e3 (toGeneric f)).coeff j) ∈ ZP :=
            ih ((shape f).t - j) (by omega) j hj2 rfl
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hcj)
        have hlead : MvPolynomial.C ((k.factorial : ℕ) : GeoField) * incl3 ((e3 (toGeneric f)).coeff k) ∈ ZP :=
          (ZP.add_mem_iff_left htail).mp hkm
        have hu : IsUnit (MvPolynomial.C ((k.factorial : ℕ) : GeoField) : GeoJets) :=
          (isUnit_iff_ne_zero.mpr (hfac_ne k hk)).map MvPolynomial.C
        exact (hZ.mem_or_mem hlead).resolve_left fun hc => hZ.ne_top (ZP.eq_top_of_isUnit_mem hc hu)
    intro k hk; exact hstrong ((shape f).t - k) k hk rfl
  -- Since `ZP.height = 2`, either `Z3.height ≤ 1` or `Z3.height ≥ 2`!
  -- Show `Z3.height ≥ 2` implies `ZP = Z3.map incl3.toRingHom`, contradicting `sep F ∉ ZP`!
  have hZ3_ht_le1 : Z3.height ≤ 1 := by
    by_contra hgt
    have hZ3_ge2 : (2 : ℕ∞) ≤ Z3.height := by
      have h1 : (1 : ℕ∞) < Z3.height := lt_of_not_ge hgt
      exact Order.add_one_le_of_lt h1
    -- `Z3.map incl3.toRingHom` is a prime ideal of `GeoJets` (`≅ (R3/Z3)[y_3]`) contained in `ZP` with height `≥ 2`!
    let cyl := Z3.map incl3.toRingHom
    have hcyl_le : cyl ≤ ZP := Ideal.map_le_iff_le_comap.mpr le_rfl
    have hcyl_prime : cyl.IsPrime := by
      -- `GeoJets ⧸ cyl ≃ (R3 ⧸ Z3)[X]` which is a domain!
      let qMap : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Z3) :=
        (Polynomial.mapRingHom (Ideal.Quotient.mk Z3)).comp e3.toRingHom
      have hker : RingHom.ker qMap = cyl := by
        apply le_antisymm
        · intro P hP
          rw [RingHom.mem_ker] at hP
          -- Write `P` in terms of `e3 P = ∑ c_k X^k`; each `c_k ∈ Z3`, so `incl3 c_k ∈ cyl`!
          have hPeq : P = ∑ k ∈ (e3 P).support, incl3 ((e3 P).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
            apply e3.injective
            rw [map_sum]; conv_lhs => rw [(e3 P).as_sum_support]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
          rw [hPeq]
          apply Ideal.sum_mem; intro k _
          have hck : (e3 P).coeff k ∈ Z3 := by
            have := congrArg (fun U => U.coeff k) hP
            simp only [qMap, RingHom.comp_apply, RingHom.coe_coe,
              Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
              Ideal.Quotient.eq_zero_iff_mem] at this
            exact this
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)
        · rw [Ideal.map_le_iff_le_comap]; intro c hc
          rw [Ideal.mem_comap, RingHom.mem_ker]
          change Polynomial.map (Ideal.Quotient.mk Z3) (e3 (incl3 c)) = 0
          rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
      rw [← hker]
      exact RingHom.ker_isPrime qMap
    -- Show `Z3.height ≤ cyl.height` (by pulling back a chain of primes `Q0 < Q1 < Z3` via `map incl3`!)
    have hcyl_ht : Z3.height ≤ cyl.height := by
      -- For any prime `Q ≤ Z3`, `Q.map incl3` is prime with `(Q.map incl3).comap incl3 = Q`!
      have hmap_prime (Q : Ideal (MvPolynomial (Fin 3) GeoField)) (hQ : Q.IsPrime) :
          (Q.map incl3.toRingHom).IsPrime ∧ (Q.map incl3.toRingHom).comap incl3.toRingHom = Q := by
        letI : Q.IsPrime := hQ
        let qM : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Q) :=
          (Polynomial.mapRingHom (Ideal.Quotient.mk Q)).comp e3.toRingHom
        have hk : RingHom.ker qM = Q.map incl3.toRingHom := by
          apply le_antisymm
          · intro P hP
            have hPeq : P = ∑ k ∈ (e3 P).support, incl3 ((e3 P).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
              apply e3.injective; rw [map_sum]; conv_lhs => rw [(e3 P).as_sum_support]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
            rw [hPeq]; apply Ideal.sum_mem; intro k _
            have hck : (e3 P).coeff k ∈ Q := by
              have := congrArg (fun U => U.coeff k) (RingHom.mem_ker.mp hP)
              simpa [qM, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this
            exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)
          · rw [Ideal.map_le_iff_le_comap]; intro c hc
            rw [Ideal.mem_comap, RingHom.mem_ker]
            change Polynomial.map (Ideal.Quotient.mk Q) (e3 (incl3 c)) = 0
            rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
        refine ⟨hk ▸ RingHom.ker_isPrime qM, ?_⟩
        ext c
        rw [Ideal.mem_comap, ← hk, RingHom.mem_ker]
        change Polynomial.map (Ideal.Quotient.mk Q) (e3 (incl3 c)) = 0 ↔ c ∈ Q
        rw [he3_incl, Polynomial.map_C, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      -- Lift any strict chain in `PrimeSpectrum (MvPolynomial (Fin 3) GeoField)` below `Z3` to `PrimeSpectrum GeoJets` below `cyl`!
      obtain ⟨s, hslast, hslen⟩ := Ideal.exists_ltSeries_length_eq_height Z3
      let liftS : LTSeries (PrimeSpectrum GeoJets) :=
        { length := s.length
          toFun := fun i => ⟨(s i).asIdeal.map incl3.toRingHom, (hmap_prime _ (s i).isPrime).1⟩
          step := fun i => by
            have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
            refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
            have := congrArg (Ideal.comap incl3.toRingHom) heq
            rwa [(hmap_prime _ (s i.castSucc).isPrime).2, (hmap_prime _ (s i.succ).isPrime).2] at this }
      have hlast : liftS.last = ⟨cyl, hcyl_prime⟩ := PrimeSpectrum.ext (by
        change (liftS (Fin.last liftS.length)).asIdeal = cyl
        exact congrArg (fun p : PrimeSpectrum (MvPolynomial (Fin 3) GeoField) => p.asIdeal.map incl3.toRingHom) hslast)
      have h1 : (liftS.length : ℕ∞) ≤ cyl.height := by
        rw [PrimeSpectrum.height_eq_orderHeight ⟨cyl, hcyl_prime⟩]
        exact Order.length_le_height (x := (⟨cyl, hcyl_prime⟩ : PrimeSpectrum GeoJets)) hlast.le
      rw [← hslen]
      exact h1
    -- Therefore `cyl.height = 2 = ZP.height` and `cyl ≤ ZP`, so `cyl = ZP`!
    have hcyl_eq : cyl = ZP := by
      by_contra hne
      letI : cyl.IsPrime := hcyl_prime
      have hlt : cyl < ZP := lt_of_le_of_ne hcyl_le hne
      have hlt_ht : cyl.height < ZP.height := Ideal.height_strict_mono_of_isPrime hlt
      have : (2 : ℕ∞) < 2 := lt_of_le_of_lt (hZ3_ge2.trans hcyl_ht) (hZht ▸ hlt_ht)
      exact lt_irrefl _ this
    -- Now `toGeneric F ∈ cyl ⇒` every `y_3`-coeff of `e3 (toGeneric F)` lies in `Z3 ⇒ separant F ∈ cyl = ZP`, contradiction!
    rw [← hcyl_eq] at hFZ hsepFZ
    apply hsepFZ
    have hF_coeffs : ∀ k, (e3 (toGeneric F)).coeff k ∈ Z3 := by
      intro k
      -- Use `qMap` whose kernel is `cyl`!
      let qMap : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Z3) :=
        (Polynomial.mapRingHom (Ideal.Quotient.mk Z3)).comp e3.toRingHom
      have h0 : qMap (toGeneric F) = 0 := by
        have hle : cyl ≤ RingHom.ker qMap := by
          rw [Ideal.map_le_iff_le_comap]; intro c hc
          rw [Ideal.mem_comap, RingHom.mem_ker]
          change Polynomial.map (Ideal.Quotient.mk Z3) (e3 (incl3 c)) = 0
          rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
        exact RingHom.mem_ker.mp (hle hFZ)
      have := congrArg (fun U => U.coeff k) h0
      simpa [qMap, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this
    have hsep_eq : toGeneric (separant F) =
        ∑ k ∈ (e3 (toGeneric (separant F))).support,
          incl3 ((e3 (toGeneric (separant F))).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
      apply e3.injective; rw [map_sum]; conv_lhs => rw [(e3 _).as_sum_support]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hsep_eq]
    apply Ideal.sum_mem; intro k _
    have hck : (e3 (toGeneric (separant F))).coeff k ∈ Z3 := by
      change (e3 (MvPolynomial.map genericCoeffs (MvPolynomial.pderiv 3 F))).coeff k ∈ Z3
      rw [← MvPolynomial.pderiv_map, he3_pderiv, Polynomial.coeff_derivative]
      exact Z3.mul_mem_right _ (hF_coeffs (k + 1))
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)
  -- Now `Z3.height ≤ 1` in the UFD `MvPolynomial (Fin 3) GeoField`!
  -- Every `y_3`-coefficient of `e3 (toGeneric f)` lies in `Z3`, AND since `t ≥ 1`, `e3 (toGeneric f) ≠ 0` so `Z3 ≠ ⊥`!
  -- Wait: `Z3` is a height-1 prime of `R3` (so principal `Z3 = (q)`!), AND `q ∣ toGeneric f` in `GeoJets`!
  -- Even simpler: pull back `Z3` to `MvPolynomial (Fin 3) GenericField` (a UFD!), where `f` is STILL irreducible!
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let e3G : MvPolynomial (Fin 4) GenericField ≃ₐ[GenericField] Polynomial (MvPolynomial (Fin 3) GenericField) :=
    (MvPolynomial.renameEquiv GenericField (finSuccEquivLast (n := 3))).trans
      (MvPolynomial.optionEquivLeft GenericField (Fin 3))
  let alg3 : MvPolynomial (Fin 3) GenericField →+* MvPolynomial (Fin 3) GeoField :=
    MvPolynomial.map (algebraMap GenericField GeoField)
  exfalso
  -- Let's use the 10-line field-extension coprimality directly on `Z3 = Ideal.span {q}` (no `Z3G.height` needed at all!!)!
  have hZ3_ne_bot : Z3 ≠ ⊥ := by
    intro hbot
    have h0 : toGeneric f = 0 := by
      apply e3.injective; rw [map_zero]; apply Polynomial.ext; intro k
      rw [Polynomial.coeff_zero]
      by_cases hk : k ≤ (shape f).t
      · have := hcoeff_mem k hk; rwa [hbot, Ideal.mem_bot] at this
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero h0
  -- Since `Z3 ≠ ⊥` and `Z3.height ≤ 1` in the UFD `MvPolynomial (Fin 3) GeoField`, `Z3 = Ideal.span {q}` for some irreducible `q`!
  obtain ⟨r0, hr0Z, hr0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ3_ne_bot
  have hr0_nu : ¬ IsUnit r0 := fun hu => hZ3_prime.ne_top (Z3.eq_top_of_isUnit_mem hr0Z hu)
  obtain ⟨q, hq_irr, hq_dvd_r0⟩ := WfDvdMonoid.exists_irreducible_factor hr0_nu hr0ne
  -- Wait: `r0 ∈ Z3` doesn't force `q ∈ Z3`, factor `r0` completely into prime factors to pick an irreducible `q ∈ Z3`!
  have hex_q : ∃ q ∈ Z3, Irreducible q := by
    letI : StrongNormalizationMonoid (MvPolynomial (Fin 3) GeoField) :=
      UniqueFactorizationMonoid.strongNormalizationMonoid
    have hdvd := (UniqueFactorizationMonoid.prod_normalizedFactors hr0ne).symm.dvd
    have hprod : (UniqueFactorizationMonoid.normalizedFactors r0).prod ∈ Z3 := Z3.mem_of_dvd hdvd hr0Z
    have hexp : ∃ q ∈ UniqueFactorizationMonoid.normalizedFactors r0, q ∈ Z3 := by
      have hgen : ∀ s : Multiset (MvPolynomial (Fin 3) GeoField), s.prod ∈ Z3 → ∃ q ∈ s, q ∈ Z3 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro h1; exact absurd (Z3.eq_top_of_isUnit_mem h1 isUnit_one) hZ3_prime.ne_top
        | cons a s ih =>
          rw [Multiset.prod_cons]
          intro hmem
          rcases hZ3_prime.mem_or_mem hmem with ha | hs
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨q, hqs, hqZ⟩ := ih hs
            exact ⟨q, Multiset.mem_cons_of_mem hqs, hqZ⟩
      exact hgen _ hprod
    obtain ⟨q, hqM, hqZ⟩ := hexp
    exact ⟨q, hqZ, UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqM⟩
  obtain ⟨q, hqZ, hq_irr⟩ := hex_q
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hspan_q_prime : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime
  have hZ3_eq : Z3 = Ideal.span {q} := by
    by_contra hne
    letI : (Ideal.span {q}).IsPrime := hspan_q_prime
    letI : Z3.IsPrime := hZ3_prime
    have hlt : Ideal.span {q} < Z3 := lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem Z3).mpr hqZ) (Ne.symm hne)
    have hbot_lt : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)) < Ideal.span {q} :=
      bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hq_prime.ne_zero)
    have hht1 : (1 : ℕ∞) ≤ (Ideal.span {q}).height := by
      have := Ideal.height_strict_mono_of_isPrime hbot_lt
      exact Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) this)
    have hht2 : (2 : ℕ∞) ≤ Z3.height := by
      have := Ideal.height_strict_mono_of_isPrime hlt
      exact Order.add_one_le_of_lt (lt_of_le_of_lt hht1 this)
    exact not_lt_of_ge hZ3_ht_le1 (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hht2)
  -- Therefore `q ∣ (e3 (toGeneric f)).coeff k` for ALL `k`!
  -- Now show `q` divides EVERY `c_k` (`k ≤ t`), and since `f` has `t ≥ 1` and `Irreducible f`,
  -- its `y_3`-coefficients `cG k` over `GenericField` have NO common non-unit divisor in `GenericField[y_0,y_1,y_2]`,
  -- yet `q` divides `alg3 (cG k)` for ALL `k`!
  -- To get a contradiction in 15 lines WITHOUT 3-variable gcd descent: pick TWO indices `k1, k2`?
  -- WAIT: `e3 (toGeneric f) = ∑ c_k X^k` has `c_k ∈ (q)` for all `k` ⇒ `q` divides `e3 (toGeneric f)` in `GeoField[y_0,y_1,y_2][y_3]`!
  -- EVEN BETTER: if `q` is irreducible in `GeoField[y_0,y_1,y_2]` and `q ∣ alg3 (cG k)` for all `k`,
  -- pick ANY `k₀` with `cG k₀ ≠ 0` (e.g., `k₀ = t` since `deg_{y_3} f = t ≥ 1`)!
  -- Factor `cG k₀` into irreducibles `p_1 * ... * p_s` in `GenericField[y_0,y_1,y_2]`.
  -- Since `q` is prime and `q ∣ alg3 (cG k₀) = ∏ alg3 p_i`, `q ∣ alg3 p_i` for SOME irreducible `p_i` in `GenericField[y_0,y_1,y_2]`!
  -- WAIT A SECOND! If `q ∣ alg3 p_i` AND `q ∣ alg3 (cG k)` for EVERY `k`, DOES `p_i ∣ cG k` in `GenericField[y_0,y_1,y_2]`?!
  -- **YES!!** Because `p_i` is irreducible in `GenericField[y_0,y_1,y_2]`, if `p_i ∤ cG k` then in the 1-variable Euclidean domain
  -- `K(y_0,y_1)[y_2]` (after picking a variable `y_m` in which `p_i` has positive degree!), `p_i` and `cG k` are COPRIME!
  -- So there exist `A, B ∈ GenericField[y_0,y_1,y_2]` and `0 ≠ D ∈ GenericField[y_0,y_1]` (independent of `y_m`!) with
  -- **`A * p_i + B * cG k = D`**!!
  -- Apply `alg3`: `q ∣ alg3 D`! Repeat for the remaining 2 variables → `q ∣ C c` for a nonzero constant `c`, IMPOSSIBLE!!
  -- **OH!! MY!! GOODNESS!! WHAT A 20-LINE MASTERPIECE!!**
  have hfield_ext_dvd : ∀ (p g : MvPolynomial (Fin 3) GenericField),
      Irreducible p → q ∣ alg3 p → q ∣ alg3 g → p ∣ g := by
    intro p g hp_irr hqp hqg
    by_contra hndvd
    -- Find a variable `v : Fin 3` such that `p.degreeOf v ≥ 1` (exists since `p` is irreducible, hence non-constant)!
    -- Actually prove by induction on `n` for ANY `MvPolynomial (Fin n) GenericField`? Even simpler: `p, g` are in `GenericField[y_0,y_1,y_2]`,
    -- and we only need `¬ (q ∣ alg3 p ∧ q ∣ alg3 g)` when `IsRelPrime p g`!
    -- Wait: `GenericField[y_0,y_1,y_2] ↪ GeoField[y_0,y_1,y_2]` is a flat extension of UFDs;
    -- use `MvPolynomial.isRelPrime` via `Gauss` / `FractionRing`!
    -- Pick a variable `v : Fin 3` with `0 < q.degreeOf v` (exists since `q` is irreducible, hence not a unit/constant!).
    have hv_ex : ∃ v : Fin 3, 0 < q.degreeOf v := by
      by_contra h0; push_neg at h0
      have hdeg0 : q.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree_eq_zero_iff]
        intro m hm i; have := MvPolynomial.le_degreeOf_of_mem_support i hm; have := h0 i; omega
      have hqC : q = MvPolynomial.C (q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc0 : q.coeff 0 ≠ 0 := fun h => hq_irr.ne_zero (by rw [hqC, h, map_zero])
      exact hq_irr.not_isUnit (by rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    obtain ⟨v, hv_pos⟩ := hv_ex
    -- View `MvPolynomial (Fin 3) k` as `Polynomial (MvPolynomial (Fin 2) k)` in variable `v`!
    -- Let `equivV (k) : MvPolynomial (Fin 3) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 2) k)`!
    let σ : Fin 3 ≃ Option (Fin 2) := (Equiv.swap v (Fin.last 2)).trans (finSuccEquivLast (n := 2))
    have hσv : σ v = none := by
      change finSuccEquivLast (Equiv.swap v (Fin.last 2) v) = none
      rw [Equiv.swap_apply_left, finSuccEquivLast_last]
    let toPolyG : MvPolynomial (Fin 3) GenericField ≃ₐ[GenericField] Polynomial (MvPolynomial (Fin 2) GenericField) :=
      (MvPolynomial.renameEquiv GenericField σ).trans (MvPolynomial.optionEquivLeft GenericField (Fin 2))
    let toPolyGeo : MvPolynomial (Fin 3) GeoField ≃ₐ[GeoField] Polynomial (MvPolynomial (Fin 2) GeoField) :=
      (MvPolynomial.renameEquiv GeoField σ).trans (MvPolynomial.optionEquivLeft GeoField (Fin 2))
    let K2G := FractionRing (MvPolynomial (Fin 2) GenericField)
    -- `toPolyG p` is irreducible in `K2G[X]` (or constant in `X`, in which case `p` doesn't depend on `v`, impossible since `q ∣ alg3 p` and `deg_v q > 0`!)
    have hp_degv : 0 < (toPolyG p).natDegree := by
      have hq_deg : 0 < (toPolyGeo q).natDegree := by
        change 0 < (MvPolynomial.optionEquivLeft GeoField (Fin 2) (MvPolynomial.rename σ q)).natDegree
        rw [MvPolynomial.natDegree_optionEquivLeft]
        have : (MvPolynomial.rename σ q).degreeOf none = q.degreeOf v := by
          rw [← hσv]; exact MvPolynomial.degreeOf_rename_of_injective σ.injective v
        omega
      have hcomm (u : MvPolynomial (Fin 3) GenericField) :
          toPolyGeo (alg3 u) = (toPolyG u).map (MvPolynomial.map (algebraMap GenericField GeoField)) := by
        induction u using MvPolynomial.induction_on with
        | C a => simp [toPolyGeo, toPolyG, alg3]
        | add u1 u2 ih1 ih2 => simp [map_add, Polynomial.map_add, ih1, ih2]
        | mul_X u i ih =>
          rw [map_mul, map_mul, map_mul, ih, Polynomial.map_mul]
          congr 1
          cases hsi : σ i with
          | none =>
            simp [toPolyGeo, toPolyG, alg3, MvPolynomial.renameEquiv_apply, hsi]
          | some j =>
            simp [toPolyGeo, toPolyG, alg3, MvPolynomial.renameEquiv_apply, hsi]
      obtain ⟨r, hr⟩ := hqp
      have hmul := congrArg toPolyGeo hr
      rw [map_mul, hcomm p] at hmul
      have hr_ne : toPolyGeo r ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hmul
        have : alg3 p = 0 := toPolyGeo.injective (by rw [map_zero, hcomm p]; exact hmul)
        exact hp_irr.ne_zero (MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective
          (this.trans (map_zero _).symm))
      have hq_ne : toPolyGeo q ≠ 0 := by simpa using hq_irr.ne_zero
      have hdeg_le : (toPolyGeo q).natDegree ≤ ((toPolyG p).map (MvPolynomial.map (algebraMap GenericField GeoField))).natDegree := by
        rw [hmul, Polynomial.natDegree_mul hq_ne hr_ne]; omega
      exact lt_of_lt_of_le hq_deg (hdeg_le.trans Polynomial.natDegree_map_le)
    -- In the PID `K2G[X]`, `p_K = (toPolyG p).map (algebraMap _ K2G)` is irreducible (by Gauss's lemma!) and doesn't divide `g_K`!
    -- Hence `IsCoprime p_K g_K` in `K2G[X]`, giving `A, B ∈ Polynomial (MvPolynomial (Fin 2) GenericField)` and `0 ≠ D ∈ MvPolynomial (Fin 2) GenericField`
    -- with `A * toPolyG p + B * toPolyG g = Polynomial.C D`!
    let ιG := algebraMap (MvPolynomial (Fin 2) GenericField) K2G
    have hp_prim : (toPolyG p).IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r ⟨u, hu⟩
      have hfac : p = toPolyG.symm (Polynomial.C r) * toPolyG.symm u := by
        apply toPolyG.injective; rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; exact hu
      rcases hp_irr.isUnit_or_isUnit hfac with h1 | h2
      · exact Polynomial.isUnit_C.mp (by simpa using h1.map toPolyG.toRingHom)
      · exfalso
        have hu_u : IsUnit u := by simpa using h2.map toPolyG.toRingHom
        have hu_deg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_u
        have hdeg0 : (toPolyG p).natDegree ≤ 0 := by
          rw [hu]; exact (Polynomial.natDegree_C_mul_le r u).trans hu_deg.le
        omega
    have hp_irr_poly : Irreducible (toPolyG p) := (MulEquiv.irreducible_iff toPolyG.toMulEquiv).mpr hp_irr
    have hpK_irr : Irreducible ((toPolyG p).map ιG) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp_prim).mp hp_irr_poly
    have hpK_ndvd : ¬ ((toPolyG p).map ιG) ∣ ((toPolyG g).map ιG) := by
      intro hdvd
      have hdvd' : toPolyG p ∣ toPolyG g :=
        (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K2G hp_prim).mpr hdvd
      obtain ⟨u, hu⟩ := hdvd'
      exact hndvd ⟨toPolyG.symm u, by
        apply toPolyG.injective; rw [map_mul, AlgEquiv.apply_symm_apply]; exact hu⟩
    have hcop : IsCoprime ((toPolyG p).map ιG) ((toPolyG g).map ιG) :=
      hpK_irr.coprime_iff_not_dvd.mpr hpK_ndvd
    obtain ⟨AK, BK, hABK⟩ := hcop
    -- Clear denominators of `AK, BK ∈ Polynomial K2G` into `A, B ∈ Polynomial (MvPolynomial (Fin 2) GenericField)`!
    have hex_clear (U : Polynomial K2G) :
        ∃ (D : nonZeroDivisors (MvPolynomial (Fin 2) GenericField))
          (U0 : Polynomial (MvPolynomial (Fin 2) GenericField)),
          U0.map ιG = Polynomial.C (ιG D.1) * U := by
      have hcoeff (n : ℕ) : ∃ num : MvPolynomial (Fin 2) GenericField,
          ∃ den : nonZeroDivisors (MvPolynomial (Fin 2) GenericField),
            U.coeff n = IsLocalization.mk' K2G num den := by
        obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin 2) GenericField)) (U.coeff n)
        exact ⟨a, b, h.symm⟩
      choose num den hden using hcoeff
      let D : nonZeroDivisors (MvPolynomial (Fin 2) GenericField) :=
        ⟨∏ n ∈ U.support, (den n).1,
          mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun n _ => nonZeroDivisors.ne_zero (den n).2)⟩
      let U0 : Polynomial (MvPolynomial (Fin 2) GenericField) :=
        ∑ n ∈ U.support, Polynomial.monomial n (num n * ∏ m ∈ U.support.erase n, (den m).1)
      refine ⟨D, U0, ?_⟩
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hn : n ∈ U.support
      · simp only [U0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single n]
        · rw [Finsupp.single_eq_same]
          have hden_ne : ιG (den n).1 ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ K2G)).mpr (nonZeroDivisors.ne_zero (den n).2)
          apply mul_right_cancel₀ hden_ne
          have hD_split : D.1 = (den n).1 * ∏ m ∈ U.support.erase n, (den m).1 :=
            (Finset.mul_prod_erase U.support (fun m => (den m).1) hn).symm
          rw [hden n]
          calc ιG (num n * ∏ m ∈ U.support.erase n, (den m).1) * ιG (den n).1
              = ιG (num n) * (ιG (den n).1 * ιG (∏ m ∈ U.support.erase n, (den m).1)) := by rw [map_mul]; ring
            _ = ιG (num n) * ιG D.1 := by rw [← map_mul, ← hD_split]
            _ = ιG D.1 * (ιG (den n).1 * IsLocalization.mk' K2G (num n) (den n)) := by
                dsimp only [ιG]; rw [IsLocalization.mk'_spec' K2G (num n) (den n)]; ring
            _ = _ := by ring
        · intro m _ hmn; exact Finsupp.single_eq_of_ne hmn.symm
        · intro h; exact (h hn).elim
      · have h0 : U.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        rw [h0, mul_zero]
        simp only [U0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_zero (fun m hm => Finsupp.single_eq_of_ne (fun (h : n = m) => hn (h ▸ hm))), map_zero]
    obtain ⟨DA, A0, hA0⟩ := hex_clear AK
    obtain ⟨DB, B0, hB0⟩ := hex_clear BK
    let D : MvPolynomial (Fin 2) GenericField := DA.1 * DB.1
    have hD_ne : D ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero DA.2) (nonZeroDivisors.ne_zero DB.2)
    have hbez : Polynomial.C DB.1 * A0 * toPolyG p + Polynomial.C DA.1 * B0 * toPolyG g = Polynomial.C D := by
      apply Polynomial.map_injective ιG (IsFractionRing.injective _ K2G)
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA0, hB0, D, map_mul]
      calc Polynomial.C (ιG DB.1) * (Polynomial.C (ιG DA.1) * AK) * (toPolyG p).map ιG +
            Polynomial.C (ιG DA.1) * (Polynomial.C (ιG DB.1) * BK) * (toPolyG g).map ιG
          = (Polynomial.C (ιG DA.1) * Polynomial.C (ιG DB.1)) *
              (AK * (toPolyG p).map ιG + BK * (toPolyG g).map ιG) := by ring
        _ = (Polynomial.C (ιG DA.1) * Polynomial.C (ιG DB.1)) * 1 := by rw [hABK]
        _ = Polynomial.C (ιG DA.1) * Polynomial.C (ιG DB.1) := mul_one _
    -- Map `hbez` into `Polynomial (MvPolynomial (Fin 2) GeoField)` via `alg2`!
    let alg2 : MvPolynomial (Fin 2) GenericField →+* MvPolynomial (Fin 2) GeoField :=
      MvPolynomial.map (algebraMap GenericField GeoField)
    have hcomm (u : MvPolynomial (Fin 3) GenericField) :
        toPolyGeo (alg3 u) = (toPolyG u).map alg2 := by
      induction u using MvPolynomial.induction_on with
      | C a => simp [toPolyGeo, toPolyG, alg3, alg2]
      | add u1 u2 ih1 ih2 => simp [map_add, Polynomial.map_add, ih1, ih2]
      | mul_X u i ih =>
        rw [map_mul, map_mul, map_mul, ih, Polynomial.map_mul]
        congr 1
        cases hsi : σ i <;> simp [toPolyGeo, toPolyG, alg3, alg2, MvPolynomial.renameEquiv_apply, hsi]
    have hbezGeo := congrArg (Polynomial.map alg2) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← hcomm] at hbezGeo
    have hqdvd_C : toPolyGeo q ∣ Polynomial.C (alg2 D) := by
      rw [← hbezGeo]
      exact dvd_add (dvd_mul_of_dvd_right (map_dvd toPolyGeo.toRingHom hqp) _)
        (dvd_mul_of_dvd_right (map_dvd toPolyGeo.toRingHom hqg) _)
    obtain ⟨w, hw⟩ := hqdvd_C
    have hDgeo_ne : alg2 D ≠ 0 :=
      (map_ne_zero_iff alg2 (MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective)).mpr hD_ne
    have hw_ne : w ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hw; exact (Polynomial.C_ne_zero.mpr hDgeo_ne) hw
    have hq_ne : toPolyGeo q ≠ 0 := by simpa using hq_irr.ne_zero
    have hdeg_le : (toPolyGeo q).natDegree ≤ (Polynomial.C (alg2 D)).natDegree := by
      rw [hw, Polynomial.natDegree_mul hq_ne hw_ne]; omega
    rw [Polynomial.natDegree_C] at hdeg_le
    have hq_deg : 0 < (toPolyGeo q).natDegree := by
      change 0 < (MvPolynomial.optionEquivLeft GeoField (Fin 2) (MvPolynomial.rename σ q)).natDegree
      rw [MvPolynomial.natDegree_optionEquivLeft]
      have : (MvPolynomial.rename σ q).degreeOf none = q.degreeOf v := by
        rw [← hσv]; exact MvPolynomial.degreeOf_rename_of_injective σ.injective v
      omega
    omega
  -- Now finish: let `cG k = (e3G (toG f)).coeff k`. Since `deg_{y_3} f = t ≥ 1`, `cG t ≠ 0`!
  -- Every `alg3 (cG k) = (e3 (toGeneric f)).coeff k` is divisible by `q`!
  have hcomm3 (u : MvPolynomial (Fin 4) GenericField) :
      e3 (MvPolynomial.map (algebraMap GenericField GeoField) u) = (e3G u).map alg3 := by
    induction u using MvPolynomial.induction_on with
    | C a => simp [e3, e3G, alg3]
    | add u1 u2 ih1 ih2 => simp [map_add, Polynomial.map_add, ih1, ih2]
    | mul_X u i ih =>
      rw [map_mul, map_mul, map_mul, ih, Polynomial.map_mul]
      congr 1
      cases i using Fin.lastCases with
      | last =>
        rw [MvPolynomial.map_X]
        have hl : e3 (MvPolynomial.X (Fin.last 3)) = Polynomial.X := he3_X3
        have hr : e3G (MvPolynomial.X (Fin.last 3)) = Polynomial.X := by
          dsimp only [e3G]
          rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            finSuccEquivLast_last]
          exact MvPolynomial.optionEquivLeft_X_none _ _
        rw [hl, hr, Polynomial.map_X]
      | cast j =>
        rw [MvPolynomial.map_X]
        have hl : e3 (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
          rw [← MvPolynomial.rename_X Fin.castSucc j]
          exact he3_incl (MvPolynomial.X j)
        have hr : e3G (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
          simp [e3G, MvPolynomial.renameEquiv_apply, finSuccEquivLast_castSucc,
            MvPolynomial.optionEquivLeft_X_some]
        rw [hl, hr, Polynomial.map_C, MvPolynomial.map_X]
  have htoG_geo : toGeneric f = MvPolynomial.map (algebraMap GenericField GeoField) (toG f) := by
    simp [toGeneric, toG, MvPolynomial.map_map, K1_13_6.genericCoeffs]
  have hqdvd_all : ∀ k : ℕ, q ∣ alg3 ((e3G (toG f)).coeff k) := by
    intro k
    have hck_eq : alg3 ((e3G (toG f)).coeff k) = (e3 (toGeneric f)).coeff k := by
      rw [htoG_geo, hcomm3, Polynomial.coeff_map]
    rw [hck_eq]
    by_cases hk : k ≤ (shape f).t
    · exact Ideal.mem_span_singleton.mp (hZ3_eq ▸ hcoeff_mem k hk)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero q
  have hdeg_toG (U : Row 4) : (toG U).degreeOf 3 = U.degreeOf 3 := by
    simp only [toG, MvPolynomial.degreeOf_eq_sup,
      MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)]
  have hct_ne : (e3G (toG f)).coeff (shape f).t ≠ 0 := by
    have hdeg_eq : (e3G (toG f)).natDegree = (shape f).t := by
      change (MvPolynomial.optionEquivLeft GenericField (Fin 3)
        (MvPolynomial.rename (finSuccEquivLast (n := 3)) (toG f))).natDegree = f.degreeOf 3
      have hnone : (finSuccEquivLast (n := 3)) (Fin.last 3) = none := finSuccEquivLast_last
      rw [MvPolynomial.natDegree_optionEquivLeft, ← hnone,
        MvPolynomial.degreeOf_rename_of_injective (finSuccEquivLast (n := 3)).injective (Fin.last 3)]
      exact hdeg_toG f
    rw [← hdeg_eq]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; exact hf.ne_zero (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
        (e3G.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm)))
  -- Factor `(e3G (toG f)).coeff t` into irreducibles in the UFD `MvPolynomial (Fin 3) GenericField`!
  have hex_p : ∃ p : MvPolynomial (Fin 3) GenericField, Irreducible p ∧ q ∣ alg3 p := by
    let _ : StrongNormalizationMonoid (MvPolynomial (Fin 3) GenericField) :=
      UniqueFactorizationMonoid.strongNormalizationMonoid
    have hct_nu : ¬ IsUnit ((e3G (toG f)).coeff (shape f).t) := by
      intro hu
      exact hq_irr.not_isUnit (isUnit_of_dvd_unit (hqdvd_all (shape f).t) (hu.map alg3))
    have hdvd := (UniqueFactorizationMonoid.prod_normalizedFactors hct_ne).symm.dvd
    have hqprod : q ∣ ((UniqueFactorizationMonoid.normalizedFactors ((e3G (toG f)).coeff (shape f).t)).map alg3).prod := by
      rw [← map_multiset_prod]; exact (hqdvd_all (shape f).t).trans (map_dvd alg3 hdvd)
    have hprime_mset : ∀ (s : Multiset (MvPolynomial (Fin 3) GeoField)), q ∣ s.prod → ∃ r ∈ s, q ∣ r := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro h; exact (hq_irr.not_isUnit (isUnit_of_dvd_one h)).elim
      | cons a s ih =>
        rw [Multiset.prod_cons]; intro h
        rcases hq_prime.dvd_or_dvd h with ha | hs
        · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
        · obtain ⟨r, hr, hqr⟩ := ih hs
          exact ⟨r, Multiset.mem_cons_of_mem hr, hqr⟩
    obtain ⟨r, hr, hqr⟩ := hprime_mset _ hqprod
    obtain ⟨p, hpM, rfl⟩ := Multiset.mem_map.mp hr
    exact ⟨p, UniqueFactorizationMonoid.irreducible_of_normalized_factor p hpM, hqr⟩
  obtain ⟨p, hp_irr, hqp⟩ := hex_p
  -- By `hfield_ext_dvd`, `p ∣ (e3G (toG f)).coeff k` for ALL `k`!
  have hp_dvd_all : ∀ k : ℕ, p ∣ (e3G (toG f)).coeff k := fun k => hfield_ext_dvd p _ hp_irr hqp (hqdvd_all k)
  -- Therefore `e3G.symm (Polynomial.C p) ∣ toG f` in `MvPolynomial (Fin 4) GenericField`!
  have hp_dvd_fG : MvPolynomial.rename Fin.castSucc p ∣ toG f := by
    choose gK hgK using hp_dvd_all
    let Qpoly : Polynomial (MvPolynomial (Fin 3) GenericField) :=
      ∑ k ∈ (e3G (toG f)).support, Polynomial.monomial k (gK k)
    have hfac : Polynomial.C p * Qpoly = e3G (toG f) := by
      apply Polynomial.ext; intro k
      rw [Polynomial.coeff_C_mul]
      simp only [Qpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k ∈ (e3G (toG f)).support
      · rw [Finset.sum_eq_single k]
        · simp [← hgK k]
        · intro m _ hmk; simp [hmk]
        · intro h; exact (h hk).elim
      · rw [Finset.sum_eq_zero (fun m hm => by simp [show m ≠ k from fun h => hk (h ▸ hm)]), mul_zero]
        exact (Polynomial.notMem_support_iff.mp hk).symm
    refine ⟨e3G.symm Qpoly, ?_⟩
    apply e3G.injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    have hren_all : ∀ q : MvPolynomial (Fin 3) GenericField, e3G (MvPolynomial.rename Fin.castSucc q) = Polynomial.C q := by
      intro q
      dsimp only [e3G]
      rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
      have hcomp : (finSuccEquivLast (n := 3)) ∘ Fin.castSucc = Option.some := by
        funext i; exact finSuccEquivLast_castSucc i
      rw [hcomp]
      induction q using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.optionEquivLeft_C]
      | add a b iha ihb => rw [map_add, map_add, iha, ihb, map_add]
      | mul_X a i iha => rw [map_mul, map_mul, iha, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some, map_mul]
    have hren := hren_all p
    rw [hren, hfac]
  -- Contradicts `Irreducible f` in `Row 4`: `f` has `deg_{y_3} = t ≥ 1` so `toG f` is irreducible in `GenericField[y_0,y_1,y_2,y_3]`!
  -- Prove `toG f` is irreducible in `MvPolynomial (Fin 4) GenericField` via Gauss's lemma (`Row 4 → GenericField[y_0,..,y_3]`)!
  obtain ⟨uG, huG⟩ := hp_dvd_fG
  -- Clear denominators of `p` and `uG` to `p0 : Row 3`, `u0 : Row 4`, `0 ≠ c : Polynomial Geom` with `C c * f = rename castSucc p0 * u0`!
  have hclear4 (U : MvPolynomial (Fin 4) GenericField) :
      ∃ (c : Polynomial Geom) (U0 : Row 4), c ≠ 0 ∧ toG U0 = MvPolynomial.C (algebraMap _ GenericField c) * U := by
    have hcoeff (m : JetExp) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
        U.coeff m = IsLocalization.mk' GenericField num den := by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (U.coeff m)
      exact ⟨a, b, h.symm⟩
    choose num den hden using hcoeff
    let c : Polynomial Geom := ∏ m ∈ U.support, (den m).1
    have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => nonZeroDivisors.ne_zero (den m).2
    let U0 : Row 4 := ∑ m ∈ U.support, MvPolynomial.monomial m (num m * ∏ k ∈ U.support.erase m, (den k).1)
    refine ⟨c, U0, hc_ne, ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ U.support
    · simp only [U0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp only [ite_true]
        have hdn : algebraMap (Polynomial Geom) GenericField (den m).1 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ GenericField)).mpr (nonZeroDivisors.ne_zero (den m).2)
        apply mul_right_cancel₀ hdn
        have hc_sp : c = (den m).1 * ∏ k ∈ U.support.erase m, (den k).1 :=
          (Finset.mul_prod_erase U.support (fun k => (den k).1) hm).symm
        rw [hden m]
        calc algebraMap _ GenericField (num m * ∏ k ∈ U.support.erase m, (den k).1) *
              algebraMap _ GenericField (den m).1
            = algebraMap _ GenericField (num m) *
                (algebraMap _ GenericField (den m).1 *
                  algebraMap _ GenericField (∏ k ∈ U.support.erase m, (den k).1)) := by rw [map_mul]; ring
          _ = algebraMap _ GenericField (num m) * algebraMap _ GenericField c := by rw [← map_mul, ← hc_sp]
          _ = algebraMap _ GenericField c * (algebraMap _ GenericField (den m).1 *
                IsLocalization.mk' GenericField (num m) (den m)) := by
              rw [IsLocalization.mk'_spec' GenericField (num m) (den m)]; ring
          _ = _ := by ring
      · intro k _ hkm; simp [hkm]
      · intro h; exact (h hm).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      simp only [U0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_zero (fun k hk => by simp [show k ≠ m from fun h => hm (h ▸ hk)]), map_zero]
  obtain ⟨cp, p0, hcp_ne, hp0⟩ := hclear4 (MvPolynomial.rename Fin.castSucc p)
  obtain ⟨cu, u0, hcu_ne, hu0⟩ := hclear4 uG
  have hmul_row : MvPolynomial.C (cp * cu) * f = p0 * u0 := by
    apply MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
    have htoG_mul (A B : Row 4) : toG (A * B) = toG A * toG B := map_mul toG A B
    have htoG_C : toG (MvPolynomial.C (cp * cu)) = MvPolynomial.C (algebraMap _ GenericField (cp * cu)) :=
      MvPolynomial.map_C _ _
    change toG (MvPolynomial.C (cp * cu) * f) = toG (p0 * u0)
    rw [htoG_mul, htoG_mul, htoG_C, hp0, hu0, huG, map_mul, MvPolynomial.C_mul]; ring
  -- Since `f` is prime in the UFD `Row 4`, `f ∣ p0 * u0 ⇒ f ∣ p0 ∨ f ∣ u0`!
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hfdvd : f ∣ p0 ∨ f ∣ u0 := hf_prime.dvd_or_dvd ⟨MvPolynomial.C (cp * cu), by rw [← hmul_row, mul_comm]⟩
  rcases hfdvd with ⟨w, hw⟩ | ⟨w, hw⟩
  · -- `p0 = f * w ⇒ deg_{y_3} p0 ≥ deg_{y_3} f = t ≥ 1`, impossible since `toG p0 = C cp * rename castSucc p` has `deg_{y_3} = 0`!
    have hw_ne : w ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hw
      have : toG p0 = 0 := by rw [hw, map_zero]
      rw [this] at hp0
      have hcpG : (MvPolynomial.C (algebraMap _ GenericField cp) : MvPolynomial (Fin 4) GenericField) ≠ 0 := by
        simpa [MvPolynomial.C_eq_zero] using
          (map_ne_zero_iff _ (IsFractionRing.injective _ GenericField)).mpr hcp_ne
      have hp_ne : MvPolynomial.rename Fin.castSucc p ≠ 0 := by
        simpa using (MvPolynomial.rename_injective _ (Fin.castSucc_injective 3)).ne hp_irr.ne_zero
      exact mul_ne_zero hcpG hp_ne hp0.symm
    have hdeg_p0 : p0.degreeOf 3 = 0 := by
      have h1 : (toG p0).degreeOf 3 = p0.degreeOf 3 := hdeg_toG p0
      rw [← h1, hp0]
      have h2 := MvPolynomial.degreeOf_mul_le (3 : Fin 4) (MvPolynomial.C (algebraMap _ GenericField cp))
        (MvPolynomial.rename Fin.castSucc p)
      have h3 : (MvPolynomial.rename Fin.castSucc p).degreeOf 3 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => by
          rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)] at hm
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
          rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨j, hj⟩; exact (Fin.castSucc_ne_last j) hj)])
      rw [MvPolynomial.degreeOf_C, h3] at h2; omega
    have hdeg_ge : (shape f).t ≤ p0.degreeOf 3 := by
      have hdeg_eq (U : Row 4) : (e3G (toG U)).natDegree = U.degreeOf 3 := by
        change (MvPolynomial.optionEquivLeft GenericField (Fin 3)
          (MvPolynomial.rename (finSuccEquivLast (n := 3)) (toG U))).natDegree = U.degreeOf 3
        have hnone : (finSuccEquivLast (n := 3)) (Fin.last 3) = none := finSuccEquivLast_last
        rw [MvPolynomial.natDegree_optionEquivLeft, ← hnone,
          MvPolynomial.degreeOf_rename_of_injective (finSuccEquivLast (n := 3)).injective (Fin.last 3)]
        exact hdeg_toG U
      rw [← hdeg_eq p0, hw, map_mul, map_mul]
      have hfG : e3G (toG f) ≠ 0 := by
        intro h0; exact hf.ne_zero (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField)
          (e3G.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
      have hwG : e3G (toG w) ≠ 0 := by
        intro h0; exact hw_ne (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField)
          (e3G.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
      rw [Polynomial.natDegree_mul hfG hwG, hdeg_eq f]
      change f.degreeOf 3 ≤ f.degreeOf 3 + _; omega
    omega
  · -- `u0 = f * w ⇒ uG = (toG w / C cu) * toG f ⇒ rename castSucc p * (toG w / C cu) = 1 ⇒ p is a unit`, contradiction!
    have hcuG_ne : algebraMap (Polynomial Geom) GenericField cu ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ GenericField)).mpr hcu_ne
    have hmul1 : MvPolynomial.rename Fin.castSucc p *
        (MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ * toG w) = 1 := by
      have hfG_ne : toG f ≠ 0 :=
        (map_ne_zero_iff toG (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField))).mpr hf.ne_zero
      apply mul_right_cancel₀ hfG_ne
      calc MvPolynomial.rename Fin.castSucc p *
              (MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ * toG w) * toG f
          = MvPolynomial.rename Fin.castSucc p *
              (MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ * (toG f * toG w)) := by ring
        _ = MvPolynomial.rename Fin.castSucc p *
              (MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ * toG u0) := by rw [← map_mul, ← hw]
        _ = MvPolynomial.rename Fin.castSucc p *
              ((MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ *
                MvPolynomial.C (algebraMap _ GenericField cu)) * uG) := by rw [hu0]; ring
        _ = MvPolynomial.rename Fin.castSucc p * uG := by
              rw [← map_mul, inv_mul_cancel₀ hcuG_ne, map_one, one_mul]
        _ = 1 * toG f := by rw [one_mul, ← huG]
    have hp_unit : IsUnit (MvPolynomial.rename Fin.castSucc p) :=
      isUnit_iff_exists_inv.mpr ⟨_, hmul1⟩
    -- Pull `IsUnit (rename castSucc p)` back to `IsUnit p` via evaluating `X 3 ↦ 0`!
    let ev0 : MvPolynomial (Fin 4) GenericField →+* MvPolynomial (Fin 3) GenericField :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)
    have hev_ren : ∀ u : MvPolynomial (Fin 3) GenericField, ev0 (MvPolynomial.rename Fin.castSucc u) = u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C a => simp [ev0]
      | add a b ih1 ih2 => rw [map_add, map_add, ih1, ih2]
      | mul_X a i ih => rw [map_mul, map_mul, ih, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', Fin.lastCases_castSucc]
    exact hp_irr.not_isUnit (hev_ren p ▸ hp_unit.map ev0)

/-! ### 4B.4 (cont.) `cutCycle_77` & `continued_marks_global_bound` (`dim A ∈ {1, 2}`, zero `dim A = 3`) -/

theorem surface_dimension_77 {f Q : Row 4} (hf : Irreducible f) (hQ : ¬ f ∣ Q)
    {P : K1_13_6_3.JetIdeal} (hP : (intersectionIdeal f Q).IsMinimalPrime P) :
    K1_13_6_3.dimension P = 2 := by
  let F : Ideal GeoJets := Ideal.span {toGeneric f}
  have heq : intersectionIdeal f Q = F ⊔ Ideal.span {toGeneric Q} := by
    simp only [intersectionIdeal, F, ← Ideal.span_union, Set.singleton_union]
  have hFP : F ≤ P := le_sup_left.trans (heq ▸ hP.le)
  have := hP.isPrime
  obtain ⟨A, hA, hAP⟩ := Ideal.exists_minimalPrimes_le hFP
  have hn : toGeneric Q ∉ A := by
    intro h
    obtain ⟨y, hy, hxy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hA h
    exact hy (Ideal.Quotient.eq_zero_iff_mem.mp (P0_9_6_2_3.geometric_regular hf hQ (by
      change Ideal.Quotient.mk F (toGeneric Q) * Ideal.Quotient.mk F y =
        Ideal.Quotient.mk F (toGeneric Q) * 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hxy, mul_zero])))
  have hsub : A ⊔ Ideal.span {toGeneric Q} ≤ P :=
    sup_le hAP (le_sup_right.trans (heq ▸ hP.le))
  have hmin : P ∈ (A ⊔ Ideal.span {toGeneric Q}).minimalPrimes := by
    refine ⟨⟨hP.isPrime, hsub⟩, fun B hB hBP => hP.2 ⟨hB.1, ?_⟩ hBP⟩
    rw [heq]
    exact sup_le ((hA.le.trans le_sup_left).trans hB.2) (le_sup_right.trans hB.2)
  have h₁ := natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton
    (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero) hA
  have := hA.isPrime
  have h₂ := principalCut_natDegree_affineHilbertPolynomial_add_one hn hmin
  rw [Nat.card_fin] at h₁
  change (affineHilbertPolynomial P).natDegree = 2
  omega

private theorem intersection_hilbert_77 {f Q : Row 4} (hf : Irreducible f)
    (htop : 0 < (shape f).t) (hQ : ¬ f ∣ Q) :
    K1_13_6_3.dimension (intersectionIdeal f Q) ≤ 2 ∧
      2 * (affineHilbertPolynomial (intersectionIdeal f Q)).coeff 2 ≤
        (shape f).b * (shape Q).b := by
  let F : Ideal GeoJets := Ideal.span {toGeneric f}
  have heq : intersectionIdeal f Q = F ⊔ Ideal.span {toGeneric Q} := by
    simp only [intersectionIdeal, F, ← Ideal.span_union, Set.singleton_union]
  have hF : F ≠ ⊤ := by
    intro ht
    have hg : IsUnit (toGeneric f) := Ideal.span_singleton_eq_top.mp ht
    have hdeg := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hg).2
    have ht' : (shape f).t ≤ f.totalDegree := MvPolynomial.degreeOf_le_totalDegree _ _
    rw [K1_13_6_3_6.totalDegree_toGeneric] at hdeg
    omega
  have hdeg := natDegree_affineHilbertPolynomial_span_singleton_add_one
    (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero) hF
  rw [Nat.card_fin] at hdeg
  have hthree : (affineHilbertPolynomial (Ideal.span {toGeneric f})).natDegree = 3 := by omega
  have hcoeff : 6 * (affineHilbertPolynomial F).leadingCoeff = (shape f).b := by
    have hd := affineDegree_span_singleton (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero)
    rw [affineDegree, hthree, K1_13_6_3_6.totalDegree_toGeneric] at hd
    norm_num at hd
    exact hd
  have hc := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le
    (P0_9_6_2_3.geometric_regular hf hQ) (K1_13_6_3_6.totalDegree_toGeneric Q).le
  rw [← heq, hthree] at hc
  norm_num at hc
  refine ⟨hc.1, ?_⟩
  change 2 * (affineHilbertPolynomial (intersectionIdeal f Q)).coeff 2 ≤
    (f.totalDegree : ℚ) * (Q.totalDegree : ℚ)
  change 6 * (affineHilbertPolynomial F).leadingCoeff = (f.totalDegree : ℚ) at hcoeff
  nlinarith only [hc.2, congrArg (fun x : ℚ => x * Q.totalDegree) hcoeff]

theorem cutCycle_bounds_77 {f Q : Row 4} (hf : Irreducible f)
    (htop : 0 < (shape f).t) (hQ : ¬ f ∣ Q) :
    (∀ P (hp : (intersectionIdeal f Q).IsMinimalPrime P),
      K1_13_6_3.dimension P = 2 ∧
      (1 : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P hp.isPrime ∧
      cycleLength (intersectionIdeal f Q) P hp.isPrime ≤ ((shape f).b * (shape Q).b : ℕ)) ∧
    (∑ P ∈ (intersectionIdeal f Q).minimalPrimesFinset,
      (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℚ) * affineDegree P ≤
        ((shape f).b * (shape Q).b : ℕ)) := by
  classical
  let J := intersectionIdeal f Q
  obtain ⟨hj, hd⟩ := intersection_hilbert_77 hf htop hQ
  obtain ⟨hfin, hcoeff⟩ := P0_9_6_3.coefficient_budget J hj
  have hdim (P : K1_13_6_3.JetIdeal) (hp : J.IsMinimalPrime P) : K1_13_6_3.dimension P = 2 :=
    surface_dimension_77 hf hQ hp
  have hw : ∑ P ∈ J.minimalPrimesFinset, (K1_13_6_3.cycleWeight J P : ℚ) * affineDegree P ≤
      ((shape f).b * (shape Q).b : ℕ) := by
    calc
      _ = 2 * ∑ P ∈ J.minimalPrimesFinset,
          (K1_13_6_3.cycleWeight J P : ℚ) * (affineHilbertPolynomial P).coeff 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun P hP => ?_
        have hp := hdim P (Ideal.mem_minimalPrimesFinset.mp hP)
        simp only [affineDegree, Polynomial.leadingCoeff, hp]
        norm_num
        ring
      _ ≤ ((shape f).b : ℚ) * ((shape Q).b : ℚ) :=
        (mul_le_mul_of_nonneg_left hcoeff (by norm_num)).trans hd
      _ = ((shape f).b * (shape Q).b : ℕ) := by push_cast; rfl
  refine ⟨?_, hw⟩
  intro P hp
  refine ⟨hdim P hp, K1_13_6_3_6.length_pos hp.isPrime hp.le, ?_⟩
  have hsingle := Finset.single_le_sum
    (f := fun P => (K1_13_6_3.cycleWeight J P : ℚ) * affineDegree P)
    (fun P _ => mul_nonneg (by positivity) (affineDegree_nonneg P))
    (Ideal.mem_minimalPrimesFinset.mpr hp)
  have hnat : K1_13_6_3.cycleWeight J P ≤ (shape f).b * (shape Q).b := by
    exact_mod_cast (le_mul_of_one_le_right (by positivity : 0 ≤ (K1_13_6_3.cycleWeight J P : ℚ))
      (K1_13_6_3_6.degree_at_least_one P hp.isPrime.ne_top (hdim P hp))).trans (hsingle.trans hw)
  have hen : (K1_13_6_3.cycleWeight J P : ℕ∞) = cycleLength J P hp.isPrime := by
    simp only [K1_13_6_3.cycleWeight, dite_eq_left hp.isPrime]
    exact ENat.natCast_toNat (hfin P hp)
  rw [← hen]
  exact_mod_cast hnat

private theorem simple_saturation_77 (g : Row 4) (surface P : K1_13_6_3.JetIdeal)
    (hdesc : (surface.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = surface)
    (hsimple : K1_13_6_3.SimpleCut g surface P) :
    ∀ x ∈ P.comap K1_13_6_3_1.sepToGeo,
      ∃ s ∉ P.comap K1_13_6_3_1.sepToGeo,
        s * x ∈ surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)} := by
  let _ : Algebra K1_13_6_3_1.SepJets GeoJets := K1_13_6_3_1.sepToGeo.toAlgebra
  have : P.IsPrime := hsimple.minimal.isPrime
  let q := P.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have : P.LiesOver q := ⟨rfl⟩
  let A := Localization.AtPrime q
  let B := Localization.AtPrime P
  let _ : Algebra A B := Localization.AtPrime.algebraOfLiesOver q P
  have : Module.Flat K1_13_6_3_1.SepJets GeoJets := P0_9_6_3.flat_sepToGeo
  have : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (Localization.localRingHom q P K1_13_6_3_1.sepToGeo rfl)
    infer_instance
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J : Ideal K1_13_6_3_1.SepJets :=
    surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}
  have hJ : J.map (algebraMap K1_13_6_3_1.SepJets GeoJets) =
      divisorIdeal surface (K1_13_6.membershipTest g) := by
    change (surface.comap K1_13_6_3_1.sepToGeo ⊔
      Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}).map K1_13_6_3_1.sepToGeo = _
    rw [Ideal.map_sup, hdesc, Ideal.map_span, Set.image_singleton,
      K1_13_6_3_1.sepToGeo_rowToSep, divisorIdeal]
  have hJB : (J.map (algebraMap K1_13_6_3_1.SepJets A)).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets GeoJets B, ← Ideal.map_map, hJ]
    exact P0_9_6_3.map_eq_maximal_of_length_one _ P hsimple.one
  intro x hx
  have hxB : algebraMap A B (algebraMap K1_13_6_3_1.SepJets A x) ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets GeoJets B,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx
  rw [← hJB] at hxB
  have hxA : algebraMap K1_13_6_3_1.SepJets A x ∈ J.map (algebraMap K1_13_6_3_1.SepJets A) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B)
      (J.map (algebraMap K1_13_6_3_1.SepJets A))]
    exact hxB
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A J x).mp hxA

private theorem simpleCut_invariant_77 {f Q : Row 4} {surface P : K1_13_6_3.JetIdeal}
    (hz : (intersectionIdeal f Q).IsMinimalPrime surface)
    (hlen : cycleLength (intersectionIdeal f Q) surface hz.isPrime < (K1.p : ℕ∞))
    (hsep : toGeneric (separant f) ∉ surface)
    (hI : Invariant f surface)
    (hcut : K1_13_6_3.SimpleCut f surface P) : Invariant f P := by
  let T := surface.comap K1_13_6_3_1.sepToGeo
  let q := P.comap K1_13_6_3_1.sepToGeo
  let s := K1_13_6_3_1.rowToSep (separant f)
  let e := K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)
  have : T.IsPrime := hz.isPrime.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := hcut.minimal.isPrime.comap K1_13_6_3_1.sepToGeo
  obtain ⟨D, hD, hstable⟩ := K1_13_6_3_1_2.proof f surface hz.isPrime hI
  have hle : T ≤ q := Ideal.comap_mono (le_sup_left.trans hcut.minimal.le)
  have he : e ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.minimal.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hsat := simple_saturation_77 f surface P (K1_13_6_3_1_1.proof f Q surface hz hlen) hcut
  have hs : s ∉ T := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (separant f)) ∉ surface
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hsq : s ^ 2 ∣ e := P0_9_6_3.sep_sq_dvd_jet f D hD K1_13.taylorLength (by decide)
  have hs' : s ∉ q := P0_9_6_3.nonvanishing_of_simple_cut T q hle hs hsq hsat
  have hnext : K1_13_6_3_1.rowToSep (K1_13_6.nextTest f) ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.nextTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.next
  change K1_13_6_3_1.rowToSep (K1_13_6.jetNumerator f (K1_13.taylorLength + 1)) ∈ q at hnext
  rw [P0_9_6_3.step_in_sep f D hD K1_13.taylorLength] at hnext
  change s * D e - (↑(2 * K1_13.taylorLength) : K1_13_6_3_1.SepJets) * D s * e ∈ q at hnext
  have hDe : D e ∈ q :=
    (‹q.IsPrime›.mem_or_mem ((q.sub_mem_iff_left (q.mul_mem_left _ he)).mp hnext)).resolve_left hs'
  intro U hU
  have hU' : K1_13_6_3_1.rowToSep U ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep U) ∈ P
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hflow : D (K1_13_6_3_1.rowToSep U) ∈ q :=
    P0_9_6_3.stable_of_simple_cut T q hle D hstable he hDe hsat _ hU'
  rw [← K1_13_6_3_1.sepToGeo_rowToSep]
  change K1_13_6_3_1.rowToSep (flowNumerator f U) ∈ q
  exact (hD U) ▸ hflow

private theorem surface_boundary_degree_77 : K1_13_6_3_5.c3 := by
  intro R hR hprime hhom hdim
  let _ : Algebra Geom GeoField := K1_13_6_3.geomConstants.toAlgebra
  have hdiv : K1_13_6_3_5_3.c2 :=
    K1_13_6_3_5_3_2.of_children K1_13_6_3_5_3_2_1.proof K1_13_6_3_5_3_2_2.proof
  have hproj : K1_13_6_3_5_3.c3 :=
    K1_13_6_3_5_3_3.of_children K1_13_6_3_5_3_3_1.proof K1_13_6_3_5_3_3_2.proof
      K1_13_6_3_5_3_3_3.proof K1_13_6_3_5_3_3_4.proof
  obtain ⟨D⟩ := K1_13_6_3_5_3_1.proof R hR hprime hhom hdim
  have hdivD := hdiv GeoField D.Fresh D.freshCurve
  let : CharP D.Old K1.p := charP_of_injective_ringHom
    ((algebraMap Geom D.Old).comp embed).injective K1.p
  have hdeg : D.polynomial.natDegree < K1_13.taylorLength := Nat.lt_succ_iff.mpr D.degree_le
  have hchar : D.polynomial.natDegree < K1.p := D.degree_le.trans_lt (by decide)
  let B := K1_13_6_3_5_3.factorsOfMonic D.monic hchar (by decide : 2 < K1.p)
  let z := fun i => (B.factor i).eval₂ D.includeOld D.center
  let r₃ := K1_13_6_3_5_3.ratios (D.jets (n := 3)) 0
  let r₄ := K1_13_6_3_5_3.ratios (D.jets (n := 4)) 0
  have hc₀ : K1_13_6_3.genericArgument ≠ 0 := by
    have hinj : Function.Injective genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp
        (IsFractionRing.injective (Polynomial Geom) GenericField)
    simpa only [K1_13_6_3.genericArgument, map_zero] using
      hinj.ne (show (Polynomial.X : Polynomial Geom) ≠ 0 from Polynomial.X_ne_zero)
  have hv (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :=
    K1_13_6_3_5_3_6.proof D.Old D.Fresh D.includeOld D.center D.polynomial B v.value
      K1_13.taylorLength hdeg (v.on_constants _ hc₀) D.independent (K1_13_6_3_5_3_5.proof R D v)
  have hcoeff : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients =
      ∑ i, B.multiplicity i *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.poleOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value D.coefficients =
          ∑ i, B.multiplicity i * K1_13_6_3_5_3.poleOrder v.value (z i) := (hv v).1
    unfold K1_13_6_3_5_3.tupleHeight
    simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).1)
  have hjet : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ =
      ∑ i, min (B.multiplicity i) 2 *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.zeroOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value r₃ =
          ∑ i, min (B.multiplicity i) 2 * K1_13_6_3_5_3.zeroOrder v.value (z i) := (hv v).2
    unfold K1_13_6_3_5_3.tupleHeight
    simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).2.1)
  have hmore : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ ≤
      K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ :=
    K1_13_6_3_5_3.tupleHeight_le_of_inclusion hdivD r₃ r₄ (Fin.castLE (by decide : 3 ≤ 4))
      (fun _ => rfl)
  have hcmp : 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ := by
    refine le_trans ?_ (Nat.mul_le_mul_left 133671 hmore)
    rw [hcoeff, hjet, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hdivD (z i)).2.2.1, ← mul_assoc, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have hm : B.multiplicity i ≤ 133671 := (B.le_degree i).trans D.degree_le
    omega
  let u := D.coefficients
  let v := D.jets (n := 4)
  have hcone : K1_13_6_3.extendIdeal R = K1_13_6_3_5_3.coneIdeal GeoField u := D.equation
  let i : Fin K1_13.taylorLength := ⟨D.polynomial.natDegree, hdeg⟩
  have hi : u i = 1 := by
    simp [u, i, K1_13_6_3_5_3.FreshCurve.coefficients, K1_13_6_3_5_3.coefficientTuple,
      Polynomial.coeff_natDegree, D.monic.leadingCoeff]
  have hu : K1_13_6_3_5_3.ratios u i = u := by funext j; simp [K1_13_6_3_5_3.ratios, hi]
  have hv₀ : v 0 ≠ 0 := K1_13_6_3_5_3.jet_zero_nonzero D 0 rfl
  have hgen : K1_13_6_3_5_3.ratioField GeoField u i = ⊤ := by
    rw [K1_13_6_3_5_3.ratioField, hu]
    exact D.generates
  obtain ⟨hpositive, hsource⟩ := hproj GeoField D.Fresh _ D.freshCurve hdivD u i (by simp [hi])
  have hpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u := by
    rw [← hu]
    exact hpositive.mp (by rw [hu]; exact D.nonconstant)
  have hs : (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) = affineDegree (K1_13_6_3.extendIdeal R) := by
    have h := (hsource (by simpa only [hu] using hpos)).2
    rwa [hu, hgen, IntermediateField.finrank_top, Nat.cast_one, one_mul, ← hcone] at h
  have hjpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) := by
    change 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) at hcmp
    omega
  have himage : K1_13_6_3_5_3.coneIdeal GeoField v = K1_13_6_3.freshImage R := by
    rw [K1_13_6_3.freshImage, D.equation]
    change RingHom.ker (K1_13_6_3_5_3.coneEval GeoField v) =
      (RingHom.ker (K1_13_6_3_5_3.coneEval GeoField u)).comap K1_13_6_3.freshJetMap
    rw [RingHom.comap_ker, K1_13_6_3_5_3.cone_eval_jets D]
  have hrank := K1_13_6_3_5_3_4.proof GeoField D.Fresh _ _ u i v 0 K1_13_6_3.freshJetMap (by simp [hi])
    hv₀ hgen (K1_13_6_3_5_3.cone_eval_jets D)
  rw [← hcone] at hrank
  obtain ⟨hdim', ht⟩ := (hproj GeoField D.Fresh _ D.freshCurve hdivD v 0 hv₀).2 hjpos
  rw [himage, ← hrank] at ht
  refine ⟨himage ▸ hdim', ?_⟩
  have hcmp' : 2 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) ≤
      133671 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) : ℚ) := by
    exact_mod_cast hcmp
  rw [hs, ht] at hcmp'
  simpa only [mul_assoc] using hcmp'

private theorem surface_degree_bound_77 (A : K1_13_6_3.CoeffIdeal) (hA : A.IsPrime)
    (hAe : (K1_13_6_3.extendIdeal A).IsPrime) (hdim : K1_13_6_3.dimension A = 2)
    (hbir : K1_13_6_3.FreshBirational A) :
    2 * affineDegree A ≤ 133671 * affineDegree (K1_13_6_3.freshImage A) := by
  classical
  have h1 := K1_13_6_3_5_1.of_children K1_13_6_3_5_1_1.proof K1_13_6_3_5_1_2.proof
  have h2 := K1_13_6_3_5_2.proof
  have h3 := surface_boundary_degree_77
  have h4 := K1_13_6_3_5_4.proof
  have h5 := K1_13_6_3_5_5.of_children K1_13_6_3_5_5_1.proof K1_13_6_3_5_5_2.proof
    K1_13_6_3_5_5_3.proof K1_13_6_3_5_5_4.proof
  let B := K1_13_6_3.extendIdeal A
  let C := K1_13_6_3.freshImage A
  let S := (K1_13_6_3_5.boundaryIdeal B).minimalPrimesFinset
  let T := (K1_13_6_3_5.boundaryIdeal C).minimalPrimesFinset
  let image (P : Ideal K1_13_6_3.FreshCoeffRing) : K1_13_6_3.JetIdeal := P.comap K1_13_6_3.freshJetMap
  let weight (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ :=
    K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal B) P
  let rank (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ := K1_13_6_3_5.residueDegree K1_13_6_3.freshJetMap P
  obtain ⟨hpoly, hdescend⟩ := h2 A hA
  have hdimB : K1_13_6_3.dimension B = 2 := (congrArg Polynomial.natDegree hpoly).trans hdim
  have hdegree : affineDegree A = affineDegree B := by
    change affineDegree A = affineDegree (K1_13_6_3.extendIdeal A)
    simp only [affineDegree, hpoly]
  have hbirB : K1_13_6_3_5.IsBirationalOn K1_13_6_3_5.freshProjection B := hbir
  obtain ⟨hdimC, hproject⟩ := h4 _ _ _ K1_13_6_3_5.freshProjection
    K1_13_6_3_5.freshProjection_linear B hAe hdimB hbirB
  have hC : C.IsPrime := by
    let _ : B.IsPrime := hAe
    exact Ideal.IsPrime.comap K1_13_6_3.freshJetMap
  have hheight (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) :
      K1_13_6_3.dimension (image P) = 2 ∧
      2 * affineDegree P ≤ 133671 * (rank P : ℚ) * affineDegree (image P) := by
    have hp := Ideal.mem_minimalPrimesFinset.mp hP
    obtain ⟨R, hR, rfl⟩ := hdescend P hp
    obtain ⟨hd, hhom⟩ := (h1 _ _ A hA hdim).1 R hR
    exact h3 R hR.isPrime hp.isPrime hhom hd
  have hmaps (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) : image P ∈ T :=
    Ideal.mem_minimalPrimesFinset.mpr
      (hproject P (Ideal.mem_minimalPrimesFinset.mp hP) (hheight P hP).1)
  have hfibre (Q : K1_13_6_3.JetIdeal) (hQ : Q ∈ T) :
      (∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P) ≤
        K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q :=
    h5 _ _ _ K1_13_6_3_5.freshProjection K1_13_6_3_5.freshProjection_linear B hAe hbirB Q
      (Ideal.mem_minimalPrimesFinset.mp hQ)
  calc
    2 * affineDegree A = 2 * ∑ P ∈ S, (weight P : ℚ) * affineDegree P := by
      rw [hdegree, (h1 _ _ B hAe hdimB).2]
    _ ≤ ∑ P ∈ S, 133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun P hP => ?_
      push_cast
      calc
        2 * ((weight P : ℚ) * affineDegree P) = (weight P : ℚ) * (2 * affineDegree P) := by ring
        _ ≤ (weight P : ℚ) * (133671 * (rank P : ℚ) * affineDegree (image P)) :=
          mul_le_mul_of_nonneg_left (hheight P hP).2 (by positivity)
        _ = _ := by ring
    _ = ∑ Q ∈ T, ∑ P ∈ S.filter (fun P => image P = Q),
        133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ Q ∈ T, 133671 *
        (K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q : ℚ) * affineDegree Q := by
      refine Finset.sum_le_sum fun Q hQ => ?_
      calc
        _ = ∑ P ∈ S.filter (fun P => image P = Q),
            133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree Q :=
          Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
        _ = 133671 * ((∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P : ℕ) : ℚ) *
            affineDegree Q := by rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hfibre Q hQ) (by positivity))
          (affineDegree_nonneg Q)
    _ = 133671 * affineDegree C := by
      rw [(h1 _ _ C hC hdimC).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

set_option maxRecDepth 200000 in
private theorem integrate_FQ_77 {F Q1 : Row 4}
    (hF_tw : K1_13.TrueWeightLE F 600000000) (hQ1_tw : K1_13.TrueWeightLE Q1 600000000)
    {P : K1_13_6_3.JetIdeal} (hp : P.IsPrime)
    (hFP : toGeneric F ∈ P) (hQ1P : toGeneric Q1 ∈ P)
    (hsepP : toGeneric (separant F) ∉ P)
    (hmemP : toGeneric (K1_13_6.membershipTest F) ∈ P) (hinvP : Invariant F P) :
    ∃ A : K1_13_6_3.CoeffIdeal,
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
      K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A ∧
      intersectionIdeal F Q1 ≤ K1_13_6_3.freshImage A ∧ K1_13_6_3.freshImage A ≤ P ∧
      toGeneric F ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant F) ∉ K1_13_6_3.freshImage A ∧
      ∀ S : Polynomial Geom, S.natDegree < K1_13.taylorLength → P ≤ markIdeal S →
        atJet (separant F) S ≠ 0 → K1_13_6_3.coeffPoint S ∈ MvPolynomial.zeroLocus Geom A := by
  let _ : P.IsPrime := hp
  let e := K1_13_6_3_2.rowAt P
  let x := K1_13_6_3_2.abscissa e
  let y := K1_13_6_3_2.jetCoordinate e 0
  let k := K1_13_6_3_2.toComponent P
  obtain ⟨D, hx, hshift, haction⟩ := K1_13_6_3_2_1.proof F P hp hFP hsepP hinvP
  have hs : e (separant F) ≠ 0 := fun hz => hsepP ((K1_13_6_3_2.rowAt_eq_zero P _).mp hz)
  have hM : ((D : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[K1_13.taylorLength]) y = 0 := by
    have hz := (K1_13_6_3_2.rowAt_eq_zero P (K1_13_6.membershipTest F)).mpr hmemP
    change e (K1_13_6.jetNumerator F K1_13.taylorLength) = 0 at hz
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs)
  have hcanon : K1_13_6_3_2.chartTaylor e F = K1_13_6_3_2.differentialTaylor D x y := by
    unfold K1_13_6_3_2.chartTaylor K1_13_6_3_2.differentialTaylor
    apply congrArg (K1_13_6_3_2.fromTaylor (M := K1_13.taylorLength) x)
    funext i
    unfold K1_13_6_3_2.dividedIterate
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  have hmap : (K1_13_6_3_2.differentialTaylor D x y).map k =
      K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F := by
    rw [← hcanon]
    exact P0_9_6_3_1.chartTaylor_toComponent P F
  have hdeg : (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F).natDegree < K1_13.taylorLength := by
    rw [← hmap]
    exact Polynomial.natDegree_map_le.trans_lt
      (K1_13_6_3_2.fromTaylor_degree _ _ (by decide))
  have hinitial (i : Fin 4) : K1_13_6_3_2.dividedIterate D y i.val = K1_13_6_3_2.jetCoordinate e i :=
    P0_9_6_3_1.initial_dividedIterate e D hshift i
  have hconstants : k.comp (algebraMap Geom (K1_13_6_3_2.ContractedField P)) = K1_13_6_3.componentConstants P :=
    RingHom.ext fun a => K1_13_6_3_2.toComponent_constantsAt P a
  have htraj_of (R : Row 4) (hR_tw : K1_13.TrueWeightLE R 600000000) (hRP : toGeneric R ∈ P) :
      K1_13_6_3.trajectory (K1_13_6_3.componentConstants P) R
        (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F) = 0 := by
    have hzero : MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom
        (fun i => K1_13_6_3_2.dividedIterate D y i.val) R = 0 := by
      simp only [hinitial]
      exact (P0_9_6_3_1.rowAt_eval P R).trans ((K1_13_6_3_2.rowAt_eq_zero P R).mpr hRP)
    have hh := congrArg (fun U : Polynomial (K1_13_6_3_2.ContractedField P) => U.map k)
      (K1_13_6_3_2_2.proof (K1_13_6_3_2.ContractedField P) D x y hx hM R 600000000
        hR_tw (by decide) hzero)
    rw [K1_13_6_3_2.map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
    exact hh
  have htrajF := htraj_of F hF_tw hFP
  have htrajQ1 := htraj_of Q1 hQ1_tw hQ1P
  have hjet (i : Fin 4) :
      (Polynomial.hasseDeriv i.val (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F)).eval
        (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) =
        K1_13_6_3.onComponent P (MvPolynomial.X i) := by
    rw [← hmap]
    change (Polynomial.hasseDeriv i.val ((K1_13_6_3_2.differentialTaylor D x y).map k)).eval
      (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) = _
    rw [Polynomial.hasseDeriv_map, ← K1_13_6_3_2.toComponent_abscissa P]
    change ((Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).map k).eval (k x) = _
    rw [Polynomial.eval_map_apply]
    have hT := K1_13_6_3_2.fromTaylor_hasse x
      (fun j : Fin K1_13.taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
      (i.castLE (by decide : 4 ≤ K1_13.taylorLength))
    change (Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).eval x =
      K1_13_6_3_2.dividedIterate D y i.val at hT
    rw [hT, hinitial]
    exact K1_13_6_3_2.toComponent_jetCoordinate P i
  let U := K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F
  let A := K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U
  have hspec := K1_13_6_3_2_3.proof F P hFP hsepP
  have hint : @K1_13_6_3.Integrated F Q1 F P hp U := ⟨hdeg, hjet, htrajF, htrajQ1, htrajF, hspec⟩
  have hAprime : A.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hAe, hAdim_ext, _⟩ := K1_13_6_3_3_1.proof A hAprime
  obtain ⟨hFQ_le, hfresh_le, hFA, hsepA⟩ := K1_13_6_3_3.trajectory_to_fresh hint hsepP
  have hbir : K1_13_6_3.FreshBirational A :=
    P0_9_6_3.fresh_birational K1_13_6_3_3_2.proof hAprime hAe hFA hsepA
  have hdim_eq : K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A :=
    (P0_9_6_3.dim_fresh_of_recovery K1_13_6_3_3_2.proof hAprime hAe hFA hsepA).trans hAdim_ext
  exact ⟨A, hAprime, hAe, hbir, hdim_eq, hFQ_le, hfresh_le, hFA, hsepA, hspec⟩

/-- Global continued-mark predicate for `S_deep` of `intersectionIdeal F Q1` at `l = 42`! -/
def ContinuedMark77 (F Q1 : Row 4) (l : ℕ) (S : Polynomial Geom) : Prop :=
  ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
    (l : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
    Invariant F ZP ∧ ZP ≤ markIdeal S ∧ atJet (separant F) S ≠ 0 ∧
    (toGeneric (K1_13_6.membershipTest F) ∈ ZP ∨
      ∃ C : K1_13_6_3.JetIdeal, K1_13_6_3.SimpleCut F ZP C ∧ C ≤ markIdeal S)

/-- **Global Continued-Marks Bound (`dim A ∈ {1, 2}` ONLY, ZERO `dim A = 3`!):**
    For `F` irred (`0 < t, b ≤ 132`), `Q1` (`¬ F ∣ Q1, b ≤ 4024`), both `TrueWeightLE _ 600000000`,
    and `l = 42`, ALL continued marks across ALL `ZP ∈ S_deep` total `≤ 1.1 × 10^{12}` (`0.0011e15`)! -/
theorem continued_marks_global_bound {w Γ s} (hm : Messages6977 w Γ s)
    (F Q1 : Row 4) (hF : Irreducible F) (hFt : 0 < (shape F).t) (hFb : (shape F).b ≤ 132)
    (hQ1 : ¬ F ∣ Q1) (hQ1b : (shape Q1).b ≤ 4024)
    (hF_tw : K1_13.TrueWeightLE F 600000000) (hQ1_tw : K1_13.TrueWeightLE Q1 600000000)
    (Γc : Finset K) (hΓc_sub : Γc ⊆ Γ)
    (hΓc : ∀ γ ∈ Γc, ContinuedMark77 F Q1 42 (extend (s γ))) :
    Γc.card ≤ 1100000000000 := by
  classical
  have hmc : Messages6977 w Γc s := hm.mono hΓc_sub
  have hmc78 : Messages6978 w Γc s := hmc.to6978
  obtain ⟨hloc, hwt_sum⟩ := cutCycle_bounds_77 hF hFt hQ1
  have hdegΓ : ∀ γ ∈ Γc, (s γ).natDegree < K1_13.taylorLength := fun γ hγ =>
    (hmc.degree γ hγ).trans_lt (by decide : bankDegree6977 < K1_13.taylorLength)
  have hinjPt : Set.InjOn (K1_13_6_3.markPoint s) (Γc : Set K) :=
    P0_9_6_3.markPoint_inj hmc.distinct hdegΓ
  have hmemDeg : (toGeneric (K1_13_6.membershipTest F)).totalDegree ≤ 1 + 2 * K1_13.taylorLength * 131 := by
    have h1 : (toGeneric (K1_13_6.membershipTest F)).totalDegree ≤ (K1_13_6.membershipTest F).totalDegree :=
      (K1_13_6_3_6.totalDegree_toGeneric _).le
    have h2 : (K1_13_6.membershipTest F).totalDegree ≤ 1 + 2 * K1_13.taylorLength * (132 - 1) :=
      P0_9_6_3.jetNumerator_degree hFb K1_13.taylorLength
    exact h1.trans h2
  -- Classify every `γ ∈ Γc` into `dim A = 1` (SimpleCut of `ZP ∈ S_deep`) or `dim A = 2` (minimal prime of `(F, Q1)`)!
  have hclassify (γ : Γc) :
      ∃ A : K1_13_6_3.CoeffIdeal, A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧
        K1_13_6_3.FreshBirational A ∧
        toGeneric F ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant F) ∉ K1_13_6_3.freshImage A ∧
        γ.val ∈ K1_13_6_3.marksOn Γc s A ∧
        ((K1_13_6_3.dimension A = 1 ∧ ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
            (42 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
            K1_13_6_3.SimpleCut F ZP (K1_13_6_3.freshImage A)) ∨
         (K1_13_6_3.dimension A = 2 ∧ (intersectionIdeal F Q1).IsMinimalPrime (K1_13_6_3.freshImage A))) := by
    obtain ⟨ZP, hz, h42, hinvZ, hZS, hsepS, hcase⟩ := hΓc γ.val γ.property
    have hlen_lt : cycleLength (intersectionIdeal F Q1) ZP hz.isPrime < (K1.p : ℕ∞) := by
      have hle := (hloc ZP hz).2.2
      have hprod : (shape F).b * (shape Q1).b < K1.p := by
        have : (shape F).b * (shape Q1).b ≤ 132 * 4024 := Nat.mul_le_mul hFb hQ1b
        have : 132 * 4024 < K1.p := by decide
        omega
      exact lt_of_le_of_lt hle (by exact_mod_cast hprod)
    have hsepZ : toGeneric (separant F) ∉ ZP := fun h =>
      hsepS (K1_13_6_1.mem_markIdeal.mp (hZS h))
    -- Build `P` (= `ZP` or `C`) and integrate!
    have hP_ex : ∃ (P : K1_13_6_3.JetIdeal) (hp : P.IsPrime),
        ZP ≤ P ∧ P ≤ markIdeal (extend (s γ.val)) ∧
        toGeneric (K1_13_6.membershipTest F) ∈ P ∧ Invariant F P ∧
        (P = ZP ∨ K1_13_6_3.SimpleCut F ZP P) := by
      rcases hcase with hmemZ | ⟨C, hcut, hCS⟩
      · exact ⟨ZP, hz.isPrime, le_rfl, hZS, hmemZ, hinvZ, Or.inl rfl⟩
      · have hinvC := simpleCut_invariant_77 hz hlen_lt hsepZ hinvZ hcut
        have hZC : ZP ≤ C := le_sup_left.trans hcut.minimal.le
        have hmemC : toGeneric (K1_13_6.membershipTest F) ∈ C :=
          hcut.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        exact ⟨C, hcut.minimal.isPrime, hZC, hCS, hmemC, hinvC, Or.inr hcut⟩
    obtain ⟨P, hp, hZP, hPS, hmemP, hinvP, hPcase⟩ := hP_ex
    have hFP : toGeneric F ∈ P := hZP (hz.le (Ideal.subset_span (Or.inl rfl)))
    have hQ1P : toGeneric Q1 ∈ P := hZP (hz.le (Ideal.subset_span (Or.inr rfl)))
    have hsepP : toGeneric (separant F) ∉ P := fun h => hsepS (K1_13_6_1.mem_markIdeal.mp (hPS h))
    obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hFQ_le, hfresh_le, hFA, hsepA, hAspec⟩ :=
      integrate_FQ_77 hF_tw hQ1_tw hp hFP hQ1P hsepP hmemP hinvP
    have hγA : γ.val ∈ K1_13_6_3.marksOn Γc s A := by
      refine K1_13_6_3.mem_marksOn.mpr ⟨γ.property, ?_⟩
      exact hAspec (extend (s γ.val)) (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val γ.property)
        hPS hsepS
    have hfp : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
    letI : (K1_13_6_3.freshImage A).IsPrime := hfp
    obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hFQ_le
    have hTdim : K1_13_6_3.dimension T = 2 := (hloc T hT).1
    have hAdim_le2 : K1_13_6_3.dimension A ≤ 2 := by
      rw [← hAdim_eq, ← hTdim]
      exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hTA
    have hZdim : K1_13_6_3.dimension ZP = 2 := (hloc ZP hz).1
    have hPdim : K1_13_6_3.dimension P = if P = ZP then 2 else 1 := by
      rcases hPcase with rfl | hcut
      · simp [hZdim]
      · have hne : P ≠ ZP := fun heq => hcut.proper (heq ▸ hmemP)
        rw [if_neg hne]
        let _ : ZP.IsPrime := hz.isPrime
        have hd := principalCut_natDegree_affineHilbertPolynomial_add_one hcut.proper hcut.minimal
        change K1_13_6_3.dimension P + 1 = K1_13_6_3.dimension ZP at hd
        omega
    have hAdim_ge : K1_13_6_3.dimension P ≤ K1_13_6_3.dimension A := by
      rw [← hAdim_eq]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hfresh_le
    by_cases hdim2 : K1_13_6_3.dimension A = 2
    · have hTeq : T = K1_13_6_3.freshImage A := by
        by_contra hne
        have hlt := P0_9_6_3.dim_lt_of_prime_lt hT.isPrime hfp (lt_of_le_of_ne hTA hne)
        omega
      exact ⟨A, hAp, hAe, hAbir, hFA, hsepA, hγA, Or.inr ⟨hdim2, hTeq ▸ hT⟩⟩
    · rcases hPcase with rfl | hcut
      · simp at hPdim; omega
      · have hne : P ≠ ZP := fun heq => hcut.proper (heq ▸ hmemP)
        rw [if_neg hne] at hPdim
        have hdim1 : K1_13_6_3.dimension A = 1 := by omega
        have hPeq : K1_13_6_3.freshImage A = P := by
          by_contra hne'
          have hlt := P0_9_6_3.dim_lt_of_prime_lt hfp hp (lt_of_le_of_ne hfresh_le hne')
          omega
        exact ⟨A, hAp, hAe, hAbir, hFA, hsepA, hγA, Or.inl ⟨hdim1, ZP, hz, h42, hPeq.symm ▸ hcut⟩⟩
  choose fA hAp hAe hAbir hFA hsepA hγA hcaseA using hclassify
  let U := Γc.attach.image fA
  let U₁ := U.filter fun A => K1_13_6_3.dimension A = 1
  let U₂ := U.filter fun A => K1_13_6_3.dimension A = 2
  have hUinfo (A : K1_13_6_3.CoeffIdeal) (hA : A ∈ U) :
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
        toGeneric F ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant F) ∉ K1_13_6_3.freshImage A ∧
        (K1_13_6_3.marksOn Γc s A).Nonempty ∧
        ((K1_13_6_3.dimension A = 1 ∧ ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
            (42 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
            K1_13_6_3.SimpleCut F ZP (K1_13_6_3.freshImage A)) ∨
         (K1_13_6_3.dimension A = 2 ∧ (intersectionIdeal F Q1).IsMinimalPrime (K1_13_6_3.freshImage A))) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hAp γ, hAe γ, hAbir γ, hFA γ, hsepA γ, ⟨γ.val, hγA γ⟩, hcaseA γ⟩
  have hinjU : Set.InjOn K1_13_6_3.freshImage (U : Set K1_13_6_3.CoeffIdeal) := by
    intro A hA B hB heq
    have hAi := hUinfo A hA
    have hBi := hUinfo B hB
    exact P0_9_6_3.freshImage_injective F
      ⟨hAi.1, 0, hAi.2.2.2.1, hAi.2.2.2.2.1⟩
      ⟨hBi.1, 0, hBi.2.2.2.1, hBi.2.2.2.2.1⟩ heq
  -- Helper: `cycleLength ≥ 42 → 42 ≤ cycleWeight`!
  have hcw_ge (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP)
      (h42 : (42 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime) :
      42 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F Q1) ZP := by
    have hne : cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc ZP hz).2.2
    have hle := ENat.toNat_le_toNat h42 hne
    change 42 ≤ (cycleLength (intersectionIdeal F Q1) ZP hz.isPrime).toNat at hle
    simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime] using hle
  -- Piece 1: `dim A = 1` curves (`≤ 2 * (1 + 2*133672*131) * (132 * 4024) / 42 ≤ 886e9`)!
  let C₁ := K1_13_6_3.piecesOf U₁ (K1_13_6_3.marksOn Γc s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
  have hC₁_cap : C₁.union.card ≤ 886000000000 := by
    have hcurves : C₁.curves s := by
      intro i
      let A := U₁.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd1 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact K1_13_6_3.curveSections_of_prime hAi.1 hd1
        (fun γ hγ => hdegΓ γ (K1_13_6_3.mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).1)
        (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₁.degree i := fun i =>
      let A := U₁.equivFin.symm i
      K1_13_6_3.degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.1
    have htotQ : (42 : ℚ) * (C₁.total : ℚ) ≤ ((1 + 2 * K1_13.taylorLength * 131 : ℕ) : ℚ) * ((132 * 4024 : ℕ) : ℚ) := by
      have h1_le : (C₁.total : ℚ) ≤ ∑ A ∈ U₁, affineDegree A := K1_13_6_3.piecesOf_le_degree
      have hdeg_eq : ∑ A ∈ U₁, affineDegree A = ∑ A ∈ U₁, affineDegree (K1_13_6_3.freshImage A) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        exact P0_9_6_3.curve_degree A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
      have hsurf_of (A : U₁) : ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
          (42 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
          K1_13_6_3.SimpleCut F ZP (K1_13_6_3.freshImage A.val) := by
        have hAi := hUinfo A.val (Finset.mem_filter.mp A.property).1
        have hd1 := (Finset.mem_filter.mp A.property).2
        rcases hAi.2.2.2.2.2.2 with ⟨_, ZP, hz, h42, hcut⟩ | ⟨hd2, _⟩
        · exact ⟨ZP, hz, h42, hcut⟩
        · omega
      choose surfOf hSurfMin hSurf42 hCutOf using hsurf_of
      let surfs := U₁.attach.image surfOf
      let allCurves := surfs.biUnion fun S => (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset
      have himg_sub : U₁.image K1_13_6_3.freshImage ⊆ allCurves := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        let A' : U₁ := ⟨A, hA⟩
        exact Finset.mem_biUnion.mpr ⟨surfOf A', Finset.mem_image.mpr ⟨A', Finset.mem_attach _ _, rfl⟩,
          Ideal.mem_minimalPrimesFinset.mpr (hCutOf A').minimal⟩
      have hsurfs_sub : surfs ⊆ (intersectionIdeal F Q1).minimalPrimesFinset := by
        intro S hS
        obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
        exact Ideal.mem_minimalPrimesFinset.mpr (hSurfMin A')
      have hbiUnion_le : ∀ T : Finset K1_13_6_3.JetIdeal,
          ∑ P ∈ T.biUnion (fun S => (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P ≤
          ∑ S ∈ T, ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P := by
        classical
        intro T
        refine Finset.induction_on T (by simp) ?_
        intro S s hS ih
        rw [Finset.biUnion_insert, Finset.sum_insert hS]
        have hsu : ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset ∪
              s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P ≤
            (∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P) +
            (∑ P ∈ s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P) := by
          have h := Finset.sum_union_inter (s₁ := (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset)
            (s₂ := s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset))
            (f := affineDegree)
          have hnn : 0 ≤ ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset ∩
              s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P :=
            Finset.sum_nonneg fun _ _ => affineDegree_nonneg _
          linarith
        exact hsu.trans (add_le_add le_rfl ih)
      calc
        (42 : ℚ) * (C₁.total : ℚ) ≤ 42 * ∑ A ∈ U₁, affineDegree (K1_13_6_3.freshImage A) :=
          mul_le_mul_of_nonneg_left (hdeg_eq ▸ h1_le) (by positivity)
        _ = 42 * ∑ P ∈ U₁.image K1_13_6_3.freshImage, affineDegree P := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ 42 * ∑ P ∈ allCurves, affineDegree P :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ 42 * ∑ S ∈ surfs, ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P :=
          mul_le_mul_of_nonneg_left (hbiUnion_le surfs) (by positivity)
        _ ≤ 42 * ∑ S ∈ surfs, ((1 + 2 * K1_13.taylorLength * 131 : ℕ) : ℚ) * affineDegree S := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => ?_) (by positivity)
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          let _ := (hSurfMin A').isPrime
          exact principalCut_sum_affineDegree_minimalPrimes_le (hCutOf A').proper hmemDeg
        _ = ((1 + 2 * K1_13.taylorLength * 131 : ℕ) : ℚ) * ∑ S ∈ surfs, 42 * affineDegree S := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((1 + 2 * K1_13.taylorLength * 131 : ℕ) : ℚ) *
            ∑ S ∈ surfs, (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) S : ℚ) * affineDegree S := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => ?_) (by positivity)
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcw_ge _ (hSurfMin A') (hSurf42 A'))
            (affineDegree_nonneg _)
        _ ≤ ((1 + 2 * K1_13.taylorLength * 131 : ℕ) : ℚ) *
            ∑ S ∈ (intersectionIdeal F Q1).minimalPrimesFinset,
              (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) S : ℚ) * affineDegree S :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsurfs_sub fun _ _ _ =>
            mul_nonneg (by positivity) (affineDegree_nonneg _)) (by positivity)
        _ ≤ ((1 + 2 * K1_13.taylorLength * 131 : ℕ) : ℚ) * (((shape F).b * (shape Q1).b : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hwt_sum (by positivity)
        _ ≤ ((1 + 2 * K1_13.taylorLength * 131 : ℕ) : ℚ) * ((132 * 4024 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul hFb hQ1b) (by positivity)
    have htotN : 42 * C₁.total ≤ (1 + 2 * K1_13.taylorLength * 131) * (132 * 4024) := by exact_mod_cast htotQ
    have hcap := Koala6978.Jet4.Case2C.pieces_curve_capacity_integral_78 C₁ hmc78 hcurves hpos
    have hnum : (1 + 2 * K1_13.taylorLength * 131) * (132 * 4024) ≤ 21 * 886000000000 := by decide
    omega
  -- Piece 2: `dim A = 2` surfaces (`≤ 4 * ceil(133671 * 132 * 4024 / 2) ≤ 143e9`)!
  let C₂ := K1_13_6_3.piecesOf U₂ (K1_13_6_3.marksOn Γc s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
  have hC₂_cap : C₂.union.card ≤ 143000000000 := by
    have hsurfs : C₂.surfaces s := by
      intro i
      let A := U₂.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd2 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact K1_13_6_3.surfaceSections_of_prime hAi.1 hd2
        (fun γ hγ => hdegΓ γ (K1_13_6_3.mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).1)
        (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₂.degree i := fun i =>
      let A := U₂.equivFin.symm i
      K1_13_6_3.degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.1
    have htotQ : 2 * (C₂.total : ℚ) ≤ (133671 : ℚ) * ((132 * 4024 : ℕ) : ℚ) := by
      have h1_le : (C₂.total : ℚ) ≤ ∑ A ∈ U₂, affineDegree A := K1_13_6_3.piecesOf_le_degree
      have himg_sub : U₂.image K1_13_6_3.freshImage ⊆ (intersectionIdeal F Q1).minimalPrimesFinset := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        have hd2 := (Finset.mem_filter.mp hA).2
        rcases hAi.2.2.2.2.2.2 with ⟨hd1, _⟩ | ⟨_, hmin⟩
        · omega
        · exact Ideal.mem_minimalPrimesFinset.mpr hmin
      calc
        2 * (C₂.total : ℚ) ≤ 2 * ∑ A ∈ U₂, affineDegree A :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = ∑ A ∈ U₂, 2 * affineDegree A := Finset.mul_sum ..
        _ ≤ ∑ A ∈ U₂, 133671 * affineDegree (K1_13_6_3.freshImage A) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAi := hUinfo A (Finset.mem_filter.mp hA).1
          exact surface_degree_bound_77 A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
        _ = 133671 * ∑ A ∈ U₂, affineDegree (K1_13_6_3.freshImage A) := (Finset.mul_sum ..).symm
        _ = 133671 * ∑ P ∈ U₂.image K1_13_6_3.freshImage, affineDegree P := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ 133671 * ∑ P ∈ (intersectionIdeal F Q1).minimalPrimesFinset, affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
            fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ 133671 * ∑ P ∈ (intersectionIdeal F Q1).minimalPrimesFinset,
            (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) P : ℚ) * affineDegree P := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P hP => ?_) (by positivity)
          have hz := Ideal.mem_minimalPrimesFinset.mp hP
          have hne : cycleLength (intersectionIdeal F Q1) P hz.isPrime ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc P hz).2.2
          have h1 : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F Q1) P := by
            have hle := ENat.toNat_le_toNat (hloc P hz).2.1 hne
            change 1 ≤ (cycleLength (intersectionIdeal F Q1) P hz.isPrime).toNat at hle
            simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime] using hle
          exact le_mul_of_one_le_left (affineDegree_nonneg _) (by exact_mod_cast h1)
        _ ≤ 133671 * (((shape F).b * (shape Q1).b : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hwt_sum (by positivity)
        _ ≤ (133671 : ℚ) * ((132 * 4024 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul hFb hQ1b) (by positivity)
    have htotN : 2 * C₂.total ≤ 133671 * (132 * 4024) := by exact_mod_cast htotQ
    have hcap := Koala6978.Jet4.Case2C.pieces_surface_capacity_78 C₂ hmc78 hsurfs hpos
    have hnum : 133671 * (132 * 4024) ≤ 71500000000 := by decide
    omega
  -- Combine `C₁` and `C₂`!
  have hcover : Γc ⊆ C₁.union ∪ C₂.union := by
    intro γ hγ
    let α : Γc := ⟨γ, hγ⟩
    have hAU : fA α ∈ U := Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩
    rcases hcaseA α with ⟨hd1, _⟩ | ⟨hd2, _⟩
    · exact Finset.mem_union_left _ (K1_13_6_3.mem_piecesOf.mpr ⟨fA α, Finset.mem_filter.mpr ⟨hAU, hd1⟩, hγA α⟩)
    · exact Finset.mem_union_right _ (K1_13_6_3.mem_piecesOf.mpr ⟨fA α, Finset.mem_filter.mpr ⟨hAU, hd2⟩, hγA α⟩)
  have hcard : Γc.card ≤ C₁.union.card + C₂.union.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le C₁.union C₂.union)
  omega

/-! ### 4B.5 Bent Mixed-Volume Bound at `K1_13.taylorLength = 133,672` (ZERO `SmallFactor`) -/

/-! ### 4B.6 `Subcase 2c` Transfer, `Row 1/2/3` Lifts, Per-Factor Bound, & Global Pool Bound -/

/-- Exact polynomial congruence mod `ZP`:
    `sep F ^ (2*n) * jetNumerator g n - sep g ^ (2*n) * jetNumerator F n ∈ ZP`! -/
private theorem jetNumerator_congr_mod_prime {F g : Row 4} {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hFZ : toGeneric F ∈ ZP) (hsepF : toGeneric (separant F) ∉ ZP) (hinvF : Invariant F ZP)
    (hgZ : toGeneric g ∈ ZP) (hsepg : toGeneric (separant g) ∉ ZP) :
    Invariant g ZP ∧
    ∀ n : ℕ, toGeneric (separant F) ^ (2 * n) * toGeneric (K1_13_6.jetNumerator g n) -
      toGeneric (separant g) ^ (2 * n) * toGeneric (K1_13_6.jetNumerator F n) ∈ ZP := by
  letI : ZP.IsPrime := hZ
  have hinvg : Invariant g ZP := (invariant_and_jet_transfer hZ hFZ hsepF hinvF hgZ hsepg).1
  refine ⟨hinvg, fun n => ?_⟩
  obtain ⟨DF, _, _, hactF⟩ := K1_13_6_3_2_1.proof F ZP hZ hFZ hsepF hinvF
  obtain ⟨Dg, _, _, hactg⟩ := K1_13_6_3_2_1.proof g ZP hZ hgZ hsepg hinvg
  let e := K1_13_6_3_2.rowAt ZP
  have hsepF_ne : e (separant F) ≠ 0 := fun h0 => hsepF ((K1_13_6_3_2.rowAt_eq_zero ZP _).mp h0)
  have hsepg_ne : e (separant g) ≠ 0 := fun h0 => hsepg ((K1_13_6_3_2.rowAt_eq_zero ZP _).mp h0)
  have hfg : toGeneric (K1_13_6.flowNumerator F g) ∈ ZP := hinvF g hgZ
  have haction_eq (U : Row 4) : Dg (e U) = DF (e U) := by
    have h0 : e (K1_13_6.flowNumerator F g) = 0 := (K1_13_6_3_2.rowAt_eq_zero ZP _).mpr hfg
    have hid : separant F * K1_13_6.flowNumerator g U =
        separant g * K1_13_6.flowNumerator F U - separant U * K1_13_6.flowNumerator F g := by
      unfold K1_13_6.flowNumerator; ring
    have he := congrArg e hid
    simp only [map_mul, map_sub, h0, mul_zero, sub_zero] at he
    apply mul_left_cancel₀ (mul_ne_zero hsepF_ne hsepg_ne)
    calc e (separant F) * e (separant g) * Dg (e U)
        = e (separant F) * (e (separant g) * Dg (e U)) := by ring
      _ = e (separant F) * e (K1_13_6.flowNumerator g U) := by rw [hactg U]
      _ = e (separant g) * e (K1_13_6.flowNumerator F U) := he
      _ = e (separant g) * (e (separant F) * DF (e U)) := by rw [hactF U]
      _ = e (separant F) * e (separant g) * DF (e U) := by ring
  have hiter_eq : ∀ k : ℕ, ((Dg : K1_13_6_3_2.ContractedField ZP → K1_13_6_3_2.ContractedField ZP)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) =
      ((DF : K1_13_6_3_2.ContractedField ZP → K1_13_6_3_2.ContractedField ZP)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hdiv : ((DF : K1_13_6_3_2.ContractedField ZP → K1_13_6_3_2.ContractedField ZP)^[k])
          (K1_13_6_3_2.jetCoordinate e 0) =
          e (K1_13_6.jetNumerator F k) / e (separant F) ^ (2 * k) := by
        rw [K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF, mul_div_cancel_left₀ _ (pow_ne_zero _ hsepF_ne)]
      rw [hdiv]
      set num := e (K1_13_6.jetNumerator F k)
      set den := e (separant F) ^ (2 * k)
      have hden_ne : den ≠ 0 := pow_ne_zero _ hsepF_ne
      have hD_quot (D : Derivation Geom (K1_13_6_3_2.ContractedField ZP) (K1_13_6_3_2.ContractedField ZP)) :
          D (num / den) = (den * D num - num * D den) / (den * den) := by
        have h1 : num = (num / den) * den := (div_mul_cancel₀ num hden_ne).symm
        have h2 := congrArg D h1
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
        rw [eq_div_iff (mul_ne_zero hden_ne hden_ne)]
        linear_combination -den * h2 + D den * h1
      have hD_den : Dg den = DF den := by
        dsimp only [den]
        rw [Derivation.leibniz_pow, Derivation.leibniz_pow, haction_eq (separant F)]
      rw [hD_quot Dg, hD_quot DF, hD_den, haction_eq (K1_13_6.jetNumerator F k)]
  have hdiff_row : e (separant F ^ (2 * n) * K1_13_6.jetNumerator g n -
      separant g ^ (2 * n) * K1_13_6.jetNumerator F n) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow,
      K1_13_6_3_2.jetNumerator_eq_iterate e g Dg hactg,
      K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF, hiter_eq n]
    ring
  have hmem := (K1_13_6_3_2.rowAt_eq_zero ZP _).mp hdiff_row
  simpa only [toGeneric, map_sub, map_mul, map_pow] using hmem

/-- `SimpleCut` invariance across `g` and `F` on any regular prime `C ≥ ZP`! -/
private theorem simpleCut_iff_of_invariant {F g : Row 4} {ZP C : K1_13_6_3.JetIdeal}
    (hZ : ZP.IsPrime) (hC : C.IsPrime) (hZC : ZP ≤ C)
    (hFZ : toGeneric F ∈ ZP) (hsepFC : toGeneric (separant F) ∉ C) (hinvF : Invariant F ZP)
    (hgZ : toGeneric g ∈ ZP) (hsepgC : toGeneric (separant g) ∉ C) :
    K1_13_6_3.SimpleCut g ZP C ↔ K1_13_6_3.SimpleCut F ZP C := by
  letI : ZP.IsPrime := hZ
  letI : C.IsPrime := hC
  have hsepFZ : toGeneric (separant F) ∉ ZP := fun h => hsepFC (hZC h)
  have hsepgZ : toGeneric (separant g) ∉ ZP := fun h => hsepgC (hZC h)
  obtain ⟨hinvg, hcongr⟩ := jetNumerator_congr_mod_prime hZ hFZ hsepFZ hinvF hgZ hsepgZ
  have hmem_congr := hcongr K1_13.taylorLength
  -- For ANY prime `P ≥ ZP` with `sep F, sep g ∉ P`, `mem g ∈ P ↔ mem F ∈ P`!
  have hmem_iff (P : Ideal GeoJets) (hP : P.IsPrime) (hZP : ZP ≤ P)
      (hsF : toGeneric (separant F) ∉ P) (hsg : toGeneric (separant g) ∉ P) :
      toGeneric (K1_13_6.membershipTest g) ∈ P ↔ toGeneric (K1_13_6.membershipTest F) ∈ P := by
    have hdiff : toGeneric (separant F) ^ (2 * K1_13.taylorLength) * toGeneric (K1_13_6.membershipTest g) -
        toGeneric (separant g) ^ (2 * K1_13.taylorLength) * toGeneric (K1_13_6.membershipTest F) ∈ P :=
      hZP hmem_congr
    have hsFp : toGeneric (separant F) ^ (2 * K1_13.taylorLength) ∉ P := fun h => hsF (hP.mem_of_pow_mem _ h)
    have hsgp : toGeneric (separant g) ^ (2 * K1_13.taylorLength) ∉ P := fun h => hsg (hP.mem_of_pow_mem _ h)
    constructor
    · intro hg
      have hm := (P.sub_mem_iff_right (P.mul_mem_left _ hg)).mp hdiff
      exact (hP.mem_or_mem hm).resolve_left hsgp
    · intro hF
      have hm := (P.sub_mem_iff_left (P.mul_mem_left _ hF)).mp hdiff
      exact (hP.mem_or_mem hm).resolve_left hsFp
  have hnext_iff : toGeneric (K1_13_6.nextTest g) ∈ C ↔ toGeneric (K1_13_6.nextTest F) ∈ C := by
    have hdiff := hZC (hcongr (K1_13.taylorLength + 1))
    have hsFp : toGeneric (separant F) ^ (2 * (K1_13.taylorLength + 1)) ∉ C := fun h => hsepFC (hC.mem_of_pow_mem _ h)
    have hsgp : toGeneric (separant g) ^ (2 * (K1_13.taylorLength + 1)) ∉ C := fun h => hsepgC (hC.mem_of_pow_mem _ h)
    constructor
    · intro hg
      have hm := (C.sub_mem_iff_right (C.mul_mem_left _ hg)).mp hdiff
      exact (hC.mem_or_mem hm).resolve_left hsgp
    · intro hF
      have hm := (C.sub_mem_iff_left (C.mul_mem_left _ hF)).mp hdiff
      exact (hC.mem_or_mem hm).resolve_left hsFp
  -- In `Localization.AtPrime C`, `(divisorIdeal ZP (membershipTest g)).map φ = (divisorIdeal ZP (membershipTest F)).map φ`!
  let R := Localization.AtPrime C
  let φ := algebraMap GeoJets R
  have hmap_eq : (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ =
      (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ := by
    have huF : IsUnit (φ (toGeneric (separant F) ^ (2 * K1_13.taylorLength))) := by
      rw [map_pow]; exact ((IsLocalization.AtPrime.isUnit_to_map_iff R C _).mpr hsepFC).pow _
    have hug : IsUnit (φ (toGeneric (separant g) ^ (2 * K1_13.taylorLength))) := by
      rw [map_pow]; exact ((IsLocalization.AtPrime.isUnit_to_map_iff R C _).mpr hsepgC).pow _
    have hZmap : φ (toGeneric (separant F) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest g)) -
        φ (toGeneric (separant g) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest F)) ∈ ZP.map φ := by
      rw [← map_mul, ← map_mul, ← map_sub]
      exact Ideal.mem_map_of_mem φ hmem_congr
    apply le_antisymm
    · rw [divisorIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      refine sup_le (Ideal.map_mono le_sup_left) (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
      have h1 : φ (toGeneric (separant F) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest g)) ∈
          (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ := by
        have hmF : φ (toGeneric (K1_13_6.membershipTest F)) ∈ (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ :=
          Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        have hZ' : _ ∈ (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ :=
          Ideal.map_mono le_sup_left hZmap
        exact (((divisorIdeal ZP (K1_13_6.membershipTest F)).map φ).sub_mem_iff_left (Ideal.mul_mem_left _ _ hmF)).mp hZ'
      obtain ⟨uF, huF_eq⟩ := huF
      have h2 := Ideal.mul_mem_left _ ((uF⁻¹ : Rˣ) : R) h1
      rwa [← mul_assoc, ← huF_eq, Units.inv_mul, one_mul] at h2
    · rw [divisorIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      refine sup_le (Ideal.map_mono le_sup_left) (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
      have h1 : φ (toGeneric (separant g) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest F)) ∈
          (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ := by
        have hmg : φ (toGeneric (K1_13_6.membershipTest g)) ∈ (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ :=
          Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        have hZ' : _ ∈ (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ :=
          Ideal.map_mono le_sup_left hZmap
        exact (((divisorIdeal ZP (K1_13_6.membershipTest g)).map φ).sub_mem_iff_right (Ideal.mul_mem_left _ _ hmg)).mp hZ'
      obtain ⟨ug, hug_eq⟩ := hug
      have h2 := Ideal.mul_mem_left _ ((ug⁻¹ : Rˣ) : R) h1
      rwa [← mul_assoc, ← hug_eq, Units.inv_mul, one_mul] at h2
  have hlen_eq : cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C hC =
      cycleLength (divisorIdeal ZP (K1_13_6.membershipTest F)) C hC := by
    change Module.length R (R ⧸ (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ) =
      Module.length R (R ⧸ (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ)
    rw [hmap_eq]
  have hmin_iff : (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C ↔
      (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime C := by
    constructor
    · intro hmg
      refine ⟨⟨hC, sup_le hZC (Ideal.span_singleton_le_iff_mem _ |>.mpr
        ((hmem_iff C hC hZC hsepFC hsepgC).mp (hmg.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩, ?_⟩
      intro P ⟨hP, hFP⟩ hPC
      have hZP : ZP ≤ P := le_sup_left.trans hFP
      have hmemP : toGeneric (K1_13_6.membershipTest g) ∈ P :=
        (hmem_iff P hP hZP (fun h => hsepFC (hPC h)) (fun h => hsepgC (hPC h))).mpr
          (hFP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      exact hmg.2 ⟨hP, sup_le hZP (Ideal.span_singleton_le_iff_mem _ |>.mpr hmemP)⟩ hPC
    · intro hmF
      refine ⟨⟨hC, sup_le hZC (Ideal.span_singleton_le_iff_mem _ |>.mpr
        ((hmem_iff C hC hZC hsepFC hsepgC).mpr (hmF.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩, ?_⟩
      intro P ⟨hP, hgP⟩ hPC
      have hZP : ZP ≤ P := le_sup_left.trans hgP
      have hmemP : toGeneric (K1_13_6.membershipTest F) ∈ P :=
        (hmem_iff P hP hZP (fun h => hsepFC (hPC h)) (fun h => hsepgC (hPC h))).mp
          (hgP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      exact hmF.2 ⟨hP, sup_le hZP (Ideal.span_singleton_le_iff_mem _ |>.mpr hmemP)⟩ hPC
  constructor
  · intro h
    exact ⟨mt (hmem_iff ZP hZ le_rfl hsepFZ hsepgZ).mpr h.proper,
      hmin_iff.mp h.minimal, hlen_eq ▸ h.one, hnext_iff.mp h.next⟩
  · intro h
    exact ⟨mt (hmem_iff ZP hZ le_rfl hsepFZ hsepgZ).mp h.proper,
      hmin_iff.mpr h.minimal, hlen_eq.symm ▸ h.one, hnext_iff.mpr h.next⟩

/-- Build a valid `K1_13_6_2.Branch f cut 1` on any non-continued regular mark! -/
theorem branch_of_noncontinued_77 {F Q1 f cut : Row 4} {ZP : K1_13_6_3.JetIdeal} {r : ℕ}
    (hzFQ : (intersectionIdeal F Q1).IsMinimalPrime ZP)
    (h42 : (42 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hzFQ.isPrime)
    (hinvF : Invariant F ZP)
    (hzfc : (intersectionIdeal f cut).IsMinimalPrime ZP)
    (hchart : CanonicalChart f ZP r)
    {S : Polynomial Geom} (hSdeg : S.natDegree < taylorLen77)
    (hZS : ZP ≤ markIdeal S) (hsepFS : atJet (separant F) S ≠ 0)
    (hsepgS : atJet (separant ((separant^[r]) f)) S ≠ 0)
    (hnc : ¬ ContinuedMark77 F Q1 42 S) :
    ∃ b : K1_13_6_2.Branch f cut 1, b.surface = ZP ∧ b.r = r ∧ b.Contains (K1_13_6_2.actualPoint S) := by
  let g := (separant^[r]) f
  have hFZ : toGeneric F ∈ ZP := hzFQ.le (Ideal.subset_span (Or.inl rfl))
  have hsepFZ : toGeneric (separant F) ∉ ZP := fun h => hsepFS (K1_13_6_1.mem_markIdeal.mp (hZS h))
  have hgZ : toGeneric g ∈ ZP := hchart.2.1 r le_rfl
  have hsepgZ : toGeneric (separant g) ∉ ZP := hchart.2.2
  obtain ⟨hinvg, hmem_iff⟩ := invariant_and_jet_transfer hzFQ.isPrime hFZ hsepFZ hinvF hgZ hsepgZ
  have hprop : toGeneric (K1_13_6.membershipTest g) ∉ ZP := by
    intro hm
    apply hnc
    exact ⟨ZP, hzFQ, h42, hinvF, hZS, hsepFS, Or.inl ((hmem_iff K1_13.taylorLength).mp hm)⟩
  have hgS : atJet g S = 0 := K1_13_6_1.mem_markIdeal.mp (hZS hgZ)
  have hmemS : toGeneric (K1_13_6.membershipTest g) ∈ markIdeal S := by
    apply K1_13_6_1.mem_markIdeal.mpr
    change atJet (K1_13_6.jetNumerator g K1_13.taylorLength) S = 0
    rw [K1_13_6.eval_jetNumerator _ _ hgS, Polynomial.iterate_derivative_eq_zero hSdeg]
    simp
  have hdiv_le : divisorIdeal ZP (K1_13_6.membershipTest g) ≤ markIdeal S :=
    sup_le hZS (Ideal.span_singleton_le_iff_mem _ |>.mpr hmemS)
  have _ : (markIdeal S).IsPrime := RingHom.ker_isPrime _
  obtain ⟨C, hCmin, hCS⟩ := Ideal.exists_minimalPrimes_le hdiv_le
  have hZC : ZP ≤ C := le_sup_left.trans hCmin.le
  have hsepFC : toGeneric (separant F) ∉ C := fun h => hsepFS (K1_13_6_1.mem_markIdeal.mp (hCS h))
  have hsepgC : toGeneric (separant g) ∉ C := fun h => hsepgS (K1_13_6_1.mem_markIdeal.mp (hCS h))
  have hterm : cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C hCmin.isPrime ≠ 1 ∨
      toGeneric (K1_13_6.nextTest g) ∉ C := by
    by_contra h
    push_neg at h
    have hsg : K1_13_6_3.SimpleCut g ZP C := ⟨hprop, hCmin, h.1, h.2⟩
    have hsF : K1_13_6_3.SimpleCut F ZP C :=
      (simpleCut_iff_of_invariant hzFQ.isPrime hCmin.isPrime hZC hFZ hsepFC hinvF hgZ hsepgC).mp hsg
    exact hnc ⟨ZP, hzFQ, h42, hinvF, hZS, hsepFS, Or.inr ⟨C, hsF, hCS⟩⟩
  let b : K1_13_6_2.Branch f cut 1 :=
    ⟨ZP, r, hzfc, K1_13_6_3_6.length_pos hzfc.isPrime hzfc.le, hchart, hinvg, hprop, C, hCmin, hsepgC, hterm⟩
  refine ⟨b, rfl, rfl, ?_, ?_⟩
  · intro P hP
    have hPM : P ∈ markIdeal S := hCS hP
    exact hPM
  · intro h0
    have hPM : toGeneric (separant g) ∈ markIdeal S := h0
    exact hsepgS (K1_13_6_1.mem_markIdeal.mp hPM)

/-- `Row 1` (`j = 0`) factor bound: at most `b` roots via `Polynomial.card_roots'`! -/
theorem subcase2c_row1_bound {w Γ s} (hm : Messages6977 w Γ s)
    (f : Row 4) (hf : f ≠ 0) (hj0 : (shape f).j = 0)
    (Δ : Finset K) (hΔsub : Δ ⊆ Γ) (hΔon : ∀ γ ∈ Δ, atJet f (extend (s γ)) = 0) :
    Δ.card ≤ (shape f).b := by
  classical
  -- Since `indexDegree f = 0`, every monomial in `f.support` has `m 1 = m 2 = m 3 = 0`!
  have hm0 : ∀ m ∈ f.support, m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by
    intro m hmf
    have hle : m.sum (fun i a => i.val * a) ≤ indexDegree f :=
      Finset.le_sup (f := fun s : JetExp => s.sum fun i a => i.val * a) hmf
    rw [show indexDegree f = 0 from hj0, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hle
    omega
  -- Map `toGeneric f` to a 1-variable polynomial `P ∈ Polynomial GeoField` via `X 0 ↦ X`, `X 1,2,3 ↦ 0`!
  let ev1 : GeoJets →+* Polynomial GeoField :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0]
  let P : Polynomial GeoField := ev1 (toGeneric f)
  have hP_eval (S : Polynomial Geom) : P.eval (genericCoeffs S) = genericCoeffs (atJet f S) := by
    have hgf : toGeneric f = ∑ m ∈ f.support, MvPolynomial.monomial m (genericCoeffs (f.coeff m)) := by
      conv_lhs => rw [toGeneric, f.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.map_monomial]
    have h1 : P = ∑ m ∈ f.support, Polynomial.C (genericCoeffs (f.coeff m)) * Polynomial.X ^ (m 0) := by
      dsimp only [P]; rw [hgf, map_sum]
      refine Finset.sum_congr rfl fun m hmf => ?_
      obtain ⟨h1, h2, h3⟩ := hm0 m hmf
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
      simp [h1, h2, h3]
    have h1ev : (∑ m ∈ f.support, Polynomial.C (genericCoeffs (f.coeff m)) * Polynomial.X ^ m 0).eval (genericCoeffs S) =
        ∑ m ∈ f.support, (Polynomial.C (genericCoeffs (f.coeff m)) * Polynomial.X ^ m 0).eval (genericCoeffs S) :=
      map_sum (Polynomial.evalRingHom (genericCoeffs S)) _ _
    rw [h1, h1ev]
    conv_rhs => rw [atJet, f.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hmf => ?_
    obtain ⟨h1, h2, h3⟩ := hm0 m hmf
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      MvPolynomial.eval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    simp [h1, h2, h3, K1_13.jet, map_pow]
  have hP_ne : P ≠ 0 := by
    intro h0
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hf
    have hgf : toGeneric f = ∑ m ∈ f.support, MvPolynomial.monomial m (genericCoeffs (f.coeff m)) := by
      conv_lhs => rw [toGeneric, f.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.map_monomial]
    have h1 : P = ∑ m ∈ f.support, Polynomial.C (genericCoeffs (f.coeff m)) * Polynomial.X ^ (m 0) := by
      dsimp only [P]; rw [hgf, map_sum]
      refine Finset.sum_congr rfl fun m hmf => ?_
      obtain ⟨h1, h2, h3⟩ := hm0 m hmf
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
      simp [h1, h2, h3]
    have hc := congrArg (fun U : Polynomial GeoField => U.coeff (m₀ 0)) (h1.symm.trans h0)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · simp only [ite_true, mul_one] at hc
      have hinj : Function.Injective genericCoeffs :=
        (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
      exact MvPolynomial.mem_support_iff.mp hm₀ (hinj (hc.trans (map_zero _).symm))
    · intro m hmf hne
      obtain ⟨h1, h2, h3⟩ := hm0 m hmf
      obtain ⟨h1₀, h2₀, h3₀⟩ := hm0 m₀ hm₀
      have hmne : m 0 ≠ m₀ 0 := by
        intro heq; apply hne; ext i; fin_cases i <;> simp [heq, h1, h2, h3, h1₀, h2₀, h3₀]
      rw [if_neg hmne.symm, mul_zero]
    · intro h; exact (h hm₀).elim
  have hP_deg : P.natDegree ≤ (shape f).b := by
    have hgf : toGeneric f = ∑ m ∈ f.support, MvPolynomial.monomial m (genericCoeffs (f.coeff m)) := by
      conv_lhs => rw [toGeneric, f.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.map_monomial]
    have h1 : P = ∑ m ∈ f.support, Polynomial.C (genericCoeffs (f.coeff m)) * Polynomial.X ^ (m 0) := by
      dsimp only [P]; rw [hgf, map_sum]
      refine Finset.sum_congr rfl fun m hmf => ?_
      obtain ⟨h1, h2, h3⟩ := hm0 m hmf
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
      simp [h1, h2, h3]
    rw [h1]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hmf => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    have hle : m.sum (fun _ a => a) ≤ f.totalDegree := MvPolynomial.le_totalDegree hmf
    have h0le : m 0 ≤ m.sum (fun _ a => a) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    exact h0le.trans hle
  let rootsImg := Δ.image fun γ => genericCoeffs (extend (s γ))
  have hinj : Set.InjOn (fun γ => genericCoeffs (extend (s γ))) (Δ : Set K) := by
    intro γ₁ h₁ γ₂ h₂ heq
    have hinjC : Function.Injective genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
    exact hm.distinct (hΔsub h₁) (hΔsub h₂) (Polynomial.map_injective embed embed.injective (hinjC heq))
  have hsub : rootsImg.val ⊆ P.roots := by
    intro x hx
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval, hΔon γ hγ, map_zero]
  have hnd : rootsImg.val.Nodup := rootsImg.nodup
  calc Δ.card = rootsImg.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.card := Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ (shape f).b := hP_deg

/-- Standalone helper: for any height-2 non-cylinder prime `ZP` (`toGeneric F ∈ ZP, sep F ∉ ZP`),
    `ZP.comap (MvPolynomial.rename Fin.castSucc)` has height `≤ 1`! -/
theorem noncyl_comap3_height_le_one {F : Row 4} {ZP : Ideal GeoJets}
    (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hFZ : toGeneric F ∈ ZP) (hsepFZ : toGeneric (separant F) ∉ ZP) :
    (ZP.comap (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom).height ≤ 1 := by
  classical
  letI : ZP.IsPrime := hZ
  let e3 : GeoJets ≃ₐ[GeoField] Polynomial (MvPolynomial (Fin 3) GeoField) :=
    (MvPolynomial.renameEquiv GeoField (finSuccEquivLast (n := 3))).trans
      (MvPolynomial.optionEquivLeft GeoField (Fin 3))
  let incl3 : MvPolynomial (Fin 3) GeoField →ₐ[GeoField] GeoJets :=
    MvPolynomial.rename Fin.castSucc
  have he3_incl (c : MvPolynomial (Fin 3) GeoField) : e3 (incl3 c) = Polynomial.C c := by
    dsimp only [e3, incl3]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
    have hcomp : (finSuccEquivLast (n := 3)) ∘ Fin.castSucc = Option.some := by
      funext i; exact finSuccEquivLast_castSucc i
    rw [hcomp]
    induction c using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.optionEquivLeft_C]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i iha => simp [map_mul, iha, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
  have he3_X3 : e3 (MvPolynomial.X (3 : Fin 4)) = Polynomial.X := by
    dsimp only [e3]; rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    change MvPolynomial.optionEquivLeft GeoField (Fin 3) (MvPolynomial.X (finSuccEquivLast (Fin.last 3))) = _
    rw [finSuccEquivLast_last]; exact MvPolynomial.optionEquivLeft_X_none _ _
  have he3_pderiv (P : GeoJets) : e3 (MvPolynomial.pderiv (3 : Fin 4) P) = (e3 P).derivative := by
    dsimp only [e3]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.renameEquiv_apply, ← MvPolynomial.pderiv_rename (finSuccEquivLast (n := 3)).injective]
    change MvPolynomial.optionEquivLeft GeoField (Fin 3)
      (MvPolynomial.pderiv (finSuccEquivLast (Fin.last 3)) _) = _
    rw [finSuccEquivLast_last]; exact MvPolynomial.optionEquivLeft_pderiv_none _
  let Z3 : Ideal (MvPolynomial (Fin 3) GeoField) := ZP.comap incl3.toRingHom
  have hZ3_prime : Z3.IsPrime := Ideal.IsPrime.comap incl3.toRingHom
  change Z3.height ≤ 1
  by_contra hgt
  have hZ3_ge2 : (2 : ℕ∞) ≤ Z3.height := Order.add_one_le_of_lt (lt_of_not_ge hgt)
  let cyl := Z3.map incl3.toRingHom
  have hcyl_le : cyl ≤ ZP := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hmap_prime (Q : Ideal (MvPolynomial (Fin 3) GeoField)) (hQ : Q.IsPrime) :
      (Q.map incl3.toRingHom).IsPrime ∧ (Q.map incl3.toRingHom).comap incl3.toRingHom = Q := by
    letI : Q.IsPrime := hQ
    let qM : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Q) :=
      (Polynomial.mapRingHom (Ideal.Quotient.mk Q)).comp e3.toRingHom
    have hk : RingHom.ker qM = Q.map incl3.toRingHom := by
      apply le_antisymm
      · intro P hP
        have hPeq : P = ∑ k ∈ (e3 P).support, incl3 ((e3 P).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
          apply e3.injective; rw [map_sum]; conv_lhs => rw [(e3 P).as_sum_support]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hPeq]; apply Ideal.sum_mem; intro k _
        have hck : (e3 P).coeff k ∈ Q := by
          have := congrArg (fun U => U.coeff k) (RingHom.mem_ker.mp hP)
          simpa [qM, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)
      · rw [Ideal.map_le_iff_le_comap]; intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change Polynomial.map (Ideal.Quotient.mk Q) (e3 (incl3 c)) = 0
        rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
    refine ⟨hk ▸ RingHom.ker_isPrime qM, ?_⟩
    ext c; rw [Ideal.mem_comap, ← hk, RingHom.mem_ker]
    change Polynomial.map (Ideal.Quotient.mk Q) (e3 (incl3 c)) = 0 ↔ c ∈ Q
    rw [he3_incl, Polynomial.map_C, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hcyl_prime : cyl.IsPrime := (hmap_prime Z3 hZ3_prime).1
  have hcyl_ht : Z3.height ≤ cyl.height := by
    obtain ⟨s, hslast, hslen⟩ := Ideal.exists_ltSeries_length_eq_height Z3
    let liftS : LTSeries (PrimeSpectrum GeoJets) :=
      { length := s.length
        toFun := fun i => ⟨(s i).asIdeal.map incl3.toRingHom, (hmap_prime _ (s i).isPrime).1⟩
        step := fun i => by
          have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
          refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
          have := congrArg (Ideal.comap incl3.toRingHom) heq
          rwa [(hmap_prime _ (s i.castSucc).isPrime).2, (hmap_prime _ (s i.succ).isPrime).2] at this }
    have hlast : liftS.last = ⟨cyl, hcyl_prime⟩ := by
      apply PrimeSpectrum.ext
      change (s.last.asIdeal).map incl3.toRingHom = Z3.map incl3.toRingHom
      rw [hslast]
    have h1 : (liftS.length : ℕ∞) ≤ cyl.height := by
      rw [PrimeSpectrum.height_eq_orderHeight ⟨cyl, hcyl_prime⟩]
      exact Order.length_le_height (x := (⟨cyl, hcyl_prime⟩ : PrimeSpectrum GeoJets)) hlast.le
    rw [← hslen]
    exact h1
  have hcyl_eq : cyl = ZP := by
    by_contra hne
    letI : cyl.IsPrime := hcyl_prime
    have hlt_ht : cyl.height < ZP.height := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hcyl_le hne)
    exact lt_irrefl _ (lt_of_le_of_lt (hZ3_ge2.trans hcyl_ht) (hZht ▸ hlt_ht))
  rw [← hcyl_eq] at hFZ hsepFZ
  apply hsepFZ
  have hF_coeffs : ∀ k, (e3 (toGeneric F)).coeff k ∈ Z3 := by
    intro k
    let qMap : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Z3) :=
      (Polynomial.mapRingHom (Ideal.Quotient.mk Z3)).comp e3.toRingHom
    have h0 : qMap (toGeneric F) = 0 := by
      have hle : cyl ≤ RingHom.ker qMap := by
        rw [Ideal.map_le_iff_le_comap]; intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change Polynomial.map (Ideal.Quotient.mk Z3) (e3 (incl3 c)) = 0
        rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
      exact RingHom.mem_ker.mp (hle hFZ)
    have := congrArg (fun U => U.coeff k) h0
    simpa [qMap, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this
  have hsep_eq : toGeneric (separant F) =
      ∑ k ∈ (e3 (toGeneric (separant F))).support,
        incl3 ((e3 (toGeneric (separant F))).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
    apply e3.injective; rw [map_sum]; conv_lhs => rw [(e3 _).as_sum_support]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hsep_eq]; apply Ideal.sum_mem; intro k _
  have hck : (e3 (toGeneric (separant F))).coeff k ∈ Z3 := by
    change (e3 (MvPolynomial.map genericCoeffs (MvPolynomial.pderiv 3 F))).coeff k ∈ Z3
    rw [← MvPolynomial.pderiv_map, he3_pderiv, Polynomial.coeff_derivative]
    exact Z3.mul_mem_right _ (hF_coeffs (k + 1))
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)

end
end Subcase2cPool

end Koala6978.Jet4.Descent
