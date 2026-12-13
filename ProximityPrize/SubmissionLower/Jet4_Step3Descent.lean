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

Provides the complete `69.77` (`A = 179,662`, `h_low = 2,370`, `D = 133,441`, `N₄ = 18,021,865,398,957`)
3-cut descent and global `Subcase 2c` pool assembly:
1. **Section 1 (`Messages6977` & `PR714_77` + Modular Remainder `W_max = 919`):**
   - `Messages6977 w Γ s` (`agreement = 179,662`, `degree ≤ 133,441`) with 1-line monotonicity
     `Messages6977.to6978` reusing all 13 verified `Jet4_*` modules verbatim.
   - Unmodified PR #714 rank at `69.77`: `pr714_sourceRank_77_ge` (`833,042,706,201,428,500`),
     `pr714LayerNeed77 = 18,021,865,398,957`, and `O(1680)` modular-remainder certificate proving
     `∑ m ∈ jetColumns, (2 * jetWeight m) / 920 < 18,021,865,398,957` (`W_max = 919`).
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

abbrev agreement6977 : ℕ := 179652
abbrev bankDegree6977 : ℕ := 133395
abbrev errors6977 : ℕ := 82482
abbrev incidenceGap6977 : ℕ := 46221

abbrev pr714Cutoff77 : ℕ := 3000 * agreement6977 - 1
abbrev pr714Width77 : ℕ := agreement6977 - bankDegree6977 + 3
abbrev pr714LayerNeed77 : ℕ := 18021865398957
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
  degree γ hγ := (h.degree γ hγ).trans (by decide : bankDegree6977 ≤ 133458)
  hits γ hγ := by
    obtain ⟨T, hT, hval⟩ := h.hits γ hγ
    exact ⟨T, (by decide : 179652 ≤ agreement6977).trans hT, hval⟩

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
    `46221 * Γ.card ≤ 82482 * d + 46221`. -/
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
  have h78 : 46257 * Γ.card ≤ 82492 * d + 46257 := by
    let l : ℤ := Γ.card
    let x : ℤ := a
    have hb : (b : ℤ) = x - 46257 := by
      dsimp [b, x, a]
      push_cast [Nat.cast_sub hpN, Nat.cast_sub (hpN.trans (by decide : 133395 ≤ 179652))]
      ring
    have hu : (Fintype.card U : ℤ) = x + 82492 := by
      rw [hU]
      dsimp [x, a]
      push_cast [Nat.cast_sub (hpN.trans (by decide : 133395 ≤ 262144)),
        Nat.cast_sub (hpN.trans (by decide : 133395 ≤ 179652))]
      ring
    have hinc' : l * x ≤ (x + 82492) * (d : ℤ) := by
      rw [← hu]; dsimp only [l, x]; exact_mod_cast hincNat
    have hinc : (l - (d : ℤ)) * x ≤ 82492 * d := by nlinarith only [hinc']
    by_contra! hbadNat
    have hbad : 82492 * (d : ℤ) < (l - 1) * 46257 := by
      have hc : 82492 * (d : ℤ) + 46257 < 46257 * l := by dsimp only [l]; exact_mod_cast hbadNat
      linarith only [hc]
    have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
    have hl0 : (0 : ℤ) < l := by dsimp [l]; exact_mod_cast (show 0 < Γ.card by omega)
    have hk : 0 < l - (d : ℤ) := by linarith only [hbad, hd0]
    have hcoef : 36235 * (d : ℤ) < (l - (d : ℤ)) * 46257 := by linarith only [hbad]
    have hden : 0 < 82492 * 46257 - 36235 * x := by
      have hle := mul_le_mul_of_nonneg_left hinc (by decide : (0 : ℤ) ≤ 36235)
      have hlt := mul_lt_mul_of_pos_right hcoef (by decide : (0 : ℤ) < 82492)
      have hpos : 0 < (l - (d : ℤ)) * (82492 * 46257 - 36235 * x) := by nlinarith only [hle, hlt]
      exact pos_of_mul_pos_right hpos hk.le
    have hdenNat : Fintype.card U * b < a * a := by
      have hi : (Fintype.card U : ℤ) * (b : ℤ) < x * x := by rw [hu, hb]; nlinarith only [hden]
      dsimp only [x] at hi; exact_mod_cast hi
    have hba : b ≤ a := Nat.sub_le_sub_right (by decide : 133395 ≤ 179652) _
    have hj := Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le Γ supports a b hsize hpair
    have hjInt : l * ((a * a - Fintype.card U * b : ℕ) : ℤ) ≤
        (Fintype.card U : ℤ) * ((a - b : ℕ) : ℤ) := by dsimp only [l]; exact_mod_cast hj
    push_cast [Nat.cast_sub hba, Nat.cast_sub hdenNat.le] at hjInt
    rw [hu, hb] at hjInt
    have hj' : (l - 1) * 82492 * 46257 ≤ (36235 * l + 46257) * x := by nlinarith only [hjInt]
    have hle := mul_le_mul_of_nonneg_left hj' hk.le
    have hle' := mul_le_mul_of_nonneg_left hinc (show 0 ≤ 36235 * l + 46257 by linarith only [hl0])
    have hpos := mul_lt_mul_of_pos_left hbad (show 0 < 82492 * l by linarith only [hl0])
    nlinarith only [hle, hle', hpos]
  -- Exact incidence-ratio monotonicity: 46221 * 82492 = 3,812,862,732 <= 3,815,369,874 = 46257 * 82482
  have hmul : 46257 * (46221 * Γ.card) ≤ 46257 * (82482 * d + 46221) := by
    have h1 := Nat.mul_le_mul_left 46221 h78
    have h2 : 46221 * 82492 ≤ 46257 * 82482 := by decide
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

/-! ### PR #714 Unmodified Bank at `69.77` (`A = 179,662`, `D = 133,441`, `N₄ = 18,021,865,398,957`) -/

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

theorem pr714_sourceRank_77_ge : 866914544157022904 ≤ pr714SourceRank77 := by
  have hr : (∑ i : ExpandedTaper6970.BlockIndex, ExpandedTaper6970.debit i) ≤ 358677469259814 :=
    ExpandedTaper6970.rank_budget_of_certificates
      ExpandedPlateauSum6970.certified_plateau ExpandedTaper6970.exact_remainder_le
  let R := ExpandedWidePrimary6970.rankCharge
  have hR : R ≤ 358677469259814 := by simpa only [R, ExpandedWidePrimary6970.rankCharge_eq] using hr
  change 866914544157022904 ≤
    (3000 * 179652 * 427286700047 + 528262870825850 - 133395 * 1015009542543574) - 262144 * R
  omega

theorem pr714_ceil_gt_77 : pr714Width77 * (pr714LayerNeed77 - 1) < pr714SourceRank77 := by
  have h := pr714_sourceRank_77_ge
  change 46260 * (18021865398957 - 1) < pr714SourceRank77
  omega

/-- Exact `w = 2b + 10j + 28t` linear weight on `JetExp = Fin 4 →₀ ℕ`. -/
def jetWeight (m : K1_13_2_2.JetExp) : ℕ :=
  2 * m.weight K1_13_2_2.gradeWeight + 10 * m.weight K1_13_2_2.oldWeight + 28 * m 3

theorem jetWeight_eq_coords (m : K1_13_2_2.JetExp) :
    jetWeight m = 2 * m 0 + 12 * m 1 + 22 * m 2 + 60 * m 3 := by
  unfold jetWeight
  rw [ExpandedColumns6970.sumGrade, ExpandedColumns6970.sumOld]
  omega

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

theorem le_bMax77_iff {u b : ℕ} (hu : u ≤ 1679) (_hub : u ≤ b) :
    b ≤ bMax77 u ↔ b ≤ 4024 ∧ u ≤ ExpandedTaper6970.cap b := by
  unfold bMax77 ExpandedTaper6970.cap
  by_cases h3514 : b < 3514
  · rw [ite_eq_left h3514]; omega
  · rw [ite_eq_right h3514]; omega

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

/-- Exact `O(1)` closed-form `(cnt, 2 * sj, st)` for `fiber3 u` in `ℤ`. -/
private def closedFiberZ (u : ℕ) : ℤ × ℤ × ℤ :=
  let hi := min (min 500 u) ((1679 - u) / 2)
  let N := hi + 1
  let n1 := if 2 * u ≤ 1679 then min N (1680 - 2 * u) else 0
  let uz : ℤ := u
  let c1 := (uz + 1) * (n1 : ℤ) - s1Z n1
  let sj2_1 := 3 * (uz * (uz + 1) * (n1 : ℤ) + s1Z n1 - s2Z n1)
  let st1 := (uz + 1) * s1Z n1 - s2Z n1
  let d0 : ℤ := (N : ℤ) - (n1 : ℤ)
  let d1 : ℤ := s1Z N - s1Z n1
  let d2 : ℤ := s2Z N - s2Z n1
  let A : ℤ := 1680 - uz
  let B : ℤ := 1679 + uz
  let c2 := A * d0 - 2 * d1
  let sj2_2 := A * B * d0 + 2 * (A - B) * d1 - 4 * d2
  let st2 := A * d1 - 2 * d2
  (c1 + c2, sj2_1 + sj2_2, st1 + st2)

/-- Exact `O(1)` closed-form row `(2 * sum_w_u, rem_u)` in `ℤ` for `u < 1680`. -/
private def fastRowW77 (u : ℕ) : ℤ × ℤ :=
  let lb : ℤ := (bMax77 u + 1 - u : ℕ)
  let sb : ℤ := ((bMax77 u + 1 - u) * (u + bMax77 u) / 2 : ℕ)
  let qblk : ℤ := ((bMax77 u + 1 - u) / 247 : ℕ)
  let rrem : ℤ := ((bMax77 u + 1 - u) % 247 : ℕ)
  let remUnit : ℤ := qblk * (2 * 247 * 246) + 2 * rrem * (rrem - 1)
  let cf := closedFiberZ u
  let cnt := cf.1
  let sj := cf.2.1 / 2
  let st := cf.2.2
  (2 * (2 * cnt * sb + (10 * sj + 28 * st) * lb), cnt * remUnit)

private def totalWeightRem77 : ℤ × ℤ :=
  (List.range 1680).foldl (fun acc u =>
    let r := fastRowW77 u
    (acc.1 + r.1, acc.2 + r.2)) (0, 0)

private theorem totalWeightRem77_lt :
    totalWeightRem77.1 - totalWeightRem77.2 < 988 * (pr714LayerNeed77 : ℤ) := by
  decide +kernel

/-- Elementary sum of `r` distinct natural numbers is at least `r * (r - 1) / 2`. -/
private theorem sum_ge_tri_of_injOn {α : Type*} (s : Finset α) (f : α → ℕ)
    (hinj : Set.InjOn f (s : Set α)) :
    s.card * (s.card - 1) / 2 ≤ ∑ x ∈ s, f x := by
  classical
  have hbij : ∑ x ∈ s, f x = ∑ y ∈ s.image f, y := by
    rw [Finset.sum_image hinj]
  rw [hbij]
  have hcard : (s.image f).card = s.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  generalize s.image f = T
  induction h : T.card using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · obtain ⟨m, hm, hmax⟩ := T.exists_max_image id (Finset.card_pos.mp (by omega))
      have hm_ge : n ≤ m := by
        have hsub : T ⊆ Finset.range (m + 1) := fun y hy =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax y hy))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_range, h] at hc
        omega
      let T' := T.erase m
      have hcard' : T'.card = n := by rw [Finset.card_erase_of_mem hm, h]; simp
      have hih := ih n (Nat.lt_succ_self n) T' hcard'
      have hsum : ∑ y ∈ T, y = (∑ y ∈ T', y) + m := by
        rw [← Finset.add_sum_erase T (fun y => y) hm, add_comm]
      rw [hsum]
      have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
        rcases n with _ | k
        · simp
        · have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
          simp
      simp only [Nat.add_sub_cancel]
      omega

private theorem sum_range_mul_split (q M : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (q * M), f k =
      ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range M, f (i * M + j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- Exact lower bound on `∑_{k < len} ((4 * (a + k) + 2 * c) % 988)` for any `a, len, c`. -/
private theorem sum_mod988_ge (a len c : ℕ) :
    (len / 247) * (2 * 247 * 246) + 2 * (len % 247) * ((len % 247) - 1) ≤
      ∑ k ∈ Finset.range len, (4 * (a + k) + 2 * c) % 988 := by
  have hsingle (s r : ℕ) (hr : r ≤ 247) :
      2 * r * (r - 1) ≤ ∑ k ∈ Finset.range r, (4 * (s + k) + 2 * c) % 988 := by
    have hpt (k : ℕ) : 4 * ((s + k + c / 2) % 247) ≤ (4 * (s + k) + 2 * c) % 988 := by
      have h1 : 4 * (s + k) + 2 * c = 4 * (s + k + c / 2) + 2 * (c % 2) := by omega
      rw [h1]
      generalize s + k + c / 2 = z
      have hmod2 : c % 2 < 2 := Nat.mod_lt c (by decide)
      omega
    have hsum1 : 4 * ∑ k ∈ Finset.range r, ((s + k + c / 2) % 247) ≤
        ∑ k ∈ Finset.range r, (4 * (s + k) + 2 * c) % 988 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hpt k
    have hinj : Set.InjOn (fun k => (s + k + c / 2) % 247) (Finset.range r : Set ℕ) := by
      intro x hx y hy heq
      have hx' : x < 247 := (Finset.mem_range.mp hx).trans_le hr
      have hy' : y < 247 := (Finset.mem_range.mp hy).trans_le hr
      have h1 : (x + (s + c / 2)) % 247 = (y + (s + c / 2)) % 247 := by
        simpa only [show x + (s + c / 2) = s + x + c / 2 by omega,
          show y + (s + c / 2) = s + y + c / 2 by omega] using heq
      generalize s + c / 2 = shift at h1
      omega
    have htri := sum_ge_tri_of_injOn (Finset.range r) (fun k => (s + k + c / 2) % 247) hinj
    rw [Finset.card_range] at htri
    have h4 : 2 * r * (r - 1) ≤ 4 * (r * (r - 1) / 2) := by
      have heven : 2 ∣ r * (r - 1) := (Nat.even_mul_pred_self r).two_dvd
      obtain ⟨t, ht⟩ := heven
      rw [ht, Nat.mul_div_cancel_left t (by decide : 0 < 2)]
      have hmul : 2 * r * (r - 1) = 2 * (r * (r - 1)) := by ring
      omega
    exact h4.trans ((Nat.mul_le_mul_left 4 htri).trans hsum1)
  have hlen : len = (len / 247) * 247 + (len % 247) := (Nat.div_add_mod' len 247).symm
  have hrlt : len % 247 < 247 := Nat.mod_lt len (by decide)
  have hsplit : ∑ k ∈ Finset.range len, (4 * (a + k) + 2 * c) % 988 =
      (∑ i ∈ Finset.range (len / 247), ∑ j ∈ Finset.range 247, (4 * (a + i * 247 + j) + 2 * c) % 988) +
        ∑ j ∈ Finset.range (len % 247), (4 * (a + (len / 247) * 247 + j) + 2 * c) % 988 := by
    conv_lhs => rw [hlen]
    rw [Finset.sum_range_add]
    apply congrArg₂ (· + ·)
    · rw [sum_range_mul_split]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← add_assoc]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_assoc]
  rw [hsplit]
  have hq_ge : (len / 247) * (2 * 247 * 246) ≤
      ∑ i ∈ Finset.range (len / 247), ∑ j ∈ Finset.range 247, (4 * (a + i * 247 + j) + 2 * c) % 988 := by
    have hconst : (len / 247) * (2 * 247 * (247 - 1)) =
        ∑ _ ∈ Finset.range (len / 247), (2 * 247 * (247 - 1)) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [show (247 - 1 : ℕ) = 246 from rfl] at hconst
    rw [hconst]
    exact Finset.sum_le_sum fun i _ => hsingle (a + i * 247) 247 le_rfl
  exact Nat.add_le_add hq_ge (hsingle (a + (len / 247) * 247) (len % 247) hrlt.le)

/-- Fiber of `jetColumns` indexed by `(u, t, j, b_off)` where `u = m 1 + m 2 + m 3`, `t = m 3`,
    `j = m 1 + 2*m 2 + 3*m 3`, and `b = u + b_off ≤ bMax77 u`. -/
@[irreducible] private noncomputable def fiber3 (u : ℕ) : Finset (ℕ × ℕ) :=
  let hi := min (min 500 u) ((1679 - u) / 2)
  (Finset.range (hi + 1)).biUnion fun t =>
    (Finset.Icc (u + 2 * t) (min 1679 (2 * u + t))).image fun j => (t, j)

@[irreducible] private noncomputable def fullGridN (N : ℕ) : Finset (Σ _ : ℕ, (ℕ × ℕ) × ℕ) :=
  (Finset.range N).sigma fun u => (fiber3 u) ×ˢ (Finset.range (bMax77 u + 1 - u))

private theorem mem_fullGridN_iff {N : ℕ} {x : Σ _ : ℕ, (ℕ × ℕ) × ℕ} :
    x ∈ fullGridN N ↔ x.1 < N ∧ x.2.1 ∈ fiber3 x.1 ∧ x.2.2 < bMax77 x.1 + 1 - x.1 := by
  unfold fullGridN
  rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_range]

private theorem sum_fullGridN {N : ℕ} (f : (Σ _ : ℕ, (ℕ × ℕ) × ℕ) → ℕ) :
    ∑ x ∈ fullGridN N, f x =
      ∑ u ∈ Finset.range N, ∑ p ∈ (fiber3 u) ×ˢ (Finset.range (bMax77 u + 1 - u)), f ⟨u, p⟩ := by
  unfold fullGridN
  rw [Finset.sum_sigma]

private noncomputable def toJetExp77 (x : Σ _ : ℕ, (ℕ × ℕ) × ℕ) : JetExp :=
  let u := x.1
  let t := x.2.1.1
  let j := x.2.1.2
  let k := x.2.2
  let a2 := j - u - 2 * t
  let a1 := u - t - a2
  Finsupp.equivFunOnFinite.symm ![k, a1, a2, t]

private theorem toJetExp77_coords (x : Σ _ : ℕ, (ℕ × ℕ) × ℕ) :
    toJetExp77 x 0 = x.2.2 ∧
    toJetExp77 x 1 = x.1 - x.2.1.1 - (x.2.1.2 - x.1 - 2 * x.2.1.1) ∧
    toJetExp77 x 2 = x.2.1.2 - x.1 - 2 * x.2.1.1 ∧
    toJetExp77 x 3 = x.2.1.1 := ⟨rfl, rfl, rfl, rfl⟩

private theorem mem_fiber3_iff {u t j : ℕ} :
    (t, j) ∈ fiber3 u ↔ t ≤ 500 ∧ t ≤ u ∧ u + 2 * t ≤ j ∧ j ≤ 1679 ∧ j ≤ 2 * u + t := by
  unfold fiber3
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t', ht', j', ⟨hj1, hj2⟩, rfl, rfl⟩
    omega
  · intro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨t, by omega, j, ⟨h3, by omega⟩, rfl, rfl⟩

private theorem toJetExp77_props {x : Σ _ : ℕ, (ℕ × ℕ) × ℕ} (hx : x ∈ fullGridN 1680) :
    toJetExp77 x ∈ jetColumns ∧
    (toJetExp77 x).weight gradeWeight = x.1 + x.2.2 ∧
    (toJetExp77 x).weight oldWeight = x.2.1.2 ∧
    toJetExp77 x 3 = x.2.1.1 := by
  rcases x with ⟨u, ⟨t, j⟩, k⟩
  obtain ⟨hu', hfib, hk'⟩ := mem_fullGridN_iff.mp hx
  dsimp only at hu' hfib hk'
  have ⟨ht500, htu, hjlo, hj1679, hjhi⟩ := mem_fiber3_iff.mp hfib
  have hbmax_ge : u ≤ bMax77 u := by unfold bMax77; omega
  have hle_bmax : u + k ≤ bMax77 u := by omega
  have hcap := (le_bMax77_iff (by omega) (by omega : u ≤ u + k)).mp hle_bmax
  have ⟨c0, c1, c2, c3⟩ := toJetExp77_coords ⟨u, (t, j), k⟩
  dsimp only at c0 c1 c2 c3
  have hgrade : (toJetExp77 ⟨u, (t, j), k⟩).weight gradeWeight = u + k := by
    rw [sumGrade, c0, c1, c2, c3]; omega
  have hold : (toJetExp77 ⟨u, (t, j), k⟩).weight oldWeight = j := by
    rw [sumOld, c1, c2, c3]; omega
  refine ⟨?_, hgrade, hold, c3⟩
  apply ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr
  refine ⟨hgrade.trans_le hcap.1, hold.trans_le hj1679, c3.trans_le ht500, ?_⟩
  rw [hgrade, c1, c2, c3]
  have hu_eq : u - t - (j - u - 2 * t) + (j - u - 2 * t) + t = u := by omega
  rw [hu_eq]
  exact hcap.2

private theorem sum_jetWeight_div988_lt :
    ∑ m ∈ jetColumns, (2 * jetWeight m) / 988 < pr714LayerNeed77 := by
  have hbij : ∑ m ∈ jetColumns, (2 * jetWeight m) / 988 =
      ∑ x ∈ fullGridN 1680, (2 * (2 * (x.1 + x.2.2) + 10 * x.2.1.2 + 28 * x.2.1.1)) / 988 := by
    symm
    refine Finset.sum_bij (fun x _ => toJetExp77 x) (fun x hx => (toJetExp77_props hx).1) ?_ ?_ ?_
    · intro x hx y hy hxy
      obtain ⟨_, hg1, ho1, ht1⟩ := toJetExp77_props hx
      obtain ⟨_, hg2, ho2, ht2⟩ := toJetExp77_props hy
      have h0 : x.2.2 = y.2.2 := by
        have := congrArg (fun m : JetExp => m 0) hxy
        exact (toJetExp77_coords x).1.symm.trans (this.trans (toJetExp77_coords y).1)
      have hg : x.1 + x.2.2 = y.1 + y.2.2 := hg1.symm.trans ((congrArg _ hxy).trans hg2)
      have ho : x.2.1.2 = y.2.1.2 := ho1.symm.trans ((congrArg _ hxy).trans ho2)
      have ht : x.2.1.1 = y.2.1.1 := ht1.symm.trans ((congrArg (fun m : JetExp => m 3) hxy).trans ht2)
      rcases x with ⟨u1, ⟨⟨t1, j1⟩, k1⟩⟩
      rcases y with ⟨u2, ⟨⟨t2, j2⟩, k2⟩⟩
      dsimp only at h0 hg ho ht
      have hu : u1 = u2 := by omega
      subst hu; subst h0; subst ho; subst ht; rfl
    · intro m hm
      have hm' := ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp hm
      let u := m 1 + m 2 + m 3
      let t := m 3
      let j := m.weight oldWeight
      let k := m 0
      have hb_eq : m.weight gradeWeight = u + k := by rw [sumGrade]; dsimp [u, k]; omega
      have hj_eq : j = m 1 + 2 * m 2 + 3 * m 3 := sumOld m
      have hu1679 : u ≤ 1679 := by have := hm'.2.1; omega
      have hmem_fib : (t, j) ∈ fiber3 u := mem_fiber3_iff.mpr ⟨hm'.2.2.1, by omega, by omega, hm'.2.1, by omega⟩
      have hbmax : u + k ≤ bMax77 u := (le_bMax77_iff hu1679 (by omega)).mpr ⟨hb_eq ▸ hm'.1, hb_eq ▸ hm'.2.2.2⟩
      have hmem_grid : (⟨u, ((t, j), k)⟩ : Σ _ : ℕ, (ℕ × ℕ) × ℕ) ∈ fullGridN 1680 := by
        rw [mem_fullGridN_iff]
        dsimp only
        exact ⟨by omega, hmem_fib, by omega⟩
      refine ⟨⟨u, ((t, j), k)⟩, hmem_grid, ?_⟩
      ext i
      fin_cases i
      · rfl
      · change u - t - (j - u - 2 * t) = m 1; dsimp [u, t]; omega
      · change j - u - 2 * t = m 2; dsimp [u, t]; omega
      · rfl
    · intro x hx
      obtain ⟨_, hg, ho, ht⟩ := toJetExp77_props hx
      unfold jetWeight
      rw [hg, ho, ht]
  rw [hbij]
  -- Match `totalWeightRem77` without ever unfolding `List.range 1680`!
  have hfold_gen (N : ℕ) :
      (List.range N).foldl (fun acc u => let r := fastRowW77 u; (acc.1 + r.1, acc.2 + r.2)) (0, 0) =
        (∑ u ∈ Finset.range N, (fastRowW77 u).1, ∑ u ∈ Finset.range N, (fastRowW77 u).2) := by
    have hgen (l : List ℕ) (a b : ℤ) :
        l.foldl (fun acc u => let r := fastRowW77 u; (acc.1 + r.1, acc.2 + r.2)) (a, b) =
          (a + (l.map fun u => (fastRowW77 u).1).sum, b + (l.map fun u => (fastRowW77 u).2).sum) := by
      induction l generalizing a b with
      | nil => simp
      | cons x xs ih => simp [ih, add_assoc]
    rw [hgen, zero_add, zero_add]
    have hlist_sum (g : ℕ → ℤ) : ((List.range N).map g).sum = ∑ u ∈ Finset.range N, g u := by
      induction N with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    exact Prod.ext (hlist_sum fun u => (fastRowW77 u).1) (hlist_sum fun u => (fastRowW77 u).2)
  have hfold : totalWeightRem77 =
      (∑ u ∈ Finset.range 1680, (fastRowW77 u).1, ∑ u ∈ Finset.range 1680, (fastRowW77 u).2) :=
    hfold_gen 1680
  have hrow_le (u : ℕ) (hu : u ∈ Finset.range 1680) :
      (988 * ((∑ p ∈ (fiber3 u) ×ˢ (Finset.range (bMax77 u + 1 - u)),
          (2 * (2 * (u + p.2) + 10 * p.1.2 + 28 * p.1.1)) / 988 : ℕ) : ℤ)) +
        (fastRowW77 u).2 ≤ (fastRowW77 u).1 := by
    have hu1679 : u ≤ 1679 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [Finset.sum_product, Nat.cast_sum, Finset.mul_sum]
    let lb := bMax77 u + 1 - u
    let remUnit := (lb / 247) * (2 * 247 * 246) + 2 * (lb % 247) * ((lb % 247) - 1)
    have hfib_sum (p : ℕ × ℕ) :
        988 * ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) / 988 + remUnit ≤
          ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) := by
      have hdm : ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) =
          988 * (∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) / 988) +
            ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) % 988 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => (Nat.div_add_mod _ 988).symm
      rw [hdm]
      apply Nat.add_le_add_left
      have hmod := sum_mod988_ge u lb (10 * p.2 + 28 * p.1)
      refine hmod.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; ring
    have hstep1 := Finset.sum_le_sum fun p (_ : p ∈ fiber3 u) => hfib_sum p
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hstep1
    have hhi_sum : ∀ f : ℕ × ℕ → ℕ,
        ∑ p ∈ fiber3 u, f p =
          ∑ t ∈ Finset.range (min (min 500 u) ((1679 - u) / 2) + 1),
            ∑ j ∈ Finset.Icc (u + 2 * t) (min 1679 (2 * u + t)), f (t, j) := by
      intro f
      unfold fiber3
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_image]
        intro a _ b _ hab; exact (Prod.mk.inj hab).2
      · intro t1 _ t2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨j2, _, hEq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj hEq).1.symm
    let hi := min (min 500 u) ((1679 - u) / 2)
    let N := hi + 1
    let n1 := if 2 * u ≤ 1679 then min N (1680 - 2 * u) else 0
    have hn1_le : n1 ≤ N := by dsimp [n1]; split_ifs <;> omega
    have hsplit_range (g : ℕ → ℤ) :
        ∑ t ∈ Finset.range N, g t =
          (∑ t ∈ Finset.range n1, g t) + ∑ t ∈ Finset.Ico n1 N, g t := by
      rw [← Finset.sum_range_add_sum_Ico g hn1_le]
    have hIco_s1 : ∑ t ∈ Finset.Ico n1 N, (t : ℤ) = s1Z N - s1Z n1 := by
      have := Finset.sum_range_add_sum_Ico (fun t : ℕ => (t : ℤ)) hn1_le
      rw [← s1Z_eq N, ← s1Z_eq n1] at this; omega
    have hIco_s2 : ∑ t ∈ Finset.Ico n1 N, ((t : ℤ) ^ 2) = s2Z N - s2Z n1 := by
      have := Finset.sum_range_add_sum_Ico (fun t : ℕ => ((t : ℤ) ^ 2)) hn1_le
      rw [← s2Z_eq N, ← s2Z_eq n1] at this; omega
    have hcntZ : ((fiber3 u).card : ℤ) = (closedFiberZ u).1 := by
      have h1 := hhi_sum (fun _ => 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at h1
      rw [h1, Nat.cast_sum]
      change ∑ t ∈ Finset.range N, (((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ)) = _
      rw [hsplit_range]
      have ha : ∑ t ∈ Finset.range n1, (((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ)) =
          ((u : ℤ) + 1) * (n1 : ℤ) - s1Z n1 := by
        have hpt (t : ℕ) (ht : t ∈ Finset.range n1) :
            (((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ)) = ((u : ℤ) + 1) - (t : ℤ) := by
          have hlt := Finset.mem_range.mp ht
          have hcond : 2 * u + t ≤ 1679 ∧ t ≤ u := by
            dsimp [n1, N, hi] at hlt; split_ifs at hlt <;> omega
          omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← s1Z_eq n1]; ring
      have hb : ∑ t ∈ Finset.Ico n1 N, (((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ)) =
          (1680 - (u : ℤ)) * ((N : ℤ) - (n1 : ℤ)) - 2 * (s1Z N - s1Z n1) := by
        have hpt (t : ℕ) (ht : t ∈ Finset.Ico n1 N) :
            (((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ)) = (1680 - (u : ℤ)) - 2 * (t : ℤ) := by
          obtain ⟨h1', h2'⟩ := Finset.mem_Ico.mp ht
          have hcond : 1679 ≤ 2 * u + t ∧ u + 2 * t ≤ 1679 := by
            dsimp [n1, N, hi] at h1' h2'; split_ifs at h1' <;> omega
          omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, ← Finset.mul_sum, hIco_s1]
        have : ((N - n1 : ℕ) : ℤ) = (N : ℤ) - (n1 : ℤ) := by omega
        rw [this]; ring
      rw [ha, hb]; rfl
    have hsjZ : 2 * ((∑ p ∈ fiber3 u, p.2 : ℕ) : ℤ) = (closedFiberZ u).2.1 := by
      rw [hhi_sum, Nat.cast_sum, Finset.mul_sum]
      have hinner (t : ℕ) (ht : t ∈ Finset.range N) :
          2 * ((∑ j ∈ Finset.Icc (u + 2 * t) (min 1679 (2 * u + t)), j : ℕ) : ℤ) =
            ((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ) *
              ((u + 2 * t : ℤ) + (min 1679 (2 * u + t) : ℕ)) := by
        have ht' : t ≤ hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hle : u + 2 * t ≤ min 1679 (2 * u + t) := by dsimp [hi] at ht'; omega
        have hIcc : ∑ j ∈ Finset.Icc (u + 2 * t) (min 1679 (2 * u + t)), j =
            ∑ i ∈ Finset.range (min 1679 (2 * u + t) + 1 - (u + 2 * t)), ((u + 2 * t) + i) := by
          refine Finset.sum_bij (fun j _ => j - (u + 2 * t)) ?_ ?_ ?_ ?_
          · intro j hj; obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1; omega
          · intro i hi'; refine ⟨u + 2 * t + i, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi'; omega⟩, by omega⟩
          · intro j hj; have h1' := (Finset.mem_Icc.mp hj).1; omega
        rw [hIcc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.sum_range_id]
        set m := min 1679 (2 * u + t) + 1 - (u + 2 * t)
        have hev : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
        have h2nat : 2 * (m * (u + 2 * t) + m * (m - 1) / 2) = m * (u + 2 * t + min 1679 (2 * u + t)) := by
          have hm1 : u + 2 * t + (m - 1) = min 1679 (2 * u + t) := by omega
          calc 2 * (m * (u + 2 * t) + m * (m - 1) / 2) = 2 * (m * (u + 2 * t)) + m * (m - 1) := by omega
            _ = m * (2 * (u + 2 * t) + (m - 1)) := by ring
            _ = m * (u + 2 * t + min 1679 (2 * u + t)) := by congr 1; omega
        have h2z : ((2 * (m * (u + 2 * t) + m * (m - 1) / 2) : ℕ) : ℤ) =
            ((m * (u + 2 * t + min 1679 (2 * u + t)) : ℕ) : ℤ) := congrArg Nat.cast h2nat
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h2z
      rw [Finset.sum_congr rfl hinner, hsplit_range]
      have ha : ∑ t ∈ Finset.range n1,
          (((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ) *
            ((u + 2 * t : ℤ) + (min 1679 (2 * u + t) : ℕ))) =
          3 * ((u : ℤ) * ((u : ℤ) + 1) * (n1 : ℤ) + s1Z n1 - s2Z n1) := by
        have hpt (t : ℕ) (ht : t ∈ Finset.range n1) :
            (((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ) *
              ((u + 2 * t : ℤ) + (min 1679 (2 * u + t) : ℕ))) =
            3 * ((u : ℤ) * ((u : ℤ) + 1)) + 3 * (t : ℤ) - 3 * (t : ℤ) ^ 2 := by
          have hlt := Finset.mem_range.mp ht
          have hcond : 2 * u + t ≤ 1679 ∧ t ≤ u := by
            dsimp [n1, N, hi] at hlt; split_ifs at hlt <;> omega
          have hmin : min 1679 (2 * u + t) = 2 * u + t := Nat.min_eq_right hcond.1
          rw [hmin]
          have hsub : ((2 * u + t + 1 - (u + 2 * t) : ℕ) : ℤ) = (u : ℤ) + 1 - (t : ℤ) := by omega
          rw [hsub]; push_cast; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
          ← s1Z_eq n1, ← s2Z_eq n1]; ring
      have hb : ∑ t ∈ Finset.Ico n1 N,
          (((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ) *
            ((u + 2 * t : ℤ) + (min 1679 (2 * u + t) : ℕ))) =
          (1680 - (u : ℤ)) * (1679 + (u : ℤ)) * ((N : ℤ) - (n1 : ℤ)) +
            2 * ((1680 - (u : ℤ)) - (1679 + (u : ℤ))) * (s1Z N - s1Z n1) -
            4 * (s2Z N - s2Z n1) := by
        have hpt (t : ℕ) (ht : t ∈ Finset.Ico n1 N) :
            (((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ) *
              ((u + 2 * t : ℤ) + (min 1679 (2 * u + t) : ℕ))) =
            (1680 - (u : ℤ)) * (1679 + (u : ℤ)) +
              2 * ((1680 - (u : ℤ)) - (1679 + (u : ℤ))) * (t : ℤ) - 4 * (t : ℤ) ^ 2 := by
          obtain ⟨h1', h2'⟩ := Finset.mem_Ico.mp ht
          have hcond : 1679 ≤ 2 * u + t ∧ u + 2 * t ≤ 1679 := by
            dsimp [n1, N, hi] at h1' h2'; split_ifs at h1' <;> omega
          have hmin : min 1679 (2 * u + t) = 1679 := Nat.min_eq_left hcond.1
          rw [hmin]
          have hsub : ((1679 + 1 - (u + 2 * t) : ℕ) : ℤ) = 1680 - (u : ℤ) - 2 * (t : ℤ) := by omega
          rw [hsub]; push_cast; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
          hIco_s1, hIco_s2]
        have : ((N - n1 : ℕ) : ℤ) = (N : ℤ) - (n1 : ℤ) := by omega
        rw [this]; ring
      rw [ha, hb]; rfl
    have hstZ : ((∑ p ∈ fiber3 u, p.1 : ℕ) : ℤ) = (closedFiberZ u).2.2 := by
      rw [hhi_sum, Nat.cast_sum]
      have hinner (t : ℕ) :
          ((∑ _ ∈ Finset.Icc (u + 2 * t) (min 1679 (2 * u + t)), t : ℕ) : ℤ) =
            (t : ℤ) * ((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ) := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; push_cast; rfl
      simp_rw [hinner]
      rw [hsplit_range]
      have ha : ∑ t ∈ Finset.range n1,
          ((t : ℤ) * ((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ)) =
          ((u : ℤ) + 1) * s1Z n1 - s2Z n1 := by
        have hpt (t : ℕ) (ht : t ∈ Finset.range n1) :
            (t : ℤ) * ((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ) =
              ((u : ℤ) + 1) * (t : ℤ) - (t : ℤ) ^ 2 := by
          have hlt := Finset.mem_range.mp ht
          have hcond : 2 * u + t ≤ 1679 ∧ t ≤ u := by
            dsimp [n1, N, hi] at hlt; split_ifs at hlt <;> omega
          have hmin : min 1679 (2 * u + t) = 2 * u + t := Nat.min_eq_right hcond.1
          rw [hmin]
          have hsub : ((2 * u + t + 1 - (u + 2 * t) : ℕ) : ℤ) = (u : ℤ) + 1 - (t : ℤ) := by omega
          rw [hsub]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← s1Z_eq n1, ← s2Z_eq n1]
      have hb : ∑ t ∈ Finset.Ico n1 N,
          ((t : ℤ) * ((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ)) =
          (1680 - (u : ℤ)) * (s1Z N - s1Z n1) - 2 * (s2Z N - s2Z n1) := by
        have hpt (t : ℕ) (ht : t ∈ Finset.Ico n1 N) :
            (t : ℤ) * ((min 1679 (2 * u + t) + 1 - (u + 2 * t) : ℕ) : ℤ) =
              (1680 - (u : ℤ)) * (t : ℤ) - 2 * (t : ℤ) ^ 2 := by
          obtain ⟨h1', h2'⟩ := Finset.mem_Ico.mp ht
          have hcond : 1679 ≤ 2 * u + t ∧ u + 2 * t ≤ 1679 := by
            dsimp [n1, N, hi] at h1' h2'; split_ifs at h1' <;> omega
          have hmin : min 1679 (2 * u + t) = 1679 := Nat.min_eq_left hcond.1
          rw [hmin]
          have hsub : ((1679 + 1 - (u + 2 * t) : ℕ) : ℤ) = 1680 - (u : ℤ) - 2 * (t : ℤ) := by omega
          rw [hsub]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hIco_s1, hIco_s2]
      rw [ha, hb]; rfl
    have hsb_eq : ∑ k ∈ Finset.range lb, (u + k) = lb * (u + bMax77 u) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id]
      have hbmax_ge : u ≤ bMax77 u := by unfold bMax77; omega
      have hev : 2 ∣ lb * (lb - 1) := (Nat.even_mul_pred_self lb).two_dvd
      have hlb_eq : u + (lb - 1) = bMax77 u := by dsimp [lb]; omega
      have h2 : 2 * (lb * u + lb * (lb - 1) / 2) = lb * (u + bMax77 u) := by
        calc 2 * (lb * u + lb * (lb - 1) / 2) = 2 * (lb * u) + lb * (lb - 1) := by omega
          _ = lb * (2 * u + (lb - 1)) := by ring
          _ = lb * (u + bMax77 u) := by congr 1; omega
      omega
    have hrhs_eq :
        ((∑ p ∈ fiber3 u, ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) : ℕ) : ℤ) =
          (fastRowW77 u).1 := by
      have hinner (p : ℕ × ℕ) :
          ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) =
            4 * (lb * (u + bMax77 u) / 2) + 2 * (10 * p.2 + 28 * p.1) * lb := by
        have : ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) =
            4 * (∑ k ∈ Finset.range lb, (u + k)) + ∑ _ ∈ Finset.range lb, (2 * (10 * p.2 + 28 * p.1)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, hsb_eq, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have h2 : ∑ p ∈ fiber3 u, 2 * (10 * p.2 + 28 * p.1) * lb =
          2 * (10 * (∑ p ∈ fiber3 u, p.2) + 28 * (∑ p ∈ fiber3 u, p.1)) * lb := by
        rw [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [h2]
      have hsj_div : (closedFiberZ u).2.1 / 2 = ((∑ p ∈ fiber3 u, p.2 : ℕ) : ℤ) := by
        rw [← hsjZ, Int.mul_ediv_cancel_left _ (by decide)]
      unfold fastRowW77
      dsimp only [lb] at *
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [hcntZ, hstZ, hsj_div]
      ring
    have hrem_eq : (((fiber3 u).card * remUnit : ℕ) : ℤ) = (fastRowW77 u).2 := by
      unfold fastRowW77
      dsimp only [remUnit, lb] at *
      set r := (bMax77 u + 1 - u) % 247
      have hrr : (r : ℤ) * ((r - 1 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
        rcases Nat.eq_zero_or_pos r with h0 | hpos
        · simp [h0]
        · rw [Nat.cast_sub hpos]; simp
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hcntZ]
      congr 1
      have h2r : 2 * (r : ℤ) * ((r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) * ((r : ℤ) - 1) := by
        rw [mul_assoc, hrr, ← mul_assoc]
      rw [h2r]
    have hstep1Z :
        (988 * ∑ p ∈ fiber3 u, ((∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) / 988 : ℕ) : ℤ)) +
          (((fiber3 u).card * remUnit : ℕ) : ℤ) ≤
          ((∑ p ∈ fiber3 u, ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) : ℕ) : ℤ) := by
      have h1z : ((∑ p ∈ fiber3 u, 988 * ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) / 988 +
          (fiber3 u).card * remUnit : ℕ) : ℤ) ≤
          ((∑ p ∈ fiber3 u, ∑ k ∈ Finset.range lb, (2 * (2 * (u + k) + 10 * p.2 + 28 * p.1)) : ℕ) : ℤ) :=
        Nat.cast_le.mpr hstep1
      simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Finset.mul_sum] using h1z
    rw [← hrhs_eq, ← hrem_eq]
    simpa only [Finset.mul_sum] using hstep1Z
  have hle_sum :
      (988 * ((∑ x ∈ fullGridN 1680, (2 * (2 * (x.1 + x.2.2) + 10 * x.2.1.2 + 28 * x.2.1.1)) / 988 : ℕ) : ℤ)) +
        ∑ u ∈ Finset.range 1680, (fastRowW77 u).2 ≤
        ∑ u ∈ Finset.range 1680, (fastRowW77 u).1 := by
    have hsig := sum_fullGridN (N := 1680) (fun x => (2 * (2 * (x.1 + x.2.2) + 10 * x.2.1.2 + 28 * x.2.1.1)) / 988)
    rw [hsig, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hrow_le
  have hlt := totalWeightRem77_lt
  rw [hfold] at hlt
  have hfinal_z :
      ((∑ x ∈ fullGridN 1680, (2 * (2 * (x.1 + x.2.2) + 10 * x.2.1.2 + 28 * x.2.1.1)) / 988 : ℕ) : ℤ) <
        (pr714LayerNeed77 : ℤ) := by omega
  exact_mod_cast hfinal_z

/-- Consequence for `Q^2 ∈ I^{(2l)} ⊆ I^l`: summing monomials of weight `≥ max 988 ((l * 988 + 1) / 2)`
    over all layers `l = 1..80` is strictly below `pr714LayerNeed77 = 18,021,865,398,957`! -/
theorem sum_ge_jetWeight_988_lt :
    ∑ l ∈ Finset.Icc 1 80,
      (jetColumns.filter fun m => max 988 ((l * 988 + 1) / 2) ≤ jetWeight m).card <
      pr714LayerNeed77 := by
  have hle :
      ∑ l ∈ Finset.Icc 1 80,
        (jetColumns.filter fun m => max 988 ((l * 988 + 1) / 2) ≤ jetWeight m).card ≤
      ∑ m ∈ jetColumns, (2 * jetWeight m) / 988 := by
    trans ∑ l ∈ Finset.Icc 1 80, ∑ m ∈ jetColumns,
        if max 988 ((l * 988 + 1) / 2) ≤ jetWeight m then (1 : ℕ) else 0
    · apply le_of_eq
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.card_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.card_filter]
      have hsub : (Finset.Icc 1 80).filter (fun l => max 988 ((l * 988 + 1) / 2) ≤ jetWeight m) ⊆
          Finset.Icc 1 ((2 * jetWeight m) / 988) := by
        intro l hl
        obtain ⟨hlI, hcond⟩ := Finset.mem_filter.mp hl
        obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hlI
        refine Finset.mem_Icc.mpr ⟨hl1, ?_⟩
        have h2 : (l * 988 + 1) / 2 ≤ jetWeight m := (le_max_right _ _).trans hcond
        have h3 : l * 988 ≤ 2 * jetWeight m := by omega
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 988)).mpr h3
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  exact hle.trans_lt sum_jetWeight_div988_lt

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

/-- Kunz's Frobenius flatness for finite intersections in `MvPolynomial (Fin n) k` (arbitrary field `k`
    of char `p`, perfect or imperfect): `(⋂_{i ∈ S} I i)^{[p^e]} = ⋂_{i ∈ S} (I i)^{[p^e]}`. -/
theorem frobeniusIdeal_iInf {n : ℕ} {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    {ι : Type*} (S : Finset ι) (I : ι → Ideal (MvPolynomial (Fin n) k)) :
    frobeniusIdeal (⨅ i ∈ S, I i) (p ^ e) = ⨅ i ∈ S, frobeniusIdeal (I i) (p ^ e) := by
  let b := Module.Basis.ofVectorSpace k (Koala6978.Jet4.AlgGeo.FrobSpace k p e)
  ext f
  simp only [Ideal.mem_iInf]
  constructor
  · intro hf i hi
    apply mem_frobeniusIdeal_of_forall_frobCoord_mem p e b
    intro j a
    have hmem := frobCoord_mem_of_mem_frobeniusIdeal p e b j a _ hf
    exact (Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp hmem) i)) hi
  · intro hf
    apply mem_frobeniusIdeal_of_forall_frobCoord_mem p e b
    intro j a
    simp only [Ideal.mem_iInf]
    intro i hi
    exact frobCoord_mem_of_mem_frobeniusIdeal p e b j a _ (hf i hi)

/-- Local symbolic power `P^{(h * p^e)} ⊆ P^[p^e]` whenever `m_P` is generated by `d ≤ h` elements. -/
theorem mem_frobeniusIdeal_of_span_le {n : ℕ} {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    {P : Ideal (MvPolynomial (Fin n) k)} [P.IsPrime] {h d : ℕ} (hd : d ≤ h) (hh : 1 ≤ h)
    {x : Fin d → Localization.AtPrime P}
    (hx : IsLocalRing.maximalIdeal (Localization.AtPrime P) = Ideal.span (Set.range x))
    {f : MvPolynomial (Fin n) k}
    (hf : algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) f ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ (h * p ^ e)) :
    f ∈ frobeniusIdeal P (p ^ e) := by
  have hq : 1 ≤ p ^ e := Nat.one_le_pow e p (Fact.out : p.Prime).pos
  have hle := pow_le_frobeniusIdeal_of_span_fin hd hh hq hx.symm
  have hf_frob : algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) f ∈
      frobeniusIdeal (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (p ^ e) := hle hf
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)] at hf_frob
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P)
      (le_nonZeroDivisors_of_noZeroDivisors fun h0 =>
        (Ideal.mem_primeCompl_iff.mp h0) P.zero_mem)
  have _ : CharP (MvPolynomial (Fin n) k) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (R := k) (σ := Fin n)) p
  have _ : CharP (Localization.AtPrime P) p :=
    charP_of_injective_algebraMap hinj p
  rw [frobeniusIdeal_map_eq_of_charP p (algebraMap _ (Localization.AtPrime P)) P e] at hf_frob
  rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl] at hf_frob
  obtain ⟨⟨⟨g, hg⟩, s⟩, hsg⟩ := hf_frob
  have heq : (s : MvPolynomial (Fin n) k) * f = g := by
    apply hinj; rw [map_mul]; simpa [mul_comm] using hsg
  exact frobeniusIdeal_isPrimary p e s.2 (heq.symm ▸ hg)

/-- **Finite-intersection Hochster–Huneke (`I^{(h r)} ⊆ I^r`)** over any field `k` of char `p`:
    if every `m_{P i}` (`i ∈ S`) is generated by `≤ h` elements (`1 ≤ h`), and `f` lies in
    `(m_{P i})^{h * r}` for all `i ∈ S`, then `f ∈ (⋂_{i ∈ S} P i) ^ r`. -/
theorem symbolic_power_iInf_subset_power_of_span {n : ℕ} {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    {ι : Type*} (S : Finset ι) (P : ι → Ideal (MvPolynomial (Fin n) k))
    [∀ i, (P i).IsPrime] {h r : ℕ} (hh : 1 ≤ h)
    (hgen : ∀ i ∈ S, ∃ (d : ℕ) (_ : d ≤ h) (x : Fin d → Localization.AtPrime (P i)),
      IsLocalRing.maximalIdeal (Localization.AtPrime (P i)) = Ideal.span (Set.range x))
    {f : MvPolynomial (Fin n) k}
    (hf : ∀ i ∈ S, algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime (P i)) f ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (P i)) ^ (h * r)) :
    f ∈ (⨅ i ∈ S, P i) ^ r := by
  by_cases hr0 : r = 0
  · subst hr0; simp [Ideal.one_eq_top]
  by_cases hf0 : f = 0
  · subst hf0; exact Ideal.zero_mem _
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let e : ℕ := (f ^ r).totalDegree + 1
  have hdeg_lt : (f ^ r).totalDegree < p ^ e := by
    have hlt : e < p ^ e := Nat.lt_pow_self (by omega : 1 < p)
    omega
  let q := p ^ e
  let a : ℕ := (q + r - 1) / r
  have ha_ge : q ≤ a * r := by
    have hmod : r * a + (q + r - 1) % r = q + r - 1 := Nat.div_add_mod (q + r - 1) r
    have hrem : (q + r - 1) % r < r := Nat.mod_lt _ hrpos
    rw [mul_comm] at hmod
    omega
  have ha_le : a * r ≤ q + r := by
    have h1 : a * r ≤ q + r - 1 := Nat.div_mul_le_self (q + r - 1) r
    omega
  let I : Ideal (MvPolynomial (Fin n) k) := ⨅ i ∈ S, P i
  have hfa_frob : f ^ a ∈ frobeniusIdeal I q := by
    dsimp only [I]
    rw [frobeniusIdeal_iInf p e S P]
    simp only [Ideal.mem_iInf]
    intro i hi
    obtain ⟨d, hd, x, hx⟩ := hgen i hi
    have hfa_loc : algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime (P i)) (f ^ a) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (P i)) ^ (h * q) := by
      rw [map_pow]
      have hpow := Ideal.pow_mem_pow (hf i hi) a
      rw [← pow_mul] at hpow
      have hexp : h * q ≤ h * r * a := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left h (by rw [mul_comm]; exact ha_ge)
      exact Ideal.pow_le_pow_right hexp hpow
    exact mem_frobeniusIdeal_of_span_le p e hd hh hx hfa_loc
  have hfar : f ^ (a * r) ∈ frobeniusIdeal (I ^ r) q := by
    have hpow := Ideal.pow_mem_pow hfa_frob r
    rw [← pow_mul] at hpow
    exact frobeniusIdeal_pow_le I q r hpow
  have hfrfq : f ^ r * f ^ q ∈ frobeniusIdeal (I ^ r) q := by
    have hmul := Ideal.mul_mem_left _ (f ^ (q + r - a * r)) hfar
    have hexp : q + r - a * r + a * r = r + q := by omega
    rw [← pow_add, hexp, pow_add] at hmul
    exact hmul
  exact mem_of_mul_pow_mem_frobeniusIdeal p e (pow_ne_zero r hf0) hdeg_lt hfrfq

/-- Variable weights `![2, 12, 22, 60]` on `Fin 4` matching `2*b + 10*j + 28*t`. -/
def wt4 : Fin 4 → ℕ := ![2, 12, 22, 60]

/-- Variable weights `![2, 12, 22, 60, 1]` on `Fin 5` (`X 4` is the homogenizing variable `t`). -/
def wt5 : Fin 5 → ℕ := ![2, 12, 22, 60, 1]

def wDegExp4 (m : Fin 4 →₀ ℕ) : ℕ := m.sum fun i c => wt4 i * c

def wDegExp5 (m : Fin 5 →₀ ℕ) : ℕ := m.sum fun i c => wt5 i * c

theorem wDegExp4_eq_jetWeight (m : Fin 4 →₀ ℕ) : wDegExp4 m = jetWeight m := by
  rw [jetWeight_eq_coords]
  unfold wDegExp4
  rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _)]
  simp [Fin.sum_univ_four, wt4]

theorem two_dvd_wDegExp4 (m : Fin 4 →₀ ℕ) : 2 ∣ wDegExp4 m := by
  rw [wDegExp4_eq_jetWeight, jetWeight_eq_coords]
  exact ⟨m 0 + 6 * m 1 + 11 * m 2 + 30 * m 3, by omega⟩

def wDeg4 {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) : ℕ :=
  f.support.sup wDegExp4

theorem two_dvd_wDeg4 {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) :
    2 ∣ wDeg4 f := by
  unfold wDeg4
  by_cases hne : f.support.Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support wDegExp4 hne
    have heq : f.support.sup wDegExp4 = wDegExp4 m :=
      le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
    rw [heq]; exact two_dvd_wDegExp4 m
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; exact dvd_zero 2

def wDeg5 {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 5) k) : ℕ :=
  f.support.sup wDegExp5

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

/-- Weighted homogenization of `f ∈ k[y₀, y₁, y₂, y₃]` to a `wt5`-homogeneous polynomial of degree
    `wDeg4 f` in `k[y₀, y₁, y₂, y₃, t]`. -/
def wHomog {k : Type*} [CommRing k] (f : MvPolynomial (Fin 4) k) :
    MvPolynomial (Fin 5) k :=
  ∑ m ∈ f.support,
    MvPolynomial.monomial
      (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m))
      (f.coeff m)

private theorem wHomogMap_monomial {k : Type*} [CommRing k] (m : Fin 5 →₀ ℕ) (c : k) :
    wHomogMap k (MvPolynomial.monomial m c) =
      Polynomial.C (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) c) * Polynomial.X ^ wDegExp5 m := by
  have hprod : (MvPolynomial.monomial m c : MvPolynomial (Fin 5) k) =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3 * MvPolynomial.X 4 ^ m 4) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_five, mul_assoc]
  rw [hprod]
  have hx0 : wHomogMap k (MvPolynomial.X (0 : Fin 5)) = Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 2 := by
    simp [wHomogMap]
  have hx1 : wHomogMap k (MvPolynomial.X (1 : Fin 5)) = Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 12 := by
    simp [wHomogMap]
  have hx2 : wHomogMap k (MvPolynomial.X (2 : Fin 5)) = Polynomial.C (MvPolynomial.X 2) * Polynomial.X ^ 22 := by
    simp [wHomogMap]
  have hx3 : wHomogMap k (MvPolynomial.X (3 : Fin 5)) = Polynomial.C (MvPolynomial.X 3) * Polynomial.X ^ 60 := by
    simp [wHomogMap]
  have hx4 : wHomogMap k (MvPolynomial.X (4 : Fin 5)) = Polynomial.X := by
    simp [wHomogMap]
  have hC : wHomogMap k (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simp [wHomogMap]
  simp only [map_mul, map_pow, hC, hx0, hx1, hx2, hx3, hx4, mul_pow, ← pow_mul]
  have h4 : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) c :
      MvPolynomial (Fin 4) k) =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_four, mul_assoc]
  rw [h4]
  simp only [map_mul, map_pow]
  have hw : wDegExp5 m = 2 * m 0 + 12 * m 1 + 22 * m 2 + 60 * m 3 + m 4 := by
    unfold wDegExp5
    rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _)]
    simp [Fin.sum_univ_five, wt5]
  rw [hw]
  simp only [pow_add, pow_mul]
  ring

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

theorem wHomogMap_wHomog {k : Type*} [CommRing k] (f : MvPolynomial (Fin 4) k) :
    wHomogMap k (wHomog f) = Polynomial.C f * Polynomial.X ^ wDeg4 f := by
  unfold wHomog
  rw [map_sum]
  have hterm (m : Fin 4 →₀ ℕ) (hm : m ∈ f.support) :
      wHomogMap k (MvPolynomial.monomial
        (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m))
        (f.coeff m)) =
      Polynomial.C (MvPolynomial.monomial m (f.coeff m)) * Polynomial.X ^ wDeg4 f := by
    rw [wHomogMap_monomial]
    have hle : wDegExp4 m ≤ wDeg4 f := Finset.le_sup hm
    have h0 : m.mapDomain Fin.castSucc (0 : Fin 5) = m 0 := mapDomain_castSucc_apply m 0
    have h1 : m.mapDomain Fin.castSucc (1 : Fin 5) = m 1 := mapDomain_castSucc_apply m 1
    have h2 : m.mapDomain Fin.castSucc (2 : Fin 5) = m 2 := mapDomain_castSucc_apply m 2
    have h3 : m.mapDomain Fin.castSucc (3 : Fin 5) = m 3 := mapDomain_castSucc_apply m 3
    have h4 : m.mapDomain Fin.castSucc (4 : Fin 5) = 0 := mapDomain_castSucc_last m
    have heq4 : Finsupp.equivFunOnFinite.symm
        ![(m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) 0,
          (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) 1,
          (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) 2,
          (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) 3] = m := by
      ext i
      fin_cases i
      · change (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) 0 = m 0
        simp [h0, Finsupp.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 0)]
      · change (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) 1 = m 1
        simp [h1, Finsupp.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 1)]
      · change (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) 2 = m 2
        simp [h2, Finsupp.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 2)]
      · change (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) 3 = m 3
        simp [h3, Finsupp.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 3)]
    have hw5 : wDegExp5 (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) =
        wDeg4 f := by
      have hw4_eq : wDegExp4 m = 2 * m 0 + 12 * m 1 + 22 * m 2 + 60 * m 3 := by
        unfold wDegExp4; rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _)]
        simp [Fin.sum_univ_four, wt4]
      have hw5_eq : wDegExp5 (m.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 f - wDegExp4 m)) =
          2 * m 0 + 12 * m 1 + 22 * m 2 + 60 * m 3 + (wDeg4 f - wDegExp4 m) := by
        unfold wDegExp5; rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _)]
        rw [Fin.sum_univ_five]
        simp [wt5, Finsupp.add_apply, h0, h1, h2, h3, h4]
      omega
    rw [heq4, hw5]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, MvPolynomial.support_sum_monomial_coeff]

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

theorem X4_not_mem_wHomogIdeal {k : Type*} [CommRing k] {P : Ideal (MvPolynomial (Fin 4) k)}
    (hP : P.IsPrime) : (MvPolynomial.X (4 : Fin 5) : MvPolynomial (Fin 5) k) ∉ wHomogIdeal P := by
  rw [mem_wHomogIdeal_iff]
  intro h
  have h1 := h 1
  have hx : wHomogMap k (MvPolynomial.X (4 : Fin 5)) = Polynomial.X := by
    simp [wHomogMap]
  rw [hx, Polynomial.coeff_X_one] at h1
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)

/-- Every `d`-th coefficient of `wHomogMap k F` has `wDeg4 ≤ d`. -/
theorem wDeg4_coeff_wHomogMap_le {k : Type*} [CommRing k] (F : MvPolynomial (Fin 5) k) (d : ℕ) :
    wDeg4 ((wHomogMap k F).coeff d) ≤ d := by
  classical
  have hsum : wHomogMap k F =
      ∑ m ∈ F.support, Polynomial.C (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) (F.coeff m)) *
        Polynomial.X ^ wDegExp5 m := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff F]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => wHomogMap_monomial m (F.coeff m)
  rw [hsum]
  have hcoeff : (∑ m ∈ F.support, Polynomial.C (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) (F.coeff m)) *
      Polynomial.X ^ wDegExp5 m).coeff d =
      ∑ m ∈ F.support, (Polynomial.C (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) (F.coeff m)) *
        Polynomial.X ^ wDegExp5 m).coeff d :=
    map_sum (Polynomial.lcoeff (MvPolynomial (Fin 4) k) d) _ _
  rw [hcoeff]
  unfold wDeg4
  apply Finset.sup_le
  intro n hn
  have hex : ∃ m ∈ F.support, n ∈ ((Polynomial.C (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) (F.coeff m)) *
      Polynomial.X ^ wDegExp5 m).coeff d).support := by
    by_contra! hall
    have hz : (∑ m ∈ F.support, (Polynomial.C (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) (F.coeff m)) *
        Polynomial.X ^ wDegExp5 m).coeff d).coeff n = 0 := by
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun m hm => MvPolynomial.notMem_support_iff.mp (hall m hm)
    exact (MvPolynomial.mem_support_iff.mp hn) hz
  obtain ⟨m, _, hnm⟩ := hex
  rw [Polynomial.coeff_C_mul_X_pow] at hnm
  split_ifs at hnm with hdeq
  · have hns := MvPolynomial.support_monomial_subset hnm
    rw [Finset.mem_singleton] at hns
    subst hns
    have hle : wDegExp4 (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) ≤ wDegExp5 m := by
      unfold wDegExp4 wDegExp5
      rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _),
          Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _)]
      simp [Fin.sum_univ_four, Fin.sum_univ_five, wt4, wt5]
    omega
  · simp at hnm

/-- If every nonzero `h ∈ I` has `W ≤ wDeg4 h`, then every coefficient of `wHomogMap k H`
    for `H ∈ (⋂_i wHomogIdeal (P i)) ^ m` vanishes below degree `m * W`! -/
theorem coeff_wHomogMap_eq_zero_of_mem_pow {k : Type*} [CommRing k]
    {ι : Type*} (S : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k)) {W : ℕ}
    (hmin : ∀ h : MvPolynomial (Fin 4) k, h ≠ 0 → h ∈ (⨅ i ∈ S, P i) → W ≤ wDeg4 h)
    {m : ℕ} {H : MvPolynomial (Fin 5) k}
    (hH : H ∈ (⨅ i ∈ S, wHomogIdeal (P i)) ^ m) :
    ∀ d < m * W, (wHomogMap k H).coeff d = 0 := by
  induction m generalizing H with
  | zero => intro d hd; omega
  | succ m ih =>
    rw [pow_succ] at hH
    refine Submodule.mul_induction_on hH ?_ ?_
    · intro a ha b hb d hd
      rw [map_mul, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 < m * W
      · rw [ih ha ij.1 h1, zero_mul]
      · have hmW : (m + 1) * W = m * W + W := by ring
        have h2 : ij.2 < W := by omega
        have hb_mem : (wHomogMap k b).coeff ij.2 ∈ ⨅ i ∈ S, P i := by
          simp only [Ideal.mem_iInf] at hb ⊢
          intro i hi
          exact (mem_wHomogIdeal_iff.mp (hb i hi)) ij.2
        have hzero : (wHomogMap k b).coeff ij.2 = 0 := by
          by_contra hne
          have hge := hmin _ hne hb_mem
          have hle := wDeg4_coeff_wHomogMap_le b ij.2
          omega
        rw [hzero, mul_zero]
    · intro x y hx hy d hd
      rw [map_add, Polynomial.coeff_add, hx d hd, hy d hd, add_zero]

/-- **Injectivity of `wHomogMap k`:** recovering `F` from `wHomogMap k F` (1-line via `wDegExp5`). -/
theorem wHomogMap_injective (k : Type*) [CommRing k] : Function.Injective (wHomogMap k) := by
  intro F G hFG
  have hsub : wHomogMap k (F - G) = 0 := by rw [map_sub, hFG, sub_self]
  suffices h0 : F - G = 0 from sub_eq_zero.mp h0
  by_contra hne
  let H := F - G
  have hsup : H.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨m, hm⟩ := hsup
  have hsum : wHomogMap k H =
      ∑ n ∈ H.support, Polynomial.C (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![n 0, n 1, n 2, n 3]) (H.coeff n)) *
        Polynomial.X ^ wDegExp5 n := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff H]
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => wHomogMap_monomial n (H.coeff n)
  have hcoef : ((wHomogMap k H).coeff (wDegExp5 m)).coeff
      (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) = H.coeff m := by
    rw [hsum]
    have hlc : (∑ n ∈ H.support, Polynomial.C (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![n 0, n 1, n 2, n 3]) (H.coeff n)) *
        Polynomial.X ^ wDegExp5 n).coeff (wDegExp5 m) =
        ∑ n ∈ H.support, (Polynomial.C (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm ![n 0, n 1, n 2, n 3]) (H.coeff n)) *
          Polynomial.X ^ wDegExp5 n).coeff (wDegExp5 m) :=
      map_sum (Polynomial.lcoeff _ (wDegExp5 m)) _ _
    rw [hlc, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro n _ hnm
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hdeg
      · rw [MvPolynomial.coeff_monomial]
        split_ifs with h4
        · exfalso; apply hnm
          have h0 : n 0 = m 0 := congrArg (fun e : Fin 4 →₀ ℕ => e 0) h4
          have h1 : n 1 = m 1 := congrArg (fun e : Fin 4 →₀ ℕ => e 1) h4
          have h2 : n 2 = m 2 := congrArg (fun e : Fin 4 →₀ ℕ => e 2) h4
          have h3 : n 3 = m 3 := congrArg (fun e : Fin 4 →₀ ℕ => e 3) h4
          have hw : ∀ e : Fin 5 →₀ ℕ, wDegExp5 e = 2 * e 0 + 12 * e 1 + 22 * e 2 + 60 * e 3 + e 4 := by
            intro e; unfold wDegExp5; rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _)]
            simp [Fin.sum_univ_five, wt5]
          have h4' : n 4 = m 4 := by rw [hw n, hw m] at hdeg; omega
          ext i; fin_cases i <;> assumption
        · rfl
      · simp
    · intro hnot; exact (hnot hm).elim
  have hz : H.coeff m = 0 := by rw [← hcoef, hsub]; simp
  exact (MvPolynomial.mem_support_iff.mp hm) hz

/-- **Local generator lift (`≤ h` generators of `m_P` ⇒ `≤ h` generators of `m_{wHomogIdeal P}`):**
    Completely avoids needing `Polynomial.height_map_C`! -/
theorem exists_generators_maximalIdeal_wHomogIdeal {k : Type*} [Field k]
    (P : Ideal (MvPolynomial (Fin 4) k)) [hP : P.IsPrime] {h : ℕ} (hht : P.height ≤ h) :
    ∃ (d : ℕ) (_ : d ≤ h) (x : Fin d → Localization.AtPrime (wHomogIdeal P)),
      IsLocalRing.maximalIdeal (Localization.AtPrime (wHomogIdeal P)) = Ideal.span (Set.range x) := by
  classical
  let R4 := MvPolynomial (Fin 4) k
  let R5 := MvPolynomial (Fin 5) k
  let Ph := wHomogIdeal P
  let Lh := Localization.AtPrime Ph
  obtain ⟨d, hd, y, hy⟩ := exists_generators_maximalIdeal_of_height_le P hht
  -- Clear denominators of each generator `y i` in `Localization.AtPrime P` to get `g i ∈ P`!
  have hgen4 : ∀ i : Fin d, ∃ g : R4, g ∈ P ∧
      ∃ u : (Localization.AtPrime P)ˣ, algebraMap R4 (Localization.AtPrime P) g = (u : Localization.AtPrime P) * y i := by
    intro i
    obtain ⟨⟨g, s⟩, hgs⟩ := IsLocalization.surj P.primeCompl (y i)
    have hs_unit : IsUnit (algebraMap R4 (Localization.AtPrime P) s.1) :=
      IsLocalization.map_units (Localization.AtPrime P) s
    have hg_mem : g ∈ P := by
      have hy_max : y i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
        rw [← hy]; exact Ideal.subset_span ⟨i, rfl⟩
      have h1 : y i * algebraMap R4 (Localization.AtPrime P) s.1 ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime P) := Ideal.mul_mem_right _ _ hy_max
      rw [hgs] at h1
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P g).mp h1
    refine ⟨g, hg_mem, hs_unit.unit, ?_⟩
    rw [← hgs, mul_comm]; rfl
  choose g hgP hu hgy using hgen4
  -- Show `m_{Ph}` is generated by `x i := algebraMap R5 Lh (wHomog (g i))`!
  let x : Fin d → Lh := fun i => algebraMap R5 Lh (wHomog (g i))
  refine ⟨d, hd, x, le_antisymm ?_ ?_⟩
  · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Ph), Ideal.map_le_iff_le_comap]
    intro F hF
    -- Express `F` via its `wt5`-homogeneous components `c_e := (wHomogMap k F).coeff e ∈ P`!
    -- For each `e ∈ (wHomogMap k F).support`: `c_e ∈ P ⇒ algebraMap c_e ∈ span (g i)` in `R4_P`,
    -- so `∃ s_e ∉ P, s_e * c_e ∈ Ideal.span (Set.range g)` in `R4`!
    have hcomp (e : ℕ) (he : e ∈ (wHomogMap k F).support) :
        ∃ s : R4, s ∉ P ∧ ∃ a : Fin d → R4, s * (wHomogMap k F).coeff e = ∑ i : Fin d, a i * g i := by
      have hcP : (wHomogMap k F).coeff e ∈ P := (mem_wHomogIdeal_iff.mp hF) e
      have hc_max : algebraMap R4 (Localization.AtPrime P) ((wHomogMap k F).coeff e) ∈
          Ideal.span (Set.range (fun i => algebraMap R4 (Localization.AtPrime P) (g i))) := by
        have h1 : algebraMap R4 (Localization.AtPrime P) ((wHomogMap k F).coeff e) ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P _).mpr hcP
        rw [← hy] at h1
        have hle : Ideal.span (Set.range y) ≤
            Ideal.span (Set.range (fun i => algebraMap R4 (Localization.AtPrime P) (g i))) := by
          rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          have : y i = ((hu i)⁻¹ : (Localization.AtPrime P)ˣ) *
              algebraMap R4 (Localization.AtPrime P) (g i) := by
            rw [hgy i, ← mul_assoc, Units.inv_mul, one_mul]
          rw [this]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        exact hle h1
      rw [Ideal.mem_span_range_iff_exists_fun] at hc_max
      obtain ⟨c, hc⟩ := hc_max
      have hfrac : ∀ i : Fin d, ∃ (n : R4) (s : P.primeCompl),
          c i * algebraMap R4 (Localization.AtPrime P) s.1 = algebraMap R4 (Localization.AtPrime P) n := by
        intro i
        obtain ⟨⟨n, s⟩, hns⟩ := IsLocalization.surj P.primeCompl (c i)
        exact ⟨n, s, hns⟩
      choose num den hden using hfrac
      let Sprod : P.primeCompl := ∏ i : Fin d, den i
      have hclear : algebraMap R4 (Localization.AtPrime P) ((Sprod : R4) * (wHomogMap k F).coeff e) =
          algebraMap R4 (Localization.AtPrime P)
            (∑ i : Fin d, ((∏ j ∈ Finset.univ.erase i, (den j : R4)) * num i) * g i) := by
        rw [map_mul, ← hc, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hS : (Sprod : R4) = (∏ j ∈ Finset.univ.erase i, (den j : R4)) * (den i : R4) := by
          have hcoe : (Sprod : R4) = ∏ j : Fin d, (den j : R4) := by
            simp [Sprod]
          rw [hcoe, ← Finset.mul_prod_erase Finset.univ (fun j => (den j : R4)) (Finset.mem_univ i), mul_comm]
        rw [hS, map_mul, map_mul, map_mul]
        calc algebraMap R4 (Localization.AtPrime P) (∏ j ∈ Finset.univ.erase i, (den j : R4)) *
              algebraMap R4 (Localization.AtPrime P) (den i : R4) *
              (c i * algebraMap R4 (Localization.AtPrime P) (g i))
            = algebraMap R4 (Localization.AtPrime P) (∏ j ∈ Finset.univ.erase i, (den j : R4)) *
              (c i * algebraMap R4 (Localization.AtPrime P) (den i : R4)) *
              algebraMap R4 (Localization.AtPrime P) (g i) := by ring
          _ = _ := by rw [hden i]
      have hinj4 : Function.Injective (algebraMap R4 (Localization.AtPrime P)) :=
        IsLocalization.injective (Localization.AtPrime P)
          (le_nonZeroDivisors_of_noZeroDivisors fun h0 => (Ideal.mem_primeCompl_iff.mp h0) P.zero_mem)
      exact ⟨Sprod.1, Sprod.2, fun i => (∏ j ∈ Finset.univ.erase i, (den j : R4)) * num i,
        hinj4 hclear⟩
    -- Lift each homogeneous component `e` to `R5` using `wHomogMap_injective`!
    -- Wait: let `t := X 4 ∉ Ph`. For each `e ∈ supp`, `wHomogMap (wHomog (c_e) * t^(e - wDeg4 c_e)) = C c_e * T^e`!
    -- So `F = ∑_{e ∈ supp} wHomog (c_e) * t^(e - wDeg4 c_e)` (by `wHomogMap_injective`)!
    let t : R5 := MvPolynomial.X (4 : Fin 5)
    have ht_not : t ∉ Ph := X4_not_mem_wHomogIdeal hP
    have hF_decomp : F = ∑ e ∈ (wHomogMap k F).support,
        wHomog ((wHomogMap k F).coeff e) * t ^ (e - wDeg4 ((wHomogMap k F).coeff e)) := by
      apply wHomogMap_injective k
      rw [map_sum]
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (wHomogMap k F)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hle : wDeg4 ((wHomogMap k F).coeff e) ≤ e := wDeg4_coeff_wHomogMap_le F e
      have hxt : wHomogMap k t = Polynomial.X := by simp [t, wHomogMap]
      rw [map_mul, wHomogMap_wHomog, map_pow, hxt, mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
    change algebraMap R5 Lh F ∈ Ideal.span (Set.range x)
    rw [hF_decomp, map_sum]
    refine Ideal.sum_mem _ fun e he => ?_
    obtain ⟨s, hsP, a, ha⟩ := hcomp e he
    have hws_not : wHomog s ∉ Ph := by
      rw [mem_wHomogIdeal_iff, wHomogMap_wHomog]
      intro h; have hd0 := h (wDeg4 s)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hd0
      exact hsP hd0
    -- Multiply `wHomog (c_e)` by `wHomog s * t^N` to clear homogeneous powers of `t`!
    let ce := (wHomogMap k F).coeff e
    let M : ℕ := max (wDeg4 s + wDeg4 ce) (Finset.univ.sup fun i : Fin d => wDeg4 (a i) + wDeg4 (g i))
    have hR5_eq : wHomog s * wHomog ce * t ^ (M - (wDeg4 s + wDeg4 ce)) =
        ∑ i : Fin d, (wHomog (a i) * t ^ (M - (wDeg4 (a i) + wDeg4 (g i)))) * wHomog (g i) := by
      apply wHomogMap_injective k
      have hxt : wHomogMap k t = Polynomial.X := by simp [t, wHomogMap]
      have hM1 : wDeg4 s + wDeg4 ce ≤ M := le_max_left _ _
      rw [map_mul, map_mul, wHomogMap_wHomog, wHomogMap_wHomog, map_pow, hxt]
      rw [map_sum]
      have hL : Polynomial.C s * Polynomial.X ^ wDeg4 s *
          (Polynomial.C ce * Polynomial.X ^ wDeg4 ce) *
          Polynomial.X ^ (M - (wDeg4 s + wDeg4 ce)) =
          Polynomial.C (s * ce) * Polynomial.X ^ M := by
        rw [map_mul]
        calc _ = Polynomial.C s * Polynomial.C ce *
              (Polynomial.X ^ wDeg4 s * Polynomial.X ^ wDeg4 ce *
                Polynomial.X ^ (M - (wDeg4 s + wDeg4 ce))) := by ring
          _ = Polynomial.C s * Polynomial.C ce * Polynomial.X ^ M := by
              rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hM1]
      rw [hL, ha, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hMi : wDeg4 (a i) + wDeg4 (g i) ≤ M :=
        (Finset.le_sup (f := fun j : Fin d => wDeg4 (a j) + wDeg4 (g j)) (Finset.mem_univ i)).trans
          (le_max_right _ _)
      simp only [map_mul, map_pow, wHomogMap_wHomog, hxt]
      calc Polynomial.C (a i) * Polynomial.C (g i) * Polynomial.X ^ M
          = Polynomial.C (a i) * Polynomial.C (g i) *
              (Polynomial.X ^ wDeg4 (a i) * Polynomial.X ^ wDeg4 (g i) *
                Polynomial.X ^ (M - (wDeg4 (a i) + wDeg4 (g i)))) := by
            rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hMi]
        _ = _ := by ring
    have hunit : IsUnit (algebraMap R5 Lh (wHomog s * t ^ (M - (wDeg4 s + wDeg4 ce)))) := by
      have hnot : wHomog s * t ^ (M - (wDeg4 s + wDeg4 ce)) ∉ Ph := fun hm => by
        rcases (inferInstance : Ph.IsPrime).mem_or_mem hm with h1 | h2
        · exact hws_not h1
        · exact ht_not ((inferInstance : Ph.IsPrime).mem_of_pow_mem _ h2)
      exact IsLocalization.map_units Lh (⟨_, hnot⟩ : Ph.primeCompl)
    have hmem_prod : algebraMap R5 Lh (wHomog s * t ^ (M - (wDeg4 s + wDeg4 ce))) *
        algebraMap R5 Lh (wHomog ce) ∈ Ideal.span (Set.range x) := by
      have hcomm : wHomog s * t ^ (M - (wDeg4 s + wDeg4 ce)) * wHomog ce =
          wHomog s * wHomog ce * t ^ (M - (wDeg4 s + wDeg4 ce)) := by ring
      rw [← map_mul, hcomm, hR5_eq, map_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hmem_ce : algebraMap R5 Lh (wHomog ce) ∈ Ideal.span (Set.range x) := by
      obtain ⟨u, hu'⟩ := hunit
      have := Ideal.mul_mem_left (Ideal.span (Set.range x)) (u⁻¹ : Lhˣ) hmem_prod
      rw [← hu', ← mul_assoc, Units.inv_mul, one_mul] at this
      exact this
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ hmem_ce
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change algebraMap R5 Lh (wHomog (g i)) ∈ IsLocalRing.maximalIdeal Lh
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff Lh Ph (wHomog (g i))).mpr
    rw [mem_wHomogIdeal_iff, wHomogMap_wHomog]
    intro d
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact hgP i
    · exact P.zero_mem

/-- Lifting symbolic membership `Q ∈ m_P^m` in `R_P` to `wHomog Q ∈ m_{wHomogIdeal P}^m`! -/
theorem wHomog_mem_maximalIdeal_pow {k : Type*} [Field k]
    {P : Ideal (MvPolynomial (Fin 4) k)} [hP : P.IsPrime] {m : ℕ}
    {Q : MvPolynomial (Fin 4) k}
    (hQ : algebraMap (MvPolynomial (Fin 4) k) (Localization.AtPrime P) Q ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ m) :
    algebraMap (MvPolynomial (Fin 5) k) (Localization.AtPrime (wHomogIdeal P)) (wHomog Q) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (wHomogIdeal P)) ^ m := by
  let R4 := MvPolynomial (Fin 4) k
  let R5 := MvPolynomial (Fin 5) k
  let Ph := wHomogIdeal P
  let Lh := Localization.AtPrime Ph
  let t : R5 := MvPolynomial.X (4 : Fin 5)
  have ht_not : t ∉ Ph := X4_not_mem_wHomogIdeal hP
  let ut : Lh := algebraMap R5 Lh t
  have hut : IsUnit ut := IsLocalization.map_units Lh (⟨t, ht_not⟩ : Ph.primeCompl)
  let uinv : Lh := ↑hut.unit⁻¹
  have hu_mul : ut * uinv = 1 := hut.mul_val_inv
  let f4 : R4 →+* Lh :=
    MvPolynomial.eval₂Hom ((algebraMap R5 Lh).comp MvPolynomial.C)
      ![algebraMap R5 Lh (MvPolynomial.X 0) * uinv ^ 2,
        algebraMap R5 Lh (MvPolynomial.X 1) * uinv ^ 12,
        algebraMap R5 Lh (MvPolynomial.X 2) * uinv ^ 22,
        algebraMap R5 Lh (MvPolynomial.X 3) * uinv ^ 60]
  have hf4_homog (g : R4) : f4 g * ut ^ (wDeg4 g) = algebraMap R5 Lh (wHomog g) := by
    conv_lhs => arg 1; rw [← MvPolynomial.support_sum_monomial_coeff g]
    unfold wHomog
    rw [map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hle : wDegExp4 n ≤ wDeg4 g := Finset.le_sup hn
    have hmon4 : (MvPolynomial.monomial n (g.coeff n) : R4) =
        MvPolynomial.C (g.coeff n) * (MvPolynomial.X 0 ^ n 0 * MvPolynomial.X 1 ^ n 1 *
          MvPolynomial.X 2 ^ n 2 * MvPolynomial.X 3 ^ n 3) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [Fin.prod_univ_four, mul_assoc]
    have hmon5 : (MvPolynomial.monomial
        (n.mapDomain Fin.castSucc + Finsupp.single (4 : Fin 5) (wDeg4 g - wDegExp4 n))
        (g.coeff n) : R5) =
        MvPolynomial.C (g.coeff n) * (MvPolynomial.X 0 ^ n 0 * MvPolynomial.X 1 ^ n 1 *
          MvPolynomial.X 2 ^ n 2 * MvPolynomial.X 3 ^ n 3 * t ^ (wDeg4 g - wDegExp4 n)) := by
      have h0 : n.mapDomain Fin.castSucc (0 : Fin 5) = n 0 := mapDomain_castSucc_apply n 0
      have h1 : n.mapDomain Fin.castSucc (1 : Fin 5) = n 1 := mapDomain_castSucc_apply n 1
      have h2 : n.mapDomain Fin.castSucc (2 : Fin 5) = n 2 := mapDomain_castSucc_apply n 2
      have h3 : n.mapDomain Fin.castSucc (3 : Fin 5) = n 3 := mapDomain_castSucc_apply n 3
      have h4 : n.mapDomain Fin.castSucc (4 : Fin 5) = 0 := mapDomain_castSucc_last n
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
      simp [Finsupp.add_apply, h0, h1, h2, h3, h4, t]
    rw [hmon4, hmon5]
    have hfC : f4 (MvPolynomial.C (g.coeff n)) = algebraMap R5 Lh (MvPolynomial.C (g.coeff n)) := by
      dsimp only [f4]; rw [MvPolynomial.eval₂Hom_C]; rfl
    have hf0 : f4 (MvPolynomial.X 0) = algebraMap R5 Lh (MvPolynomial.X 0) * uinv ^ 2 := by
      dsimp only [f4]; rw [MvPolynomial.eval₂Hom_X']; rfl
    have hf1 : f4 (MvPolynomial.X 1) = algebraMap R5 Lh (MvPolynomial.X 1) * uinv ^ 12 := by
      dsimp only [f4]; rw [MvPolynomial.eval₂Hom_X']; rfl
    have hf2 : f4 (MvPolynomial.X 2) = algebraMap R5 Lh (MvPolynomial.X 2) * uinv ^ 22 := by
      dsimp only [f4]; rw [MvPolynomial.eval₂Hom_X']; rfl
    have hf3 : f4 (MvPolynomial.X 3) = algebraMap R5 Lh (MvPolynomial.X 3) * uinv ^ 60 := by
      dsimp only [f4]; rw [MvPolynomial.eval₂Hom_X']; rfl
    have hinv_cancel (e : ℕ) : uinv ^ e * ut ^ e = 1 := by
      rw [← mul_pow, mul_comm uinv ut, hu_mul, one_pow]
    have hsplit : wDeg4 g = 2 * n 0 + 12 * n 1 + 22 * n 2 + 60 * n 3 + (wDeg4 g - wDegExp4 n) := by
      have hw : wDegExp4 n = 2 * n 0 + 12 * n 1 + 22 * n 2 + 60 * n 3 := by
        unfold wDegExp4; rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _)]
        simp [Fin.sum_univ_four, wt4]
      omega
    have hut_split : ut ^ wDeg4 g =
        ut ^ (2 * n 0) * ut ^ (12 * n 1) * ut ^ (22 * n 2) * ut ^ (60 * n 3) *
          ut ^ (wDeg4 g - wDegExp4 n) := by
      conv_lhs => rw [hsplit]
      simp only [pow_add]
    change f4 _ * ut ^ wDeg4 g = _
    rw [hut_split]
    simp only [map_mul, map_pow, hfC, hf0, hf1, hf2, hf3, mul_pow, ← pow_mul]
    calc _ = algebraMap R5 Lh (MvPolynomial.C (g.coeff n)) *
        algebraMap R5 Lh (MvPolynomial.X 0) ^ n 0 *
        algebraMap R5 Lh (MvPolynomial.X 1) ^ n 1 *
        algebraMap R5 Lh (MvPolynomial.X 2) ^ n 2 *
        algebraMap R5 Lh (MvPolynomial.X 3) ^ n 3 *
        ut ^ (wDeg4 g - wDegExp4 n) *
        ((uinv ^ (2 * n 0) * ut ^ (2 * n 0)) * (uinv ^ (12 * n 1) * ut ^ (12 * n 1)) *
         (uinv ^ (22 * n 2) * ut ^ (22 * n 2)) * (uinv ^ (60 * n 3) * ut ^ (60 * n 3))) := by ring
      _ = _ := by simp only [hinv_cancel, mul_one, ut]; ring
  have hf4_unit : ∀ s : P.primeCompl, IsUnit (f4 s.1) := by
    intro ⟨s, hs⟩
    have hwh : wHomog s ∉ Ph := by
      rw [mem_wHomogIdeal_iff, wHomogMap_wHomog]
      intro h
      have hd := h (wDeg4 s)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hd
      exact hs hd
    have hunit_wh : IsUnit (algebraMap R5 Lh (wHomog s)) :=
      IsLocalization.map_units Lh (⟨wHomog s, hwh⟩ : Ph.primeCompl)
    rw [← hf4_homog s] at hunit_wh
    exact isUnit_of_mul_isUnit_left hunit_wh
  let φP : Localization.AtPrime P →+* Lh := IsLocalization.lift hf4_unit
  have hφP_max : Ideal.map φP (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ≤
      IsLocalRing.maximalIdeal Lh := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro p hp
    change φP (algebraMap R4 (Localization.AtPrime P) p) ∈ IsLocalRing.maximalIdeal Lh
    rw [IsLocalization.lift_eq]
    have hwh : wHomog p ∈ Ph := by
      rw [mem_wHomogIdeal_iff, wHomogMap_wHomog]
      intro d; rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
      · exact hp
      · exact P.zero_mem
    have hwh_max : algebraMap R5 Lh (wHomog p) ∈ IsLocalRing.maximalIdeal Lh :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Lh Ph (wHomog p)).mpr hwh
    have heq : f4 p = algebraMap R5 Lh (wHomog p) * uinv ^ (wDeg4 p) := by
      rw [← hf4_homog p, mul_assoc, ← mul_pow, hu_mul, one_pow, mul_one]
    rw [heq]
    exact Ideal.mul_mem_right _ _ hwh_max
  have hQ_img : φP (algebraMap R4 (Localization.AtPrime P) Q) ∈
      IsLocalRing.maximalIdeal Lh ^ m := by
    have h1 := Ideal.mem_map_of_mem φP hQ
    rw [Ideal.map_pow] at h1
    have hpow_mono : ∀ k : ℕ, (Ideal.map φP (IsLocalRing.maximalIdeal (Localization.AtPrime P))) ^ k ≤
        IsLocalRing.maximalIdeal Lh ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hφP_max
    exact hpow_mono m h1
  rw [IsLocalization.lift_eq] at hQ_img
  rw [← hf4_homog Q]
  exact Ideal.mul_mem_right _ _ hQ_img

/-- **THE 2-LINE SQUARING WEIGHT BOUND (`Q^2 ∈ I^{(2m)} ⊆ I^m`):**
    For any field `k` of char `p` (`Fact p.Prime`), any finite set `S` of height-`≤ 2` primes
    `P i ⊂ MvPolynomial (Fin 4) k`, if every nonzero `h ∈ ⋂_{i ∈ S} P i` has `W ≤ wDeg4 h`,
    then every nonzero `Q` lying in `(m_{P i})^m` in `Localization.AtPrime (P i)` for all `i ∈ S`
    satisfies **`m * W ≤ 2 * wDeg4 Q`**! -/
theorem two_mul_wDeg4_ge_of_symbolic_pow {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    {ι : Type*} (S : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k))
    [∀ i, (P i).IsPrime] (hht : ∀ i ∈ S, (P i).height ≤ 2)
    {W : ℕ} (hmin : ∀ h : MvPolynomial (Fin 4) k, h ≠ 0 → h ∈ (⨅ i ∈ S, P i) → W ≤ wDeg4 h)
    {m : ℕ} {Q : MvPolynomial (Fin 4) k} (hQne : Q ≠ 0)
    (hQ : ∀ i ∈ S, algebraMap (MvPolynomial (Fin 4) k) (Localization.AtPrime (P i)) Q ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (P i)) ^ m) :
    m * W ≤ 2 * wDeg4 Q := by
  have hsq : (wHomog Q) ^ 2 ∈ (⨅ i ∈ S, wHomogIdeal (P i)) ^ m := by
    apply symbolic_power_iInf_subset_power_of_span p S (fun i => wHomogIdeal (P i))
      (by decide : 1 ≤ 2)
      (fun i hi => exists_generators_maximalIdeal_wHomogIdeal (P i) (hht i hi))
    intro i hi
    rw [map_pow]
    have h1 := wHomog_mem_maximalIdeal_pow (hQ i hi)
    have h2 := Ideal.pow_mem_pow h1 2
    rw [← pow_mul, mul_comm m 2] at h2
    exact h2
  have hcoeff : (wHomogMap k ((wHomog Q) ^ 2)).coeff (2 * wDeg4 Q) = Q ^ 2 := by
    rw [map_pow, wHomogMap_wHomog, mul_pow, ← map_pow, ← pow_mul, mul_comm (wDeg4 Q) 2,
      Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  by_contra! hlt
  have hzero := coeff_wHomogMap_eq_zero_of_mem_pow S P hmin hsq (2 * wDeg4 Q) hlt
  rw [hcoeff] at hzero
  exact pow_ne_zero 2 hQne hzero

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

private theorem point_degree6_local (B : Low48BentCycle.Family) [∀ i, Finite (B i)]
    (z : Fin 5 → GeoField) :
    mixedDegree6 B (pointIdeal z) ∅ = 1 := by
  rw [mixedDegree6_empty]
  let A := Low48BentCycle.diagonalExponents B (K1_13_6_2_4_1.positiveDiagonal ∅)
  let φ := (MvPolynomial.aeval z).comp (MvPolynomial.monomialMap GeoField A)
  have hφ : Function.Surjective φ := fun a => ⟨MvPolynomial.C a, φ.commutes a⟩
  have heq : (pointIdeal z).comap (MvPolynomial.monomialMap GeoField A) = RingHom.ker φ := rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  let _ := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  unfold Low48BentCycle.mixedDegree
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, tsub_self,
    pow_zero, one_mul, div_one]
  change (MvPolynomial.affineHilbertPolynomial
    ((pointIdeal z).comap (MvPolynomial.monomialMap GeoField A))).coeff 0 = 1
  rw [heq, MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
    e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]

private theorem point_bound6_cut {caps : Fin 5 → BJHCap}
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 caps i)
    {P : Ideal GeoJets5Alg} (hP : P.IsPrime) (hdim : OfDim P 1)
    (U : Finset (Fin 5 → GeoField))
    (hU : ∀ z ∈ U, P ≤ pointIdeal z)
    (D : GeoJets5Alg) (hD : ∀ m ∈ D.support, Allowed3 (caps 4) m)
    (hprop : D ∉ P) (hvan : ∀ z ∈ U, MvPolynomial.eval z D = 0) :
    (U.card : ℚ) ≤ mixedDegree6 (capFamily6 caps) P {4} := by
  have h0 (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have hb := divisorBound6 (capFamily6 caps) h0 hcoords P ∅ 4 hP (by simp)
    (by simpa using hdim) D (fun k _ hk => pow_support_cap6 hD k hk) hprop
    U pointIdeal (fun _ => 1) K1_13_6_2_4.pointIdeal_injective.injOn
    (fun z hz => K1_13_6_2_4.point_component hP hdim (hU z hz) hprop (hvan z hz))
  simpa [point_degree6_local] using hb

private theorem point_bound6_local {caps : Fin 5 → BJHCap}
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 caps i)
    (hlast : ∀ v : Fin 5, Allowed3 (caps 4) (Finsupp.single v 1))
    {P : Ideal GeoJets5Alg} (hP : P.IsPrime) (hdim : OfDim P 1)
    (U : Finset (Fin 5 → GeoField))
    (hU : ∀ z ∈ U, P ≤ pointIdeal z)
    (hcut : U.card ≤ 1 ∨ ∃ D : GeoJets5Alg,
      (∀ m ∈ D.support, Allowed3 (caps 4) m) ∧ D ∉ P ∧
      ∀ z ∈ U, MvPolynomial.eval z D = 0) :
    (U.card : ℚ) ≤ mixedDegree6 (capFamily6 caps) P {4} := by
  classical
  have cut_bound := point_bound6_cut hcoords hP hdim U hU
  rcases hcut with hsmall | ⟨D, hD, hprop, hvan⟩
  · by_cases hempty : U = ∅
    · apply cut_bound (MvPolynomial.C 1) (fun m hm => by
        have hm0 : m = 0 := by simpa [MvPolynomial.support_one] using hm
        subst hm0; simp [Allowed3])
      · rw [map_one]; exact (Ideal.ne_top_iff_one P).mp hP.ne_top
      · simp [hempty]
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hlt : P < pointIdeal z := by
      refine lt_of_le_of_ne (hU z hz) ?_
      intro h
      rw [h, OfDim, pointIdeal] at hdim
      have e := (MvPolynomial.eval z).quotientKerEquivOfSurjective (K1_13_6_2_4.eval_surjective z)
      rw [e.ringKrullDim, ringKrullDim_eq_zero_of_field] at hdim
      exact (by decide : (0 : WithBot ℕ∞) ≠ 1) hdim
    obtain ⟨v, hv⟩ := K1_13_6_2_4.exists_coordinate_cut hlt
    have hDv : ∀ m ∈ (MvPolynomial.X v - MvPolynomial.C (z v) : GeoJets5Alg).support,
        Allowed3 (caps 4) m := by
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with hX | hC
      · rw [MvPolynomial.support_X, Finset.mem_singleton] at hX
        exact hX ▸ hlast v
      · by_cases hzv : z v = 0
        · simp [hzv] at hC
        · rw [MvPolynomial.support_C, ite_eq_right hzv, Finset.mem_singleton] at hC
          subst hC; simp [Allowed3]
    apply cut_bound _ hDv hv
    intro y hy
    have hyz := Finset.card_le_one.mp hsmall y hy z hz
    subst y; simp
  · exact cut_bound D hD hprop hvan

/-- Coefficient of `X 4` in `flowRow4To5 f` equals `4 * separant f`, so `flowRow4To5 f` is NOT in
    `cylinder ZP` whenever `toGeneric (separant f) ∉ ZP`! -/
private theorem flowRow4To5_not_mem_cylinder {f : Row 4} {ZP : Ideal GeoJets}
    (hsep : toGeneric (separant f) ∉ ZP) :
    toAlg5 (toGenericField5 (flowRow4To5 f)) ∉ cylinder ZP := by
  intro hmem
  -- Evaluate `X 4 ↦ 1` minus `X 4 ↦ 0` (`φ₁ - φ₀`) sending `cylinder ZP → ZP`!
  let φ (c : GeoField) : GeoJets5Alg →+* GeoJets :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases (MvPolynomial.C c) MvPolynomial.X)
  have hφ_old (c : GeoField) (g : GeoJets) : φ c (oldEmbedding g) = g := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [φ, oldEmbedding]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i ih =>
      rw [map_mul, map_mul, ih]
      congr 1
      change φ c (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) = MvPolynomial.X i
      rw [MvPolynomial.rename_X]; simp [φ]
  have hφ_mem (c : GeoField) {D : GeoJets5Alg} (hD : D ∈ cylinder ZP) : φ c D ∈ ZP := by
    have hle : (cylinder ZP).map (φ c) ≤ ZP := by
      rw [cylinder, Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro g hg; change φ c (oldEmbedding g) ∈ ZP; rw [hφ_old]; exact hg
    exact hle (Ideal.mem_map_of_mem (φ c) hD)
  -- Check `φ 1 G - φ 0 G = C 4 * toGeneric (separant f)`!
  have hdiff : φ 1 (toAlg5 (toGenericField5 (flowRow4To5 f))) -
      φ 0 (toAlg5 (toGenericField5 (flowRow4To5 f))) =
      MvPolynomial.C (4 : GeoField) * toGeneric (separant f) := by
    -- Express `flowRow4To5 f = liftRow4To5 R₀ + C 4 * liftRow4To5 (separant f) * X 4`!
    have hdecomp : flowRow4To5 f =
        (Koala6978.Jet4.AlgGeo.coeffDerivRow (liftRow4To5 f) +
          ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (3 : Fin 4),
            MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
              MvPolynomial.pderiv i.castSucc (liftRow4To5 f) * MvPolynomial.X i.succ) +
        MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5) := by
      unfold flowRow4To5 partialFlow5
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 4))]
      have h3 : MvPolynomial.C (((3 : Fin 4).val + 1 : ℕ) : Polynomial Geom) *
          MvPolynomial.pderiv (3 : Fin 4).castSucc (liftRow4To5 f) * MvPolynomial.X (3 : Fin 4).succ =
          MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5) := by
        rw [pderiv_castSucc_liftRow4To5]; rfl
      rw [h3]; ring
    have hno4 (P : Row 5) (hP : ∀ m ∈ P.support, m (4 : Fin 5) = 0) :
        φ 1 (toAlg5 (toGenericField5 P)) = φ 0 (toAlg5 (toGenericField5 P)) := by
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
      conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm4 := hP m hm
      have hmon : (MvPolynomial.monomial m (P.coeff m) : Row 5) =
          MvPolynomial.C (P.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
            MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_five, hm4, pow_zero, mul_one]
      rw [hmon]
      simp only [map_mul, map_pow]
      have hx (i : Fin 4) : φ 1 (toAlg5 (toGenericField5 (MvPolynomial.X i.castSucc))) =
          φ 0 (toAlg5 (toGenericField5 (MvPolynomial.X i.castSucc))) := by
        simp [φ, toAlg5, toGenericField5]
      have hc : φ 1 (toAlg5 (toGenericField5 (MvPolynomial.C (P.coeff m)))) =
          φ 0 (toAlg5 (toGenericField5 (MvPolynomial.C (P.coeff m)))) := by
        simp [φ, toAlg5, toGenericField5]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      change φ 1 (toAlg5 (toGenericField5 (MvPolynomial.X (0 : Fin 5)))) =
        φ 0 (toAlg5 (toGenericField5 (MvPolynomial.X (0 : Fin 5)))) at h0
      change φ 1 (toAlg5 (toGenericField5 (MvPolynomial.X (1 : Fin 5)))) =
        φ 0 (toAlg5 (toGenericField5 (MvPolynomial.X (1 : Fin 5)))) at h1
      change φ 1 (toAlg5 (toGenericField5 (MvPolynomial.X (2 : Fin 5)))) =
        φ 0 (toAlg5 (toGenericField5 (MvPolynomial.X (2 : Fin 5)))) at h2
      change φ 1 (toAlg5 (toGenericField5 (MvPolynomial.X (3 : Fin 5)))) =
        φ 0 (toAlg5 (toGenericField5 (MvPolynomial.X (3 : Fin 5)))) at h3
      rw [hc, h0, h1, h2, h3]
    have hR0_no4 : ∀ m ∈ (Koala6978.Jet4.AlgGeo.coeffDerivRow (liftRow4To5 f) +
        ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (3 : Fin 4),
          MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
            MvPolynomial.pderiv i.castSucc (liftRow4To5 f) * MvPolynomial.X i.succ).support,
        m (4 : Fin 5) = 0 := by
      classical
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · have h1' : m ∈ (liftRow4To5 f).support := by
          rw [MvPolynomial.mem_support_iff] at h1 ⊢
          intro hc; apply h1
          rw [Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow, hc, Polynomial.derivative_zero]
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (support_rename_castSucc_subset _ h1')
        exact mapDomain_castSucc_last u
      · have hex : ∃ i ∈ (Finset.univ : Finset (Fin 4)).erase (3 : Fin 4),
            m ∈ (MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
              MvPolynomial.pderiv i.castSucc (liftRow4To5 f) * MvPolynomial.X i.succ).support := by
          by_contra! hall
          have hz : (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (3 : Fin 4),
              MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
                MvPolynomial.pderiv i.castSucc (liftRow4To5 f) * MvPolynomial.X i.succ).coeff m = 0 := by
            rw [MvPolynomial.coeff_sum]
            exact Finset.sum_eq_zero fun i hi => MvPolynomial.notMem_support_iff.mp (hall i hi)
          exact (MvPolynomial.mem_support_iff.mp h2) hz
        obtain ⟨i, hi, him⟩ := hex
        have hne3 : i ≠ 3 := Finset.ne_of_mem_erase hi
        have hne : i.succ ≠ (4 : Fin 5) := by fin_cases i <;> simp at hne3 ⊢ <;> decide
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ him)
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hv; subst hv
        rw [pderiv_castSucc_liftRow4To5] at hu
        obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
        have hw10 : w1 = 0 := by
          by_cases hc : ((i.val + 1 : ℕ) : Polynomial Geom) = 0
          · simp [hc] at hw1
          · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hw1; exact hw1
        subst hw10; rw [zero_add]
        obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp (support_rename_castSucc_subset _ hw2)
        simp [Finsupp.add_apply, mapDomain_castSucc_last, Finsupp.single_eq_of_ne hne.symm]
    set R0 : Row 5 := Koala6978.Jet4.AlgGeo.coeffDerivRow (liftRow4To5 f) +
      ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (3 : Fin 4),
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
          MvPolynomial.pderiv i.castSucc (liftRow4To5 f) * MvPolynomial.X i.succ
    have hdecomp' : flowRow4To5 f = R0 +
        MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5) :=
      hdecomp
    have hno4_R0 := hno4 R0 hR0_no4
    have h1 : φ 1 (toAlg5 (toGenericField5 (flowRow4To5 f))) =
        φ 1 (toAlg5 (toGenericField5 R0)) +
          φ 1 (toAlg5 (toGenericField5 (MvPolynomial.C ((4 : ℕ) : Polynomial Geom) *
            liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5)))) := by
      rw [hdecomp', map_add, map_add, map_add]
    have h0 : φ 0 (toAlg5 (toGenericField5 (flowRow4To5 f))) =
        φ 0 (toAlg5 (toGenericField5 R0)) +
          φ 0 (toAlg5 (toGenericField5 (MvPolynomial.C ((4 : ℕ) : Polynomial Geom) *
            liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5)))) := by
      rw [hdecomp', map_add, map_add, map_add]
    rw [h1, h0, hno4_R0]
    have hterm (c : GeoField) :
        φ c (toAlg5 (toGenericField5 (MvPolynomial.C ((4 : ℕ) : Polynomial Geom) *
          liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5)))) =
        MvPolynomial.C (4 : GeoField) * toGeneric (separant f) * MvPolynomial.C c := by
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, toAlg5_toGenericField5_liftRow4To5,
        hφ_old]
      have h4 : φ c (toAlg5 (toGenericField5 (MvPolynomial.C ((4 : ℕ) : Polynomial Geom)))) =
          MvPolynomial.C (4 : GeoField) := by
        have hC1 : (MvPolynomial.C ((4 : ℕ) : Polynomial Geom) : Row 5) = ((4 : ℕ) : Row 5) :=
          map_natCast (MvPolynomial.C : Polynomial Geom →+* Row 5) 4
        have hC2 : (MvPolynomial.C (4 : GeoField) : GeoJets) = ((4 : ℕ) : GeoJets) := by
          rw [show (4 : GeoField) = ((4 : ℕ) : GeoField) by norm_num]
          exact map_natCast (MvPolynomial.C : GeoField →+* GeoJets) 4
        rw [hC1, hC2, map_natCast, map_natCast, map_natCast]
      have hx4 : φ c (toAlg5 (toGenericField5 (MvPolynomial.X (4 : Fin 5)))) = MvPolynomial.C c := by
        simp only [φ, toAlg5, toGenericField5, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
        exact Fin.lastCases_last
      rw [h4, hx4]
    rw [hterm 1, hterm 0, map_one, map_zero, mul_one, mul_zero]; ring
  have hmemZ : MvPolynomial.C (4 : GeoField) * toGeneric (separant f) ∈ ZP := by
    rw [← hdiff]
    exact ZP.sub_mem (hφ_mem 1 hmem) (hφ_mem 0 hmem)
  have h4ne : (4 : GeoField) ≠ 0 := by
    intro h0
    have h4g : ((4 : ℕ) : Geom) = 0 := by
      have h1 : genericToAlg (polyToGeneric (Polynomial.C ((4 : ℕ) : Geom))) = 0 := by
        rw [map_natCast, map_natCast, map_natCast]; exact h0
      have h2 : polyToGeneric (Polynomial.C ((4 : ℕ) : Geom)) = 0 :=
        genericToAlg_injective (h1.trans (map_zero genericToAlg).symm)
      have h3 : Polynomial.C ((4 : ℕ) : Geom) = 0 :=
        polyToGeneric_injective (h2.trans (map_zero polyToGeneric).symm)
      exact Polynomial.C_injective (h3.trans (map_zero Polynomial.C).symm)
    have hdvd : K1.p ∣ 4 := (CharP.cast_eq_zero_iff Geom K1.p 4).mp h4g
    have hle : K1.p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hp : 4 < K1.p := by decide
    omega
  have hu4 : IsUnit (MvPolynomial.C (4 : GeoField) : GeoJets) :=
    (isUnit_iff_ne_zero.mpr h4ne).map MvPolynomial.C
  obtain ⟨u, hu⟩ := hu4
  have hfin := ZP.mul_mem_left (u⁻¹ : GeoJetsˣ) hmemZ
  rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at hfin
  exact hsep hfin

/-- For a minimal prime `S` of `cylinder ZP ⊔ span {flowRow4To5 f}` with `separant f ∉ S`,
    its contraction `S.comap oldEmbedding` equals `ZP`! -/
private theorem comap_graph_eq {f : Row 4} {ZP S : Ideal GeoJets5Alg}
    {Z4 : Ideal GeoJets} (hZ4p : Z4.IsPrime) (hZ : ZP = cylinder Z4) (hZdim : OfDim ZP 3)
    (hsepZ : toGeneric (separant f) ∉ Z4)
    (hSmin : (sectionIdeal ZP (toAlg5 (toGenericField5 (flowRow4To5 f)))).IsMinimalPrime S)
    (hsepS : oldEmbedding (toGeneric (separant f)) ∉ S) :
    S.comap oldEmbedding = Z4 := by
  subst hZ
  have hZp : (cylinder Z4).IsPrime := @Koala6978.Jet4.AlgGeo.map_rename_castSucc_isPrime 4 GeoField _ Z4 hZ4p
  have hSp : S.IsPrime := hSmin.isPrime
  have hZ4le : Z4 ≤ S.comap oldEmbedding := by
    intro g hg
    exact hSmin.1.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem oldEmbedding hg))
  by_contra hne
  have hlt : Z4 < S.comap oldEmbedding := lt_of_le_of_ne hZ4le (Ne.symm hne)
  let P' := S.comap oldEmbedding
  have hP'p : P'.IsPrime := hSp.comap oldEmbedding
  have hcylP'p : (cylinder P').IsPrime := @Koala6978.Jet4.AlgGeo.map_rename_castSucc_isPrime 4 GeoField _ P' hP'p
  have hcyl_le : cylinder P' ≤ S := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hcyl_lt : cylinder Z4 < cylinder P' := by
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) ?_
    intro heq
    have hc := congrArg (Ideal.comap oldEmbedding) heq
    dsimp only [cylinder, oldEmbedding] at hc
    rw [Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc,
      Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc] at hc
    exact hlt.ne hc
  -- In `Q := GeoJets5Alg ⧸ cylinder Z4` (a Noetherian domain!), `S.map mk` is minimal over `span {mk G}`
  -- so its height is `≤ 1`, which forces `cylinder P' = S`!
  have hcyl_eq : cylinder P' = S := by
    by_contra hne'
    have hcyl_lt2 : cylinder P' < S := lt_of_le_of_ne hcyl_le hne'
    let mk := Ideal.Quotient.mk (cylinder Z4)
    have _ : (cylinder Z4).IsPrime := hZp
    have _ : (cylinder P').IsPrime := hcylP'p
    have _ : S.IsPrime := hSp
    let Sbar := S.map mk
    let Pbar := (cylinder P').map mk
    have hSbar_p : Sbar.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact hcyl_lt.le.trans hcyl_le)
    have hPbar_p : Pbar.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact hcyl_lt.le)
    have hbot_lt_P : (⊥ : Ideal (GeoJets5Alg ⧸ cylinder Z4)) < Pbar := by
      refine bot_lt_iff_ne_bot.mpr fun hbot => hcyl_lt.ne ?_
      apply le_antisymm hcyl_lt.le
      intro x hx
      have h0 : mk x = 0 := by
        have hm : mk x ∈ Pbar := Ideal.mem_map_of_mem mk hx
        rwa [hbot, Ideal.mem_bot] at hm
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hP_lt_S : Pbar < Sbar := by
      refine lt_of_le_of_ne (Ideal.map_mono hcyl_le) fun heq => hcyl_lt2.ne ?_
      apply le_antisymm hcyl_le
      intro x hx
      have hm : mk x ∈ Pbar := by
        have hmS : mk x ∈ Sbar := Ideal.mem_map_of_mem mk hx
        exact heq ▸ hmS
      obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp hm
      have hdiff : x - y ∈ cylinder Z4 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hxy, sub_self])
      have : x = (x - y) + y := by ring
      rw [this]; exact (cylinder P').add_mem (hcyl_lt.le hdiff) hy
    have hSbar_min : (Ideal.span ({mk (toAlg5 (toGenericField5 (flowRow4To5 f)))} : Set _)).IsMinimalPrime Sbar := by
      refine ⟨⟨hSbar_p, (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem mk
        (hSmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))))⟩, ?_⟩
      intro Q hQ hQle
      have hcomap_p : (Q.comap mk).IsPrime := hQ.1.comap mk
      have hcomap_ge : sectionIdeal (cylinder Z4) (toAlg5 (toGenericField5 (flowRow4To5 f))) ≤ Q.comap mk := by
        refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (hQ.2 (Ideal.subset_span rfl)))
        intro x hx; change mk x ∈ Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Q.zero_mem
      have hcomap_le : Q.comap mk ≤ S := by
        intro x hx
        have hmx : mk x ∈ Sbar := hQle hx
        obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp hmx
        have hdiff : x - y ∈ cylinder Z4 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hxy, sub_self])
        have : x = (x - y) + y := by ring
        rw [this]; exact S.add_mem (hcyl_lt.le.trans hcyl_le hdiff) hy
      have hS_le : S ≤ Q.comap mk := hSmin.2 ⟨hcomap_p, hcomap_ge⟩ hcomap_le
      intro z hz
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp hz
      exact hS_le hx
    have hht1 : Sbar.height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Sbar hSbar_min
    have hht2 : (2 : ℕ∞) ≤ Sbar.height := by
      have _ : Sbar.IsPrime := hSbar_p
      have _ : Pbar.IsPrime := hPbar_p
      rw [PrimeSpectrum.height_eq_orderHeight ⟨Sbar, hSbar_p⟩]
      let p0 : PrimeSpectrum (GeoJets5Alg ⧸ cylinder Z4) := ⟨⊥, Ideal.isPrime_bot⟩
      let p1 : PrimeSpectrum (GeoJets5Alg ⧸ cylinder Z4) := ⟨Pbar, hPbar_p⟩
      let p2 : PrimeSpectrum (GeoJets5Alg ⧸ cylinder Z4) := ⟨Sbar, hSbar_p⟩
      have h01 : p0 < p1 := hbot_lt_P
      have h12 : p1 < p2 := hP_lt_S
      have hfin : Order.height p2 ≠ ⊤ := by
        rw [← PrimeSpectrum.height_eq_orderHeight]
        exact ne_top_of_le_ne_top (by decide : (1 : ℕ∞) ≠ ⊤) hht1
      have h1fin : Order.height p1 < ⊤ :=
        lt_of_le_of_lt (Order.height_mono h12.le) (lt_top_iff_ne_top.mpr hfin)
      have h0fin : Order.height p0 < ⊤ :=
        lt_of_le_of_lt (Order.height_mono h01.le) h1fin
      have h1 : (1 : ℕ∞) ≤ Order.height p1 := by
        have := Order.height_strictMono h01 h0fin
        exact Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) this)
      have h2 := Order.height_strictMono h12 h1fin
      exact Order.add_one_le_of_lt (lt_of_le_of_lt h1 h2)
    exact not_lt_of_ge hht1 (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hht2)
  have hGmem : toAlg5 (toGenericField5 (flowRow4To5 f)) ∈ cylinder P' :=
    hcyl_eq.symm ▸ hSmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
  exact flowRow4To5_not_mem_cylinder (ZP := P') hsepS hGmem

private theorem oldEmbedding_hasseDeriv (α : Fin 4 →₀ ℕ) (P : GeoJets) :
    oldEmbedding (hasseDeriv α P) =
      hasseDeriv (α.mapDomain Fin.castSucc) (oldEmbedding P) := by
  ext m
  rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
  by_cases hm4 : m (4 : Fin 5) = 0
  · let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
    have hmu : u.mapDomain Fin.castSucc = m := by
      ext i; fin_cases i
      · exact mapDomain_castSucc_apply u 0
      · exact mapDomain_castSucc_apply u 1
      · exact mapDomain_castSucc_apply u 2
      · exact mapDomain_castSucc_apply u 3
      · change (u.mapDomain Fin.castSucc) (4 : Fin 5) = m (4 : Fin 5)
        rw [mapDomain_castSucc_last]; exact hm4.symm
    have hmuα : (u + α).mapDomain Fin.castSucc = m + α.mapDomain Fin.castSucc := by
      rw [Finsupp.mapDomain_add, hmu]
    rw [← hmu]
    have hm1 : (oldEmbedding (hasseDeriv α P)).coeff (u.mapDomain Fin.castSucc) =
        (hasseDeriv α P).coeff u :=
      MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4) _ _
    have hm2 : (oldEmbedding P).coeff (u.mapDomain Fin.castSucc + α.mapDomain Fin.castSucc) =
        P.coeff (u + α) := by
      rw [← Finsupp.mapDomain_add]
      exact MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4) _ _
    rw [hm1, hm2, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
    congr 1
    rw [Fin.prod_univ_five, Fin.prod_univ_four]
    have hcu (i : Fin 4) : (u.mapDomain Fin.castSucc) i.castSucc = u i := mapDomain_castSucc_apply u i
    have hcα (i : Fin 4) : (α.mapDomain Fin.castSucc) i.castSucc = α i := mapDomain_castSucc_apply α i
    have hu4 : (u.mapDomain Fin.castSucc) (4 : Fin 5) = 0 := mapDomain_castSucc_last u
    have hα4 : (α.mapDomain Fin.castSucc) (4 : Fin 5) = 0 := mapDomain_castSucc_last α
    have hu0 : (u.mapDomain Fin.castSucc) (0 : Fin 5) = u 0 := hcu 0
    have hu1 : (u.mapDomain Fin.castSucc) (1 : Fin 5) = u 1 := hcu 1
    have hu2 : (u.mapDomain Fin.castSucc) (2 : Fin 5) = u 2 := hcu 2
    have hu3 : (u.mapDomain Fin.castSucc) (3 : Fin 5) = u 3 := hcu 3
    have hα0 : (α.mapDomain Fin.castSucc) (0 : Fin 5) = α 0 := hcα 0
    have hα1 : (α.mapDomain Fin.castSucc) (1 : Fin 5) = α 1 := hcα 1
    have hα2 : (α.mapDomain Fin.castSucc) (2 : Fin 5) = α 2 := hcα 2
    have hα3 : (α.mapDomain Fin.castSucc) (3 : Fin 5) = α 3 := hcα 3
    simp only [Finsupp.add_apply, hu0, hu1, hu2, hu3, hu4, hα0, hα1, hα2, hα3, hα4,
      add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  · have h1 : (oldEmbedding (hasseDeriv α P)).coeff m = 0 := by
      by_contra hne
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (support_rename_castSucc_subset _
        (MvPolynomial.mem_support_iff.mpr hne))
      exact hm4 (mapDomain_castSucc_last u)
    have h2 : (oldEmbedding P).coeff (m + α.mapDomain Fin.castSucc) = 0 := by
      by_contra hne
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (support_rename_castSucc_subset _
        (MvPolynomial.mem_support_iff.mpr hne))
      have := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
      simp [Finsupp.add_apply, mapDomain_castSucc_last] at this
      exact hm4 this.symm
    rw [h1, h2, mul_zero]

private theorem evalGeneric5_valueCut5_iff {L : ℕ} (hLp : L ≤ K1.p) (f : Row 5)
    (x a : K) (S : Polynomial K) (hS : S.natDegree < L)
    (hvan : atJet f (extend S) = 0) (hreg : RegularAt5 f (extend S)) :
    evalGeneric5 (extend S) (valueCut5 L f x a) = 0 ↔ S.eval x = a := by
  let constants5 : Geom →+* K1_13_6.GenericField := polyToGeneric.comp Polynomial.C
  let center5 : K1_13_6.GenericField := polyToGeneric Polynomial.X
  have hconst_inj : Function.Injective constants5 :=
    polyToGeneric_injective.comp Polynomial.C_injective
  have heval_center (q : Polynomial Geom) : (q.map constants5).eval center5 = polyToGeneric q := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.map_add, ih₁, ih₂]
    | monomial n c =>
      rw [Polynomial.map_monomial, Polynomial.eval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow]
      rfl
  have hden : atJet (chartDenom5 L f) (extend S) = atJet (separant5 f) (extend S) ^ (2 * L) := by
    unfold chartDenom5 atJet; rw [map_pow]
  have hden_ne : evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) ≠ 0 := by
    rw [Koala6978.Jet4.evalGeneric5_toGenericField5, map_ne_zero_iff _ polyToGeneric_injective, hden]
    exact pow_ne_zero _ hreg
  have hfact_ne : ∀ {k : ℕ}, k < K1.p → (k.factorial : Geom) ≠ 0 := by
    intro k hk h0
    have hp : Nat.Prime K1.p := (CharP.char_is_prime_or_zero K K1.p).resolve_right (by decide)
    have hdvd : K1.p ∣ k.factorial := (CharP.cast_eq_zero_iff Geom K1.p k.factorial).mp h0
    have hle : K1.p ≤ k := hp.dvd_factorial.mp hdvd
    omega
  have hord_hasse (n : ℕ) :
      Polynomial.derivative^[n] (extend S) =
        Polynomial.C (n.factorial : Geom) * Polynomial.hasseDeriv n (extend S) := by
    ext m
    rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C_mul, Polynomial.hasseDeriv_coeff,
      Nat.descFactorial_eq_factorial_mul_choose]
    simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  have hrec : ∀ i : Fin L,
      evalGeneric5 (extend S) (toGenericField5 (chartNum5 L f i)) =
        evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) *
          polyToGeneric (Polynomial.hasseDeriv i.val (extend S)) := by
    intro i
    rw [Koala6978.Jet4.evalGeneric5_toGenericField5, Koala6978.Jet4.evalGeneric5_toGenericField5, ← map_mul]
    apply congrArg polyToGeneric
    unfold chartNum5
    split_ifs with hlt
    · unfold atJet; rw [map_mul, MvPolynomial.eval_X]; rfl
    · unfold atJet; rw [map_mul, map_mul, map_pow, MvPolynomial.eval_C]
      change Polynomial.C (i.val.factorial : Geom)⁻¹ *
          (atJet (separant5 f) (extend S) ^ (2 * (L - i.val)) *
            atJet (jetNumerator5 f i.val) (extend S)) = _
      rw [Koala6978.Jet4.AlgGeo.eval_jetNumerator5 f (extend S) hvan i.val, hord_hasse]
      have hinv : Polynomial.C (i.val.factorial : Geom)⁻¹ * Polynomial.C (i.val.factorial : Geom) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (hfact_ne (i.isLt.trans_le hLp)), map_one]
      have hpow : 2 * (L - i.val) + 2 * i.val = 2 * L := by
        rw [← Nat.mul_add, Nat.sub_add_cancel i.isLt.le]
      calc Polynomial.C (i.val.factorial : Geom)⁻¹ *
              (atJet (separant5 f) (extend S) ^ (2 * (L - i.val)) *
                (atJet (separant5 f) (extend S) ^ (2 * i.val) *
                  (Polynomial.C (i.val.factorial : Geom) * Polynomial.hasseDeriv i.val (extend S))))
          = (Polynomial.C (i.val.factorial : Geom)⁻¹ * Polynomial.C (i.val.factorial : Geom)) *
              ((atJet (separant5 f) (extend S) ^ (2 * (L - i.val)) *
                atJet (separant5 f) (extend S) ^ (2 * i.val)) *
                Polynomial.hasseDeriv i.val (extend S)) := by ring
        _ = atJet (chartDenom5 L f) (extend S) * Polynomial.hasseDeriv i.val (extend S) := by
            rw [hinv, one_mul, ← pow_add, hpow, hden]
  have hdeg : (extend S).natDegree < L := Polynomial.natDegree_map_le.trans_lt hS
  have hval : (∑ i : Fin L, polyToGeneric (Polynomial.hasseDeriv i.val (extend S)) *
      (constants5 (embed x) - center5) ^ i.val) = constants5 (embed (S.eval x)) := by
    let P := (extend S).map constants5
    have hdegP : (Polynomial.taylor center5 P).natDegree < L := by
      rw [Polynomial.natDegree_taylor]; exact Polynomial.natDegree_map_le.trans_lt hdeg
    have hcoeff (i : ℕ) : (Polynomial.taylor center5 P).coeff i =
        polyToGeneric (Polynomial.hasseDeriv i (extend S)) := by
      rw [Polynomial.taylor_coeff]
      change (Polynomial.hasseDeriv i ((extend S).map constants5)).eval center5 = _
      rw [Polynomial.hasseDeriv_map, heval_center]
    have heval := (Polynomial.taylor center5 P).eval_eq_sum_range' hdegP (constants5 (embed x) - center5)
    rw [← Fin.sum_univ_eq_sum_range] at heval
    simp only [hcoeff] at heval
    rw [Polynomial.taylor_eval_sub,
      show P.eval (constants5 (embed x)) = constants5 ((extend S).eval (embed x)) from
        Polynomial.eval_map_apply constants5 (embed x),
      Polynomial.eval_map_apply] at heval
    exact heval.symm
  have hsum :
      (∑ i : Fin L, (constants5 (embed x) - center5) ^ i.val *
        (evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) *
          polyToGeneric (Polynomial.hasseDeriv i.val (extend S)))) =
      evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) * constants5 (embed (S.eval x)) := by
    rw [← hval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold valueCut5
  simp only [map_add, map_sum, map_mul, evalGeneric5, MvPolynomial.eval_C]
  change (-constants5 (embed a)) * evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) +
      (∑ i : Fin L, (constants5 (embed x) - center5) ^ i.val *
        evalGeneric5 (extend S) (toGenericField5 (chartNum5 L f i))) = 0 ↔ _
  simp only [hrec, hsum]
  rw [show -constants5 (embed a) * evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) +
        evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) * constants5 (embed (S.eval x)) =
      evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) *
        (constants5 (embed (S.eval x)) - constants5 (embed a)) by ring,
    mul_eq_zero, or_iff_right hden_ne, sub_eq_zero, hconst_inj.eq_iff,
    (K1_13.embed : K →+* Geom).injective.eq_iff]

private theorem atJet_eq_zero_of_orderAt {n : ℕ} {P : K1_13.Row n} {S : Polynomial Geom} {r : ℕ}
    (hord : OrderAt P S r) (hr : 0 < r) : atJet P S = 0 := by
  have h0 : (0 : Fin n →₀ ℕ) ∉ (K1_13.shiftJet P S).support := by
    intro hm
    have hle := hord 0 hm
    have hz : (0 : Fin n →₀ ℕ).sum (fun _ c => c) = 0 := by simp
    omega
  have hc0 : (K1_13.shiftJet P S).coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
  have hev : atJet P S = (K1_13.shiftJet P S).coeff 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    clear h0 hc0 hord
    induction P using MvPolynomial.induction_on with
    | C c => simp [K1_13.shiftJet, atJet]
    | add p q ihp ihq =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢
      rw [ih]
  rw [hev, hc0]

/-- **Main Section 3 Export (`bkk_4cut_5D_bound`):**
    5D BKK 4-cut bound for all marks on `f = 0` (`t(f) ≥ 1`, regular) outside a kept set `S_keep`
    of deep height-2 surfaces of `intersectionIdeal f Q₁`, using `Jet4_Case2C.properCut6` +
    `divisorBound6` + `valueCut5 133442 (flowRow4To5 f)` + `nodeCapacity_count_77`! -/
theorem bkk_4cut_5D_bound {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (f : Row 4) (hf : Irreducible f) (ht : 0 < (shape f).t)
    {bf jf : ℕ} (hbf : f.totalDegree ≤ bf) (hjf : indexDegree f ≤ jf)
    (hon : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (hreg : ∀ γ ∈ Γ, atJet (separant f) (extend (s γ)) ≠ 0)
    (Q₁ : Row 4) (hproper₁ : ¬ f ∣ Q₁)
    (hQ₁box : InBox (shape Q₁) ExpandedPrimary6970.primaryBox)
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    (hQ₁ord : ∀ γ ∈ Γ, OrderAt Q₁ (extend (s γ)) l₁)
    (S_keep : Finset (Ideal GeoJets))
    (hnot_keep : ∀ γ ∈ Γ, ∀ ZP ∈ S_keep, ¬ (ZP ≤ K1_13_6.markIdeal (extend (s γ))))
    (hcut_bad : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset,
      ZP ∉ S_keep → VanishesTo ZP (toGeneric Q₁) l₁ →
      ∃ Q_Z : Row 4, InBox (shape Q_Z) ExpandedPrimary6970.primaryBox ∧
        toGeneric Q_Z ∉ ZP ∧ ∀ γ ∈ Γ, ZP ≤ K1_13_6.markIdeal (extend (s γ)) →
          atJet Q_Z (extend (s γ)) = 0) :
    let bf' := max bf (max (jf + 1) 5)
    let jf' := max jf 4
    let db := max bf' (jf' + 1)
    let dj := jf' + 1
    let vcJ := max (4 * 133442) (133442 * (2 * dj - 7))
    let vcB := max (1 + 2 * 133442 * (db - 1)) vcJ
    let c0 : BJHCap := (bf', jf', 0)
    let c1 : BJHCap := (4024, 1679, 0)
    let c2 : BJHCap := (db, dj, 1)
    let c3 : BJHCap := (4024, 1679, 0)
    let capsMain : Fin 5 → BJHCap := ![c0, c1, c2, c3, (vcB, vcJ, 133442)]
    let capsZero : Fin 5 → BJHCap := ![c0, c1, c2, c3, (4024, 1679, 0)]
    let capsCnt  : Fin 5 → BJHCap := ![c0, c1, c2, c3, (4, 4, 1)]
    let denom := max 1 (l₁ - 1)
    13824 * denom * incidenceGap6977 * Γ.card ≤
      errors6977 * bjhMix capsMain +
      incidenceGap6977 * bjhMix capsCnt +
      denom * incidenceGap6977 * bjhMix capsZero := by
  classical
  dsimp only
  let bf' := max bf (max (jf + 1) 5)
  let jf' := max jf 4
  let db := max bf' (jf' + 1)
  let dj := jf' + 1
  let vcJ := max (4 * 133442) (133442 * (2 * dj - 7))
  let vcB := max (1 + 2 * 133442 * (db - 1)) vcJ
  let c0 : BJHCap := (bf', jf', 0)
  let c1 : BJHCap := (4024, 1679, 0)
  let c2 : BJHCap := (db, dj, 1)
  let c3 : BJHCap := (4024, 1679, 0)
  let capsMain : Fin 5 → BJHCap := ![c0, c1, c2, c3, (vcB, vcJ, 133442)]
  let capsZero : Fin 5 → BJHCap := ![c0, c1, c2, c3, (4024, 1679, 0)]
  let capsCnt  : Fin 5 → BJHCap := ![c0, c1, c2, c3, (4, 4, 1)]
  let denom := max 1 (l₁ - 1)
  let G : GeoJets5Alg := toAlg5 (toGenericField5 (flowRow4To5 f))
  let J0 := sectionIdeal (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f))
  let J1 := sectionIdeal J0 (oldEmbedding (toGeneric Q₁))
  -- Check `Chamber3`, `hcoords`, and support caps for `capsMain`, `capsZero`, `capsCnt`!
  have hch_base : Chamber3 c0 ∧ Chamber3 c1 ∧ Chamber3 c2 ∧ Chamber3 c3 := by
    refine ⟨⟨by simp only [c0]; omega, by simp only [c0, bf', jf']; omega⟩,
      ⟨by decide, by decide⟩,
      ⟨by simp only [c2, dj, jf']; omega, by simp only [c2, db, dj, bf', jf']; omega⟩,
      ⟨by decide, by decide⟩⟩
  have hchMain : ∀ i, Chamber3 (capsMain i) := fun i => by
    fin_cases i
    · exact hch_base.1
    · exact hch_base.2.1
    · exact hch_base.2.2.1
    · exact hch_base.2.2.2
    · exact ⟨by change 4 * 133442 ≤ vcJ; exact le_max_left _ _,
        by change vcJ ≤ vcB; exact le_max_right _ _⟩
  have hchZero : ∀ i, Chamber3 (capsZero i) := fun i => by
    fin_cases i
    · exact hch_base.1
    · exact hch_base.2.1
    · exact hch_base.2.2.1
    · exact hch_base.2.2.2
    · change Chamber3 (4024, 1679, 0); exact ⟨by decide, by decide⟩
  have hchCnt : ∀ i, Chamber3 (capsCnt i) := fun i => by
    fin_cases i
    · exact hch_base.1
    · exact hch_base.2.1
    · exact hch_base.2.2.1
    · exact hch_base.2.2.2
    · change Chamber3 (4, 4, 1); exact ⟨by decide, by decide⟩
  have hcoords_of (c4 : BJHCap) :
      ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 ![c0, c1, c2, c3, c4] i := by
    intro v
    refine ⟨2, ?_⟩
    change Allowed3 (bjhScale 6 c2) (Finsupp.single v 1)
    fin_cases v <;> simp [Allowed3, bjhScale, c2, db, dj, bf', jf', Finsupp.single_apply] <;> omega
  have h0_of (caps : Fin 5 → BJHCap) (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have hf_box : InBox (shape f) ⟨bf', jf', jf'⟩ := by
    refine ⟨hbf.trans (le_max_left _ _), hjf.trans (le_max_left _ _), ?_⟩
    have ht_le : (shape f).t ≤ indexDegree f := by
      change f.degreeOf 3 ≤ indexDegree f
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      have h2 : m.sum (fun i a => i.val * a) ≤ indexDegree f :=
        Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) hm
      rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at h2
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h2
      omega
    exact ht_le.trans (hjf.trans (le_max_left _ _))
  have hf_allowed : ∀ m ∈ (oldEmbedding (toGeneric f)).support, Allowed3 c0 m := by
    intro m hm
    rw [← toAlg5_toGenericField5_liftRow4To5] at hm
    have hm' : m ∈ (liftRow4To5 f).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro hc; apply hm
      change (MvPolynomial.map (algebraMap K1_13_6.GenericField GeoField)
        (MvPolynomial.map polyToGeneric (liftRow4To5 f))).coeff m = 0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
    exact allowed3Row5_liftRow4To5 hf_box m hm'
  have hQ_allowed (P : Row 4) (hP : InBox (shape P) ExpandedPrimary6970.primaryBox) :
      ∀ m ∈ (oldEmbedding (toGeneric P)).support, Allowed3 c1 m := by
    intro m hm
    rw [← toAlg5_toGenericField5_liftRow4To5] at hm
    have hm' : m ∈ (liftRow4To5 P).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro hc; apply hm
      change (MvPolynomial.map (algebraMap K1_13_6.GenericField GeoField)
        (MvPolynomial.map polyToGeneric (liftRow4To5 P))).coeff m = 0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
    exact allowed3Row5_liftRow4To5 hP m hm'
  have hG_allowed : ∀ m ∈ G.support, Allowed3 c2 m := by
    intro m hm
    have hm' : m ∈ (flowRow4To5 f).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro hc; apply hm
      change (MvPolynomial.map (algebraMap K1_13_6.GenericField GeoField)
        (MvPolynomial.map polyToGeneric (flowRow4To5 f))).coeff m = 0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
    exact allowed3Row5_mono (a := (bf', jf' + 1, 1)) (b := (db, dj, 1))
      (le_max_left _ _) le_rfl le_rfl (allowed3Row5_flowRow4To5 hf_box) m hm'
  -- Step 1: Collect active non-kept height-2 surfaces `Surfaces ⊆ (intersectionIdeal f Q₁).minimalPrimesFinset`!
  have hpt_on_J (γ : K) (hγ : γ ∈ Γ) :
      intersectionIdeal f Q₁ ≤ K1_13_6.markIdeal (extend (s γ)) := by
    rw [intersectionIdeal, Ideal.span_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγ)
    · rw [Set.mem_singleton_iff.mp hg']
      exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt (hQ₁ord γ hγ) (by omega))
  have hpt_on_G (γ : K) (hγ : γ ∈ Γ) : evalAlg5 (extend (s γ)) G = 0 := by
    change evalAlg5 (extend (s γ)) (toAlg5 (toGenericField5 (flowRow4To5 f))) = 0
    rw [evalAlg5_toAlg5, Koala6978.Jet4.evalGeneric5_toGenericField5,
      atJet_flowRow4To5, hon γ hγ, Polynomial.derivative_zero, map_zero, map_zero]
  have hpt_old (P : GeoJets) (S : Polynomial Geom) :
      evalAlg5 S (oldEmbedding P) = MvPolynomial.eval (K1_13_6_2.actualPoint S) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [evalAlg5, oldEmbedding]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      change MvPolynomial.eval (jetPoint5Alg S) (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) =
        MvPolynomial.eval (K1_13_6_2.actualPoint S) (MvPolynomial.X i)
      rw [MvPolynomial.rename_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
      rfl
  -- Active surfaces `ZP` (not in `S_keep`) and their assigned proper cut `Q_Z : GeoJets` + weight `r_Z`:
  let Surfaces : Finset (Ideal GeoJets) :=
    (intersectionIdeal f Q₁).minimalPrimesFinset.filter fun ZP =>
      ZP ∉ S_keep ∧ ∃ γ ∈ Γ, ZP ≤ K1_13_6.markIdeal (extend (s γ))
  have hZ_sep (ZP : Ideal GeoJets) (hZ : ZP ∈ Surfaces) : toGeneric (separant f) ∉ ZP := by
    obtain ⟨_, _, γ, hγ, hZle⟩ := Finset.mem_filter.mp hZ
    intro hmem
    exact hreg γ hγ (K1_13_6_1.mem_markIdeal.mp (hZle hmem))
  -- For each `ZP ∈ Surfaces`, define `(r_Z, Q_Z, isCaseI)`:
  -- Case I (`VanishesTo ZP (toGeneric Q₁) l₁`): `r_Z = l₁`, `Q_Z = toGeneric Q_Z_row` from `hcut_bad`.
  -- Case II (`¬ VanishesTo ZP (toGeneric Q₁) l₁`): `α` from `exists_minimal_proper_hasse_cut`, `r_Z = |α| ≥ 1`, `Q_Z = hasseDeriv α (toGeneric Q₁)`.
  have hZ_cut (ZP : Ideal GeoJets) (hZ : ZP ∈ Surfaces) :
      ∃ (rZ : ℕ) (QZ : GeoJets),
        1 ≤ rZ ∧ VanishesTo ZP (toGeneric Q₁) rZ ∧ QZ ∉ ZP ∧
        (∀ m ∈ (oldEmbedding QZ).support, Allowed3 c3 m) ∧
        (∀ γ ∈ Γ, ZP ≤ K1_13_6.markIdeal (extend (s γ)) → evalAlg5 (extend (s γ)) (oldEmbedding QZ) = 0) ∧
        (rZ = l₁ ∨ ∃ α : Fin 4 →₀ ℕ, α.sum (fun _ c => c) = rZ ∧ rZ < l₁ ∧ QZ = hasseDeriv α (toGeneric Q₁)) := by
    have hZf := Finset.mem_filter.mp hZ
    by_cases hv : VanishesTo ZP (toGeneric Q₁) l₁
    · obtain ⟨Qrow, hQbox, hQnot, hQon⟩ := hcut_bad ZP hZf.1 hZf.2.1 hv
      refine ⟨l₁, toGeneric Qrow, hl₁, hv, hQnot, hQ_allowed Qrow hQbox, ?_, Or.inl rfl⟩
      intro γ hγ hZM
      rw [hpt_old]
      exact K1_13_6_1.mem_markIdeal.mpr (hQon γ hγ hZM)
    · obtain ⟨α, hαlt, hαnot, hαvan, _⟩ := exists_minimal_proper_hasse_cut hv
      have hαlt' : α.sum (fun _ c => c) < l₁ := hαlt
      set rZ := α.sum fun _ c => c
      have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
      have hrZ1 : 1 ≤ rZ := by
        by_contra! h0
        have hrZ0 : rZ = 0 := by omega
        have hα0 : α = 0 := by
          ext i
          by_cases hi : i ∈ α.support
          · have hle : α i ≤ rZ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            change α i = 0; omega
          · exact Finsupp.notMem_support_iff.mp hi
        subst hα0
        rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero] at hαnot
        exact hαnot (hZmin.1.2 (Ideal.subset_span (by simp)))
      have hQZ_all : ∀ m ∈ (oldEmbedding (hasseDeriv α (toGeneric Q₁))).support, Allowed3 c3 m := by
        rw [oldEmbedding_hasseDeriv]
        exact allowed3_hasseDeriv (hQ_allowed Q₁ hQ₁box) _
      have hQZ_on (γ : K) (hγ : γ ∈ Γ) (_ : ZP ≤ K1_13_6.markIdeal (extend (s γ))) :
          evalAlg5 (extend (s γ)) (oldEmbedding (hasseDeriv α (toGeneric Q₁))) = 0 := by
        rw [hpt_old]
        have hord := Koala6978.Jet4.AlgGeo.orderAt_hasseDeriv (hQ₁ord γ hγ) α
        have hpos : 0 < l₁ - Koala6978.Jet4.AlgGeo.multiOrder α := by
          change 0 < l₁ - α.sum (fun _ c => c); omega
        have hat0 : atJet (hasseDeriv α Q₁) (extend (s γ)) = 0 := atJet_eq_zero_of_orderAt hord hpos
        have hmap_h : toGeneric (hasseDeriv α Q₁) = hasseDeriv α (toGeneric Q₁) :=
          Koala6978.Jet4.AlgGeo.hasseDeriv_map K1_13_6.genericCoeffs α Q₁
        rw [← hmap_h]
        exact K1_13_6_1.mem_markIdeal.mpr hat0
      exact ⟨rZ, hasseDeriv α (toGeneric Q₁), hrZ1, hαvan, hαnot, hQZ_all, hQZ_on,
        Or.inr ⟨α, rfl, hαlt, rfl⟩⟩
  choose rZ QZ hrZ1 hZvan hQZnot hQZall hQZon hZcases using hZ_cut
  -- Step 2: General `Surface → Graph → Curve` sum lemma valid for ANY slot-4 cap `c4`!
  have hBKK_sum (c4 : BJHCap) (hc4 : Chamber3 c4) :
      let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
      let B := capFamily6 caps
      (∑ ZP ∈ Surfaces.attach,
        (rZ ZP.1 ZP.2 : ℚ) * mixedDegree6 B (cylinder ZP.1) {2, 3, 4}) ≤
        (bjhMix caps : ℚ) / 13824 := by
    intro caps B
    have hch : ∀ i, Chamber3 (caps i) := fun i => by
      fin_cases i
      · exact hch_base.1
      · exact hch_base.2.1
      · exact hch_base.2.2.1
      · exact hch_base.2.2.2
      · exact hc4
    obtain ⟨hregQ, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hproper₁
    have hregf : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f))) := by
      apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
      exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne
        (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero)
    have hJ0dim : DimLE J0 4 := K1_13_6_2_4.dim_le_after_section hregf K1_13_6_2_4.ambient_dim
    have hJ1dim : DimLE J1 3 := K1_13_6_2_4.dim_le_after_section hregQ hJ0dim
    have hcomp : ∀ ZP ∈ Surfaces.attach,
        ∃ hc : J1.IsMinimalPrime (cylinder ZP.1),
          (rZ ZP.1 ZP.2 : ℕ∞) ≤ LengthAt J1 (cylinder ZP.1) hc.isPrime := by
      intro ZP _
      have hZmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp ZP.2).1
      obtain ⟨_, hc, hl⟩ := hAlg ZP.1 hZmin
      exact ⟨hc, (cycleLength_intersection_ge_of_vanishesTo hf hproper₁ hZmin (hZvan ZP.1 ZP.2)).trans hl⟩
    have hinj : Set.InjOn (fun ZP : {x // x ∈ Surfaces} => cylinder ZP.1) (Surfaces.attach : Set _) :=
      fun a _ b _ h => Subtype.ext (K1_13_6_2_4.cylinder_injective h)
    have hs := cycleComparison6 B (h0_of caps) (hcoords_of c4) J1 {2, 3, 4} hJ1dim
      Surfaces.attach (fun ZP => cylinder ZP.1) (fun ZP => rZ ZP.1 ZP.2) hinj hcomp
    have hcutQ := properCut6 B (h0_of caps) J0 {2, 3, 4} 1 (by decide) hJ0dim
      (oldEmbedding (toGeneric Q₁))
      (fun k _ hk => pow_support_cap6 (hQ_allowed Q₁ hQ₁box) k hk) hregQ
    have hcutf := properCut6 B (h0_of caps) ⊥ {1, 2, 3, 4} 0 (by decide)
      K1_13_6_2_4.ambient_dim (oldEmbedding (toGeneric f))
      (fun k _ hk => pow_support_cap6 hf_allowed k hk) hregf
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    rw [hall] at hcutf
    have hab : mixedDegree6 B ⊥ Finset.univ ≤ (bjhMix caps : ℚ) / 13824 :=
      (le_div_iff₀ (by norm_num : (0 : ℚ) < 13824)).mpr (by linarith [ambient_budget6 caps hch])
    exact (hs.trans (hcutQ.trans hcutf)).trans hab
  -- Step 3: For each `ZP ∈ Surfaces`, push `cylinder ZP → Graphs(ZP) → Curves(ZP)`!
  -- Collect active 1D curves `(ZP, S, C)` partitioned into `Curves_main` (weighted by `denom`) and `Curves_zero` (cut to 0D by `∂^β Q₁`)!
  let Graphs (ZP : Ideal GeoJets) : Finset (Ideal GeoJets5Alg) :=
    (sectionIdeal (cylinder ZP) G).minimalPrimesFinset.filter fun S =>
      oldEmbedding (toGeneric (separant f)) ∉ S
  let Curves (ZP : {x // x ∈ Surfaces}) (S : Ideal GeoJets5Alg) : Finset (Ideal GeoJets5Alg) :=
    (sectionIdeal S (oldEmbedding (QZ ZP.1 ZP.2))).minimalPrimesFinset.filter fun C =>
      ∃ γ ∈ Γ, C ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  -- For any `C ∈ Curves ZP S`, split into `IsMain ZP C` (`VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ ∨ rZ ZP = l₁`) vs `¬ IsMain ZP C`!
  let IsMain (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : Prop :=
    rZ ZP.1 ZP.2 = l₁ ∨ VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁
  let wCurve (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : ℕ :=
    if rZ ZP.1 ZP.2 = l₁ then 1 else if VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ then l₁ - rZ ZP.1 ZP.2 else 1
  have hfiber_bound (c4 : BJHCap) (ZP : {x // x ∈ Surfaces}) :
      let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
      let B := capFamily6 caps
      ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S, (wCurve ZP C : ℚ) * mixedDegree6 B C {4} ≤
        mixedDegree6 B (cylinder ZP.1) {2, 3, 4} := by
    intro caps B
    have hZmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp ZP.2).1
    obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hproper₁
    obtain ⟨hZdim, hcZ, _⟩ := hAlg ZP.1 hZmin
    have hcylP : (cylinder ZP.1).IsPrime := hcZ.isPrime
    have hGnot : G ∉ cylinder ZP.1 := flowRow4To5_not_mem_cylinder (hZ_sep ZP.1 ZP.2)
    have hGstep := divisorBound6 B (h0_of caps) (hcoords_of c4) (cylinder ZP.1) {3, 4} 2 hcylP
      (by decide) hZdim G (fun k _ hk => pow_support_cap6 hG_allowed k hk) hGnot
      (Graphs ZP.1) id (fun _ => 1) (Set.injOn_id _) (fun S hS => by
        have hSmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hS).1
        exact ⟨hSmin, K1_13_6_2_4.one_le_length hSmin⟩)
    simp only [Nat.cast_one, one_mul, id_eq] at hGstep
    refine (Finset.sum_le_sum fun S hS => ?_).trans hGstep
    have hSf := Finset.mem_filter.mp hS
    have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1
    have hSdim : OfDim S 2 := K1_13_6_2_4_5.dim_after_proper_cut hcylP hZdim hGnot hSmin
    have hcomap : S.comap oldEmbedding = ZP.1 :=
      comap_graph_eq hZmin.isPrime rfl hZdim (hZ_sep ZP.1 ZP.2) hSmin hSf.2
    have hQZnotS : oldEmbedding (QZ ZP.1 ZP.2) ∉ S := fun hm => by
      have hm' : QZ ZP.1 ZP.2 ∈ S.comap oldEmbedding := hm
      rw [hcomap] at hm'
      exact hQZnot ZP.1 ZP.2 hm'
    exact divisorBound6 B (h0_of caps) (hcoords_of c4) S {4} 3 hSmin.isPrime (by decide) hSdim
      (oldEmbedding (QZ ZP.1 ZP.2)) (fun k _ hk => pow_support_cap6 (hQZall ZP.1 ZP.2) k hk) hQZnotS
      (Curves ZP S) id (wCurve ZP) (Set.injOn_id _) (fun C hC => by
        have hCmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
        refine ⟨hCmin, ?_⟩
        unfold wCurve
        split_ifs with hr hvan
        · exact K1_13_6_2_4.one_le_length hCmin
        · rcases hZcases ZP.1 ZP.2 with hr' | ⟨α, hαsum, _, hQeq⟩
          · exact (hr hr').elim
          · have hvanQZ : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) (l₁ - rZ ZP.1 ZP.2) := by
              rw [hQeq, oldEmbedding_hasseDeriv]
              have hsum_eq : (α.mapDomain Fin.castSucc).sum (fun _ c => c) = rZ ZP.1 ZP.2 := by
                rw [← hαsum, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
              rw [← hsum_eq]
              exact hasseDeriv_comp_vanishesTo hvan _
            have _ : S.IsPrime := hSmin.isPrime
            have _ : C.IsPrime := hCmin.isPrime
            exact principalCut_cycleLength_ge hQZnotS hCmin (mem_maximalIdeal_pow_of_vanishesTo hvanQZ)
        · exact K1_13_6_2_4.one_le_length hCmin)
  -- Step 4: Cover `Γ` by `hit ZP S C` over all `(ZP, S, C)`, split into `IsMain` vs `¬ IsMain`, and sum!
  let hit (C : Ideal GeoJets5Alg) : Finset K :=
    Γ.filter fun γ => C ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  let AllTriples := Surfaces.attach.sigma fun ZP => (Graphs ZP.1).sigma fun S => Curves ZP S
  let MainTriples := AllTriples.filter fun T => IsMain T.1 T.2.2
  let ZeroTriples := AllTriples.filter fun T => ¬ IsMain T.1 T.2.2
  have hcover_Γ : Γ ⊆ AllTriples.biUnion fun T => hit T.2.2 := by
    intro γ hγ
    have hM := hpt_on_J γ hγ
    have _ : (K1_13_6.markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
    obtain ⟨ZP, hZmin, hZM⟩ := Ideal.exists_minimalPrimes_le hM
    have hZnotkeep : ZP ∉ S_keep := fun hk => hnot_keep γ hγ ZP hk hZM
    have hZmem : ZP ∈ Surfaces :=
      Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hZmin, hZnotkeep, γ, hγ, hZM⟩
    let ZP' : {x // x ∈ Surfaces} := ⟨ZP, hZmem⟩
    have hcyl_le : cylinder ZP ≤ pointIdeal (jetPoint5Alg (extend (s γ))) := by
      rw [cylinder, Ideal.map_le_iff_le_comap]
      intro g hg
      change evalAlg5 (extend (s γ)) (oldEmbedding g) = 0
      rw [hpt_old]; exact hZM hg
    have _ : (pointIdeal (jetPoint5Alg (extend (s γ)))).IsPrime := RingHom.ker_isPrime _
    have hG_le : sectionIdeal (cylinder ZP) G ≤ pointIdeal (jetPoint5Alg (extend (s γ))) :=
      sup_le hcyl_le ((Ideal.span_singleton_le_iff_mem _).mpr (hpt_on_G γ hγ))
    obtain ⟨S, hSmin, hSM⟩ := Ideal.exists_minimalPrimes_le hG_le
    have hsepS : oldEmbedding (toGeneric (separant f)) ∉ S := by
      intro hm
      have h0 : evalAlg5 (extend (s γ)) (oldEmbedding (toGeneric (separant f))) = 0 := hSM hm
      rw [hpt_old] at h0
      exact hreg γ hγ (K1_13_6_1.mem_markIdeal.mp h0)
    have hSmem : S ∈ Graphs ZP :=
      Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hSmin, hsepS⟩
    have hQ_le : sectionIdeal S (oldEmbedding (QZ ZP hZmem)) ≤ pointIdeal (jetPoint5Alg (extend (s γ))) :=
      sup_le hSM ((Ideal.span_singleton_le_iff_mem _).mpr (hQZon ZP hZmem γ hγ hZM))
    obtain ⟨C, hCmin, hCM⟩ := Ideal.exists_minimalPrimes_le hQ_le
    have hCmem : C ∈ Curves ZP' S :=
      Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, γ, hγ, hCM⟩
    refine Finset.mem_biUnion.mpr ⟨⟨ZP', ⟨S, C⟩⟩, ?_, Finset.mem_filter.mpr ⟨hγ, hCM⟩⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hSmem, hCmem⟩⟩
  -- Properties of any triple `T = ⟨ZP, ⟨S, C⟩⟩ ∈ AllTriples`: `C` is prime, `OfDim C 1`!
  have hT_dim (T : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg)
      (hT : T ∈ AllTriples) : T.2.2.IsPrime ∧ OfDim T.2.2 1 := by
    have h1 := Finset.mem_sigma.mp hT
    have h2 := Finset.mem_sigma.mp h1.2
    have hSf := Finset.mem_filter.mp h2.1
    have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1
    have hCmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp h2.2).1
    have hZmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp T.1.2).1
    obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hproper₁
    obtain ⟨hZdim, hcZ, _⟩ := hAlg T.1.1 hZmin
    have hGnot : G ∉ cylinder T.1.1 := flowRow4To5_not_mem_cylinder (hZ_sep T.1.1 T.1.2)
    have hSdim : OfDim T.2.1 2 := K1_13_6_2_4_5.dim_after_proper_cut hcZ.isPrime hZdim hGnot hSmin
    have hcomap := comap_graph_eq hZmin.isPrime rfl hZdim (hZ_sep T.1.1 T.1.2) hSmin hSf.2
    have hQnot : oldEmbedding (QZ T.1.1 T.1.2) ∉ T.2.1 := fun hm => by
      have hm' : QZ T.1.1 T.1.2 ∈ T.2.1.comap oldEmbedding := hm
      rw [hcomap] at hm'
      exact hQZnot T.1.1 T.1.2 hm'
    exact ⟨hCmin.isPrime, K1_13_6_2_4_5.dim_after_proper_cut hSmin.isPrime hSdim hQnot hCmin⟩
  -- For any `T ∈ ZeroTriples`, `¬ VanishesTo C Q₁ l₁` gives a 0D cut in `capsZero` (`≤ mixedDegree6 (capFamily6 capsZero) C {4}`)!
  have hZero_card (T : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg)
      (hT : T ∈ ZeroTriples) :
      ((hit T.2.2).card : ℚ) ≤ mixedDegree6 (capFamily6 capsZero) T.2.2 {4} := by
    have hTf := Finset.mem_filter.mp hT
    obtain ⟨hCp, hCdim⟩ := hT_dim T hTf.1
    have hnotvan : ¬ VanishesTo T.2.2 (oldEmbedding (toGeneric Q₁)) l₁ := fun hv => hTf.2 (Or.inr hv)
    obtain ⟨α, hαlt, hαnot, _⟩ := Koala6978.Jet4.AlgGeo.exists_proper_hasse_cut hCp hnotvan
    let pts := (hit T.2.2).image fun γ => jetPoint5Alg (extend (s γ))
    have hinj : Set.InjOn (fun γ => jetPoint5Alg (extend (s γ))) ((hit T.2.2) : Set K) :=
      (Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono (Finset.filter_subset _ _)
    have hcard : pts.card = (hit T.2.2).card := Finset.card_image_of_injOn hinj
    rw [← hcard]
    refine point_bound6_cut (hcoords_of (4024, 1679, 0)) hCp hCdim pts (fun z hz => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hγ).2) (hasseDeriv α (oldEmbedding (toGeneric Q₁)))
      (allowed3_hasseDeriv (hQ_allowed Q₁ hQ₁box) α) hαnot (fun z hz => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
        have hγΓ := (Finset.mem_filter.mp hγ).1
        by_cases hα4 : α (4 : Fin 5) = 0
        · let α4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![α 0, α 1, α 2, α 3]
          have hαeq : α4.mapDomain Fin.castSucc = α := by
            ext i; fin_cases i
            · exact mapDomain_castSucc_apply α4 0
            · exact mapDomain_castSucc_apply α4 1
            · exact mapDomain_castSucc_apply α4 2
            · exact mapDomain_castSucc_apply α4 3
            · change (α4.mapDomain Fin.castSucc) (4 : Fin 5) = α (4 : Fin 5)
              rw [mapDomain_castSucc_last]; exact hα4.symm
          have hα4lt : α4.sum (fun _ c => c) < l₁ := by
            have hlt' : α.sum (fun _ c => c) < l₁ := hαlt
            have hsum_eq : (α4.mapDomain Fin.castSucc).sum (fun _ c => c) = α4.sum (fun _ c => c) :=
              Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
            rw [hαeq] at hsum_eq
            exact hsum_eq ▸ hlt'
          have hcomm : hasseDeriv α (oldEmbedding (toGeneric Q₁)) =
              oldEmbedding (toGeneric (hasseDeriv α4 Q₁)) := by
            rw [← hαeq, ← oldEmbedding_hasseDeriv]
            congr 1
            exact (Koala6978.Jet4.AlgGeo.hasseDeriv_map K1_13_6.genericCoeffs α4 Q₁).symm
          change evalAlg5 (extend (s γ)) (hasseDeriv α (oldEmbedding (toGeneric Q₁))) = 0
          rw [hcomm, hpt_old]
          have hord := Koala6978.Jet4.AlgGeo.orderAt_hasseDeriv (hQ₁ord γ hγΓ) α4
          have hpos : 0 < l₁ - Koala6978.Jet4.AlgGeo.multiOrder α4 := by
            change 0 < l₁ - α4.sum (fun _ c => c); omega
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt hord hpos)
        · exfalso; apply hαnot
          have h0 : hasseDeriv α (oldEmbedding (toGeneric Q₁)) = 0 := by
            ext m
            rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, MvPolynomial.coeff_zero]
            have hc0 : (oldEmbedding (toGeneric Q₁)).coeff (m + α) = 0 := by
              by_contra hne
              obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (support_rename_castSucc_subset _
                (MvPolynomial.mem_support_iff.mpr hne))
              have := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
              simp [Finsupp.add_apply, mapDomain_castSucc_last] at this
              omega
            rw [hc0, mul_zero]; rfl
          rw [h0]; exact T.2.2.zero_mem)
  -- And for any `T ∈ MainTriples`:
  --   1. `1 ≤ mixedDegree6 (capFamily6 capsCnt) C {4}` (since `hit C` is nonempty!)
  --   2. `46221 * (hit C).card ≤ 82482 * (mixedDegree6 (capFamily6 capsMain) C {4}) + 46221` via `nodeCapacity_count_77` + `valueCut5 133442`!
  --   3. `denom ≤ rZ ZP * wCurve ZP C`!
  have hMain_bound (T : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg)
      (hT : T ∈ MainTriples) :
      denom ≤ rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 ∧
      (1 : ℚ) ≤ mixedDegree6 (capFamily6 capsCnt) T.2.2 {4} ∧
      (incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ) ≤
        (errors6977 : ℚ) * mixedDegree6 (capFamily6 capsMain) T.2.2 {4} + (incidenceGap6977 : ℚ) := by
    have hTf := Finset.mem_filter.mp hT
    obtain ⟨hCp, hCdim⟩ := hT_dim T hTf.1
    have hwt : denom ≤ rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 := by
      unfold wCurve denom
      split_ifs with hr hvan
      · rw [hr, mul_one]; omega
      · have hr1 := hrZ1 T.1.1 T.1.2
        rcases hZcases T.1.1 T.1.2 with hr' | ⟨_, _, hrlt, _⟩
        · exact (hr hr').elim
        · set a := rZ T.1.1 T.1.2
          set b := l₁ - a
          have hb1 : 1 ≤ b := by omega
          have hab : a + b = l₁ := by omega
          have hmul : l₁ - 1 ≤ a * b := by
            have h1 : (a - 1) ≤ (a - 1) * b := Nat.le_mul_of_pos_right _ hb1
            have h2 : (a - 1) * b + b = a * b := by
              rw [show (a - 1) * b + b = (a - 1 + 1) * b by ring, Nat.sub_add_cancel hr1]
            omega
          have hpos : 1 ≤ a * b := Nat.mul_pos hr1 hb1
          omega
      · exfalso
        rcases hTf.2 with hr' | hv'
        · exact hr hr'
        · exact hvan hv'
    have hne : (hit T.2.2).Nonempty := by
      have h2 := Finset.mem_sigma.mp (Finset.mem_sigma.mp hTf.1).2
      obtain ⟨γ, hγ, hCM⟩ := (Finset.mem_filter.mp h2.2).2
      exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, hCM⟩⟩
    have hcnt1 : (1 : ℚ) ≤ mixedDegree6 (capFamily6 capsCnt) T.2.2 {4} := by
      obtain ⟨γ₀, hγ₀⟩ := hne
      have hb := point_bound6_local (hcoords_of (4, 4, 1)) (fun v => by
        fin_cases v <;> simp [capsCnt, Allowed3]) hCp hCdim {jetPoint5Alg (extend (s γ₀))}
        (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact (Finset.mem_filter.mp hγ₀).2)
        (Or.inl (by simp))
      simpa using hb
    have hmain_c : (incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ) ≤
        (errors6977 : ℚ) * mixedDegree6 (capFamily6 capsMain) T.2.2 {4} + (incidenceGap6977 : ℚ) := by
      set d_q : ℚ := mixedDegree6 (capFamily6 capsMain) T.2.2 {4}
      have hd_nn : 0 ≤ d_q := mixedDegree6_nonneg _ (h0_of capsMain) _ _
        (by rw [Finset.card_singleton]; exact hCdim.le)
      let d_nat : ℕ := Int.toNat ⌊d_q⌋
      have hd_le_q : (d_nat : ℚ) ≤ d_q := by
        have h1 : (0 : ℤ) ≤ ⌊d_q⌋ := Int.floor_nonneg.mpr hd_nn
        have h2 : ((d_nat : ℕ) : ℤ) = ⌊d_q⌋ := Int.toNat_of_nonneg h1
        calc (d_nat : ℚ) = ((⌊d_q⌋ : ℤ) : ℚ) := by exact_mod_cast h2
          _ ≤ d_q := Int.floor_le d_q
      have hnc : NodeCapacity w (hit T.2.2) s d_nat := by
        let pers : Finset I := Finset.univ.filter fun i => ∀ γ ∈ hit T.2.2, (s γ).eval (node i) = w i
        refine ⟨pers, fun i hi γ hγ => (Finset.mem_filter.mp hi).2 γ hγ, fun i hi => ?_⟩
        have hex : ∃ γ₁ ∈ hit T.2.2, (s γ₁).eval (node i) ≠ w i := by
          by_contra! hall
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        obtain ⟨γ₁, hγ₁, hmiss⟩ := hex
        let U := (hit T.2.2).filter fun γ => (s γ).eval (node i) = w i
        let pts := U.image fun γ => jetPoint5Alg (extend (s γ))
        have hinj : Set.InjOn (fun γ => jetPoint5Alg (extend (s γ))) (U : Set K) :=
          (Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        have hcard : pts.card = U.card := Finset.card_image_of_injOn hinj
        have hF_pos : 1 ≤ (flowRow4To5 f).totalDegree := by
          obtain ⟨γ₀, hγ₀⟩ := hne
          have hγ₀Γ := (Finset.mem_filter.mp hγ₀).1
          have hsep_ne : separant5 (flowRow4To5 f) ≠ 0 := fun h0 =>
            regularAt5_flowRow4To5 (hreg γ₀ hγ₀Γ) (by rw [h0]; simp [atJet])
          obtain ⟨m, hm_supp⟩ := MvPolynomial.support_nonempty.mpr hsep_ne
          have hm' : m + Finsupp.single (4 : Fin 5) 1 ∈ (flowRow4To5 f).support := by
            rw [MvPolynomial.mem_support_iff] at hm_supp ⊢
            rw [separant5, MvPolynomial.coeff_pderiv] at hm_supp
            intro hc; exact hm_supp (by rw [hc, zero_mul])
          have hle := MvPolynomial.le_totalDegree hm'
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at hle
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
          omega
        let D : GeoJets5Alg := toAlg5 (valueCut5 133442 (flowRow4To5 f) (node i) (w i))
        have hDeval' : ∀ S : Polynomial K, S.natDegree < 133442 →
            atJet (flowRow4To5 f) (extend S) = 0 → RegularAt5 (flowRow4To5 f) (extend S) →
            (evalAlg5 (extend S) D = 0 ↔ S.eval (node i) = w i) := by
          intro S hS hvan hrg
          have h1 : evalAlg5 (extend S) D =
              genericToAlg (evalGeneric5 (extend S) (valueCut5 133442 (flowRow4To5 f) (node i) (w i))) :=
            evalAlg5_toAlg5 _ _
          rw [h1, map_eq_zero_iff _ genericToAlg_injective]
          exact evalGeneric5_valueCut5_iff (by decide : 133442 ≤ K1.p) (flowRow4To5 f)
            (node i) (w i) S hS hvan hrg
        have hDall : ∀ m ∈ D.support, Allowed3 (capsMain 4) m := by
          intro m hm'
          have hdb1 : 1 ≤ db := by simp only [db, bf']; omega
          have hdj4 : 4 ≤ dj := by simp only [dj, jf']; omega
          have hallow := allowed3_valueCut5 (L := 133442) (by decide) hdb1 hdj4
            (allowed3Row5_mono (a := (bf', jf' + 1, 1)) (b := (db, dj, 1))
              (le_max_left _ _) le_rfl le_rfl (allowed3Row5_flowRow4To5 hf_box))
            (node i) (w i) m hm'
          exact allowed3_mono (a := (1 + 2 * 133442 * (db - 1), max 4 (133442 * (2 * dj - 7)), 133442))
            (b := (vcB, vcJ, 133442)) (le_max_left _ _) (by
              exact max_le ((by decide : 4 ≤ 4 * 133442).trans (le_max_left _ _)) (le_max_right _ _))
            le_rfl hallow
        have hDnot : D ∉ T.2.2 := by
          intro hmem
          have h0 : evalAlg5 (extend (s γ₁)) D = 0 := (Finset.mem_filter.mp hγ₁).2 hmem
          have hγ₁Γ := (Finset.mem_filter.mp hγ₁).1
          exact hmiss ((hDeval' (s γ₁) (Nat.lt_succ_of_le ((hm.degree γ₁ hγ₁Γ).trans (by decide : bankDegree6977 ≤ 133441)))
            (by rw [atJet_flowRow4To5, hon γ₁ hγ₁Γ, Polynomial.derivative_zero])
            (regularAt5_flowRow4To5 (hreg γ₁ hγ₁Γ))).mp h0)
        have hDvan : ∀ z ∈ pts, MvPolynomial.eval z D = 0 := by
          intro z hz
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          have hγf := Finset.mem_filter.mp hγ
          have hγΓ := (Finset.mem_filter.mp hγf.1).1
          exact (hDeval' (s γ) (Nat.lt_succ_of_le ((hm.degree γ hγΓ).trans (by decide : bankDegree6977 ≤ 133441)))
            (by rw [atJet_flowRow4To5, hon γ hγΓ, Polynomial.derivative_zero])
            (regularAt5_flowRow4To5 (hreg γ hγΓ))).mpr hγf.2
        have hpb := point_bound6_cut (hcoords_of (vcB, vcJ, 133442)) hCp hCdim pts
          (fun z hz => by
            obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
          D hDall hDnot hDvan
        rw [hcard] at hpb
        have hle_fl : (U.card : ℤ) ≤ ⌊d_q⌋ := Int.le_floor.mpr (by exact_mod_cast hpb)
        exact Int.ofNat_le.mp (hle_fl.trans (le_of_eq (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hd_nn)).symm))
      have hcnt := nodeCapacity_count_77 (hm.mono (Finset.filter_subset _ _)) hnc
      have hcntQ : (incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ) ≤
          (errors6977 : ℚ) * (d_nat : ℚ) + (incidenceGap6977 : ℚ) := by exact_mod_cast hcnt
      nlinarith [hd_le_q]
    exact ⟨hwt, hcnt1, hmain_c⟩
  -- Step 5: Assemble the final sum over `MainTriples` + `ZeroTriples`!
  have hsum_all (c4 : BJHCap) (hc4 : Chamber3 c4) :
      ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
        mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) T.2.2 {4} ≤
        (bjhMix ![c0, c1, c2, c3, c4] : ℚ) / 13824 := by
    have hsig : ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
          mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) T.2.2 {4} =
        ∑ ZP ∈ Surfaces.attach, (rZ ZP.1 ZP.2 : ℚ) *
          ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
            (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) C {4} := by
      dsimp only [AllTriples]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun ZP _ => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => by ring
    rw [hsig]
    refine (Finset.sum_le_sum fun ZP _ => mul_le_mul_of_nonneg_left (hfiber_bound c4 ZP)
      (Nat.cast_nonneg _)).trans (hBKK_sum c4 hc4)
  have hQ_final :
      ((13824 * denom * incidenceGap6977 * Γ.card : ℕ) : ℚ) ≤
        ((errors6977 * bjhMix capsMain + incidenceGap6977 * bjhMix capsCnt +
          denom * incidenceGap6977 * bjhMix capsZero : ℕ) : ℚ) := by
    have hcard_split : (Γ.card : ℚ) ≤
        (∑ T ∈ MainTriples, ((hit T.2.2).card : ℚ)) +
        ∑ T ∈ ZeroTriples, ((hit T.2.2).card : ℚ) := by
      have h1 : Γ.card ≤ ∑ T ∈ AllTriples, (hit T.2.2).card :=
        (Finset.card_le_card hcover_Γ).trans Finset.card_biUnion_le
      have h2 : ∑ T ∈ AllTriples, (hit T.2.2).card =
          (∑ T ∈ MainTriples, (hit T.2.2).card) + ∑ T ∈ ZeroTriples, (hit T.2.2).card :=
        (Finset.sum_filter_add_sum_filter_not AllTriples (fun T => IsMain T.1 T.2.2) _).symm
      rw [h2] at h1
      exact_mod_cast h1
    have hMain_sum :
        (denom : ℚ) * (incidenceGap6977 : ℚ) * (∑ T ∈ MainTriples, ((hit T.2.2).card : ℚ)) ≤
          (errors6977 : ℚ) * ((bjhMix capsMain : ℚ) / 13824) +
          (incidenceGap6977 : ℚ) * ((bjhMix capsCnt : ℚ) / 13824) := by
      have hstep :
          (denom : ℚ) * (incidenceGap6977 : ℚ) * (∑ T ∈ MainTriples, ((hit T.2.2).card : ℚ)) ≤
            (errors6977 : ℚ) * (∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
              mixedDegree6 (capFamily6 capsMain) T.2.2 {4}) +
            (incidenceGap6977 : ℚ) * (∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
              mixedDegree6 (capFamily6 capsCnt) T.2.2 {4}) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨hwt, hcnt1, hmc⟩ := hMain_bound T hT
        have hwtQ : (denom : ℚ) ≤ (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) := by exact_mod_cast hwt
        have hdimT : DimLE T.2.2 ({4} : Finset (Fin 5)).card := by
          rw [Finset.card_singleton]; exact (hT_dim T (Finset.mem_filter.mp hT).1).2.le
        have hnn1 : 0 ≤ mixedDegree6 (capFamily6 capsMain) T.2.2 {4} :=
          mixedDegree6_nonneg _ (h0_of capsMain) _ _ hdimT
        have hnn2 : 0 ≤ mixedDegree6 (capFamily6 capsCnt) T.2.2 {4} :=
          mixedDegree6_nonneg _ (h0_of capsCnt) _ _ hdimT
        have hden_nn : (0 : ℚ) ≤ denom := Nat.cast_nonneg _
        have hgap_nn : (0 : ℚ) ≤ incidenceGap6977 := Nat.cast_nonneg _
        have herr_nn : (0 : ℚ) ≤ errors6977 := Nat.cast_nonneg _
        calc (denom : ℚ) * (incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ)
            = (denom : ℚ) * ((incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ)) := by ring
          _ ≤ (denom : ℚ) * ((errors6977 : ℚ) * mixedDegree6 (capFamily6 capsMain) T.2.2 {4} +
                (incidenceGap6977 : ℚ)) := mul_le_mul_of_nonneg_left hmc hden_nn
          _ ≤ (denom : ℚ) * ((errors6977 : ℚ) * mixedDegree6 (capFamily6 capsMain) T.2.2 {4} +
                (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 capsCnt) T.2.2 {4}) := by
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hden_nn
              nlinarith [hcnt1, hgap_nn]
          _ ≤ (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
                ((errors6977 : ℚ) * mixedDegree6 (capFamily6 capsMain) T.2.2 {4} +
                (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 capsCnt) T.2.2 {4}) :=
              mul_le_mul_of_nonneg_right hwtQ (add_nonneg (mul_nonneg herr_nn hnn1) (mul_nonneg hgap_nn hnn2))
          _ = _ := by ring
      have hsubM (c4 : BJHCap) :
          ∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) T.2.2 {4} ≤
          ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) T.2.2 {4} :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ =>
          mul_nonneg (by positivity)
            (mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim T hT).2.le))
      have hm1 := (hsubM (vcB, vcJ, 133442)).trans (hsum_all (vcB, vcJ, 133442) (hchMain 4))
      have hm2 := (hsubM (4, 4, 1)).trans (hsum_all (4, 4, 1) (hchCnt 4))
      have herr_nn : (0 : ℚ) ≤ errors6977 := Nat.cast_nonneg _
      have hgap_nn : (0 : ℚ) ≤ incidenceGap6977 := Nat.cast_nonneg _
      exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hm1 herr_nn)
        (mul_le_mul_of_nonneg_left hm2 hgap_nn))
    have hZero_sum :
        (∑ T ∈ ZeroTriples, ((hit T.2.2).card : ℚ)) ≤ (bjhMix capsZero : ℚ) / 13824 := by
      calc (∑ T ∈ ZeroTriples, ((hit T.2.2).card : ℚ))
          ≤ ∑ T ∈ ZeroTriples, (1 : ℚ) * mixedDegree6 (capFamily6 capsZero) T.2.2 {4} := by
            refine Finset.sum_le_sum fun T hT => ?_
            rw [one_mul]; exact hZero_card T hT
        _ ≤ ∑ T ∈ ZeroTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
              mixedDegree6 (capFamily6 capsZero) T.2.2 {4} := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hge1 : (1 : ℚ) ≤ (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) := by
              have h1 := hrZ1 T.1.1 T.1.2
              have h2 : 1 ≤ wCurve T.1 T.2.2 := by
                unfold wCurve; split_ifs with h1' h2'
                · exact le_rfl
                · exfalso; exact (Finset.mem_filter.mp hT).2 (Or.inr h2')
                · exact le_rfl
              exact_mod_cast Nat.mul_pos h1 h2
            exact mul_le_mul_of_nonneg_right hge1
              (mixedDegree6_nonneg _ (h0_of capsZero) _ _
                (by rw [Finset.card_singleton]; exact (hT_dim T (Finset.mem_filter.mp hT).1).2.le))
        _ ≤ ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
              mixedDegree6 (capFamily6 capsZero) T.2.2 {4} :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ =>
              mul_nonneg (by positivity)
                (mixedDegree6_nonneg _ (h0_of capsZero) _ _
                  (by rw [Finset.card_singleton]; exact (hT_dim T hT).2.le))
        _ ≤ (bjhMix capsZero : ℚ) / 13824 := hsum_all (4024, 1679, 0) (hchZero 4)
    push_cast
    nlinarith [hcard_split, hMain_sum, hZero_sum]
  exact_mod_cast hQ_final

end
end BKK4Cut5D

/-! ## Section 4A: `Subcase 2c` Convex Cap, `O(1)` `fastBoxUB`, & `QTree77` Certificates -/

section Subcase2cCert

open Finset K1_13
open scoped BigOperators

/-- 2-slope superadditive convex cap for `Subcase 2c` under `w = 2b + 10j + 28t` (`W_max = 986`):
    `243e12 * w` for `w ≤ 750`, and `243e12 * 750 + 373e12 * (w - 750)` for `w > 750`. -/
def convexCap77 (w : ℕ) : ℕ :=
  if w ≤ 750 then 243000000000000 * w
  else 243000000000000 * 750 + 373000000000000 * (w - 750)

theorem convexCap77_zero : convexCap77 0 = 0 := rfl

theorem convexCap77_mono {a b : ℕ} (h : a ≤ b) : convexCap77 a ≤ convexCap77 b := by
  unfold convexCap77
  split_ifs <;> omega

theorem convexCap77_superadd (a b : ℕ) :
    convexCap77 a + convexCap77 b ≤ convexCap77 (a + b) := by
  unfold convexCap77
  split_ifs <;> omega

theorem sum_convexCap77_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ i ∈ s, convexCap77 (f i) ≤ convexCap77 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [convexCap77_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nat.add_le_add_left ih _).trans (convexCap77_superadd _ _)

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

private def s1Nat (n : ℕ) : ℕ := n * (n - 1) / 2
private def s2Nat (n : ℕ) : ℕ := n * (n - 1) * (2 * n - 1) / 6
private def s3Nat (n : ℕ) : ℕ := let s := n * (n - 1) / 2; s * s

private theorem s1Nat_eq (n : ℕ) : (s1Nat n : ℤ) = s1Z n := by
  unfold s1Nat s1Z
  cases n with
  | zero => simp
  | succ k =>
    have h2 : 2 ∣ (k + 1) * k := (Nat.even_mul_pred_self (k + 1)).two_dvd
    obtain ⟨q, hq⟩ := h2
    have hqz : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) = 2 * (q : ℤ) := by
      have : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [this]; exact_mod_cast hq
    rw [show k + 1 - 1 = k from rfl, hq, Nat.mul_div_cancel_left q (by decide : 0 < 2),
      hqz, Int.mul_ediv_cancel_left _ (by decide)]

private theorem s2Nat_eq (n : ℕ) : (s2Nat n : ℤ) = s2Z n := by
  unfold s2Nat s2Z
  have h6n : ∀ m : ℕ, 6 ∣ m * (m - 1) * (2 * m - 1) := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      rcases k with _ | k'
      · exact ⟨0, rfl⟩
      · obtain ⟨q, hq⟩ := ih
        refine ⟨q + (k' + 1) * (k' + 1), ?_⟩
        have hstep : (k' + 2) * (k' + 1) * (2 * (k' + 2) - 1) =
            (k' + 1) * k' * (2 * (k' + 1) - 1) + 6 * ((k' + 1) * (k' + 1)) := by
          have e1 : 2 * (k' + 2) - 1 = 2 * k' + 3 := by omega
          have e2 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
          rw [e1, e2]; ring
        have hq' : (k' + 1) * k' * (2 * (k' + 1) - 1) = 6 * q := hq
        change (k' + 2) * (k' + 1) * (2 * (k' + 2) - 1) = 6 * (q + (k' + 1) * (k' + 1))
        rw [hstep, hq']; ring
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨q, hq⟩ := h6n (k + 1)
    have hq' : (k + 1) * k * (2 * (k + 1) - 1) = 6 * q := hq
    have hqz : (((k + 1 : ℕ) : ℤ) - 1) * ((k + 1 : ℕ) : ℤ) * (2 * ((k + 1 : ℕ) : ℤ) - 1) = 6 * (q : ℤ) := by
      have h1 : ((2 * (k + 1) - 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) - 1 := by omega
      have h2 : (((k + 1) * k * (2 * (k + 1) - 1) : ℕ) : ℤ) = ((6 * q : ℕ) : ℤ) :=
        congrArg (Nat.cast : ℕ → ℤ) hq'
      push_cast at h2; rw [h1] at h2
      have hk1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
      rw [hk1, mul_comm (k : ℤ) ((k + 1 : ℕ) : ℤ)]; exact h2
    change (((k + 1) * k * (2 * (k + 1) - 1) / 6 : ℕ) : ℤ) = _
    rw [hq', Nat.mul_div_cancel_left q (by decide : 0 < 6)]
    rw [hqz, Int.mul_ediv_cancel_left _ (by decide)]

private theorem s3Nat_eq (n : ℕ) : (s3Nat n : ℤ) = s3Z n := by
  have h1 := s1Nat_eq n
  change ((s1Nat n * s1Nat n : ℕ) : ℤ) = s1Z n * s1Z n
  rw [Nat.cast_mul, h1]

/-- 100% Pure-`Nat` version of `fastBoxUB` (runs in native C++ GMP inside `decide +kernel`). -/
def fastBoxUBNat (B J T : ℕ) : ℕ :=
  let b := min B 4024
  let j := min J 1679
  let t := min T 500
  let K := min (min t b) (j / 3) + 1
  let n1 := if b < j then min K ((j - b + 1) / 2) else 0
  let a := b + 4
  let b' := b + 4 - n1
  let p1 := a * (a - 1) * (a - 2) * (a - 3) / 24 - b' * (b' - 1) * (b' - 2) * (b' - 3) / 24
  let d0 := K - n1
  let d1 := s1Nat K - s1Nat n1
  let d2 := s2Nat K - s2Nat n1
  let d3 := s3Nat K - s3Nat n1
  let C := j + 2
  let b2 := 2 * b + 2
  let pos := b2 * C * C * d0 + (C * C + 6 * j * C) * d1 + 9 * b2 * d2 + 9 * d3
  let neg := j * C * C * d0 + 6 * b2 * C * d1 + (9 * j + 6 * C) * d2
  p1 + (pos - neg) / 8

theorem fastBoxUB_le_fastBoxUBNat (B J T : ℕ) : fastBoxUB B J T ≤ fastBoxUBNat B J T := by
  unfold fastBoxUB fastBoxUBZ fastBoxUBNat
  dsimp only
  set b := min B 4024
  set j := min J 1679
  set t := min T 500
  set K := min (min t b) (j / 3) + 1
  set n1 := if b < j then min K ((j - b + 1) / 2) else 0
  have hn1K : n1 ≤ K := by dsimp [n1]; split_ifs <;> omega
  have hn1b : n1 ≤ b + 1 := by dsimp [n1, K]; split_ifs <;> omega
  have hp1 : (((b + 4) * (b + 4 - 1) * (b + 4 - 2) * (b + 4 - 3) / 24 -
      (b + 4 - n1) * (b + 4 - n1 - 1) * (b + 4 - n1 - 2) * (b + 4 - n1 - 3) / 24 : ℕ) : ℤ) =
      ((b : ℤ) + 4) * ((b : ℤ) + 4 - 1) * ((b : ℤ) + 4 - 2) * ((b : ℤ) + 4 - 3) / 24 -
      ((b : ℤ) + 4 - (n1 : ℤ)) * ((b : ℤ) + 4 - (n1 : ℤ) - 1) *
        ((b : ℤ) + 4 - (n1 : ℤ) - 2) * ((b : ℤ) + 4 - (n1 : ℤ) - 3) / 24 := by
    have hf (m : ℕ) (hm : 3 ≤ m) :
        ((m * (m - 1) * (m - 2) * (m - 3) / 24 : ℕ) : ℤ) =
          (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * ((m : ℤ) - 3) / 24 := by
      obtain ⟨q, hq⟩ := twentyfour_dvd_falling4 (m : ℤ)
      have hcast : ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℤ) =
          (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * ((m : ℤ) - 3) := by
        have e1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        have e2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
        have e3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
        push_cast; rw [e1, e2, e3]
      have hqn : 0 ≤ q := by nlinarith [show (0 : ℤ) ≤ (m : ℤ) - 3 by omega]
      have hqnat : m * (m - 1) * (m - 2) * (m - 3) = 24 * q.toNat := by
        have : ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℤ) = ((24 * q.toNat : ℕ) : ℤ) := by
          rw [hcast, hq]; push_cast; rw [Int.toNat_of_nonneg hqn]
        exact_mod_cast this
      rw [hqnat, Nat.mul_div_cancel_left _ (by decide : 0 < 24), hq,
        Int.mul_ediv_cancel_left _ (by decide), Int.toNat_of_nonneg hqn]
    have hle : (b + 4 - n1) * (b + 4 - n1 - 1) * (b + 4 - n1 - 2) * (b + 4 - n1 - 3) ≤
        (b + 4) * (b + 4 - 1) * (b + 4 - 2) * (b + 4 - 3) := by
      gcongr <;> omega
    have hdiv_le : (b + 4 - n1) * (b + 4 - n1 - 1) * (b + 4 - n1 - 2) * (b + 4 - n1 - 3) / 24 ≤
        (b + 4) * (b + 4 - 1) * (b + 4 - 2) * (b + 4 - 3) / 24 := Nat.div_le_div_right hle
    rw [Nat.cast_sub hdiv_le, hf (b + 4) (by omega), hf (b + 4 - n1) (by omega)]
    have he1 : ((b + 4 : ℕ) : ℤ) = (b : ℤ) + 4 := by push_cast; ring
    have he2 : ((b + 4 - n1 : ℕ) : ℤ) = (b : ℤ) + 4 - (n1 : ℤ) := by omega
    rw [he1, he2]
  have hs1le : s1Nat n1 ≤ s1Nat K := by
    have h1 := s1Nat_eq n1; have h2 := s1Nat_eq K
    have hle : s1Z n1 ≤ s1Z K := by
      rw [s1Z_eq, s1Z_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn1K) (fun _ _ _ => by omega)
    omega
  have hs2le : s2Nat n1 ≤ s2Nat K := by
    have h1 := s2Nat_eq n1; have h2 := s2Nat_eq K
    have hle : s2Z n1 ≤ s2Z K := by
      rw [s2Z_eq, s2Z_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn1K) (fun _ _ _ => by positivity)
    omega
  have hs3le : s3Nat n1 ≤ s3Nat K := by
    have h1 := s3Nat_eq n1; have h2 := s3Nat_eq K
    have hle : s3Z n1 ≤ s3Z K := by
      rw [s3Z_eq, s3Z_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn1K) (fun _ _ _ => by positivity)
    omega
  have hnum :
      (2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2) * ((j : ℤ) + 2) * ((K : ℤ) - (n1 : ℤ)) +
      (((j : ℤ) + 2) * ((j : ℤ) + 2) - 6 * (2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2)) * (s1Z K - s1Z n1) +
      (9 * (2 * (b : ℤ) - (j : ℤ) + 2) - 6 * ((j : ℤ) + 2)) * (s2Z K - s2Z n1) +
      9 * (s3Z K - s3Z n1) =
      (((2 * b + 2) * (j + 2) * (j + 2) * (K - n1) +
        ((j + 2) * (j + 2) + 6 * j * (j + 2)) * (s1Nat K - s1Nat n1) +
        9 * (2 * b + 2) * (s2Nat K - s2Nat n1) + 9 * (s3Nat K - s3Nat n1) : ℕ) : ℤ) -
      ((j * (j + 2) * (j + 2) * (K - n1) + 6 * (2 * b + 2) * (j + 2) * (s1Nat K - s1Nat n1) +
        (9 * j + 6 * (j + 2)) * (s2Nat K - s2Nat n1) : ℕ) : ℤ) := by
    have e0 : ((K - n1 : ℕ) : ℤ) = (K : ℤ) - (n1 : ℤ) := by omega
    have e1 : ((s1Nat K - s1Nat n1 : ℕ) : ℤ) = s1Z K - s1Z n1 := by
      rw [Nat.cast_sub hs1le, s1Nat_eq, s1Nat_eq]
    have e2 : ((s2Nat K - s2Nat n1 : ℕ) : ℤ) = s2Z K - s2Z n1 := by
      rw [Nat.cast_sub hs2le, s2Nat_eq, s2Nat_eq]
    have e3 : ((s3Nat K - s3Nat n1 : ℕ) : ℤ) = s3Z K - s3Z n1 := by
      rw [Nat.cast_sub hs3le, s3Nat_eq, s3Nat_eq]
    push_cast; rw [e0, e1, e2, e3]; ring
  rw [← hp1, hnum]
  set P := (2 * b + 2) * (j + 2) * (j + 2) * (K - n1) +
      ((j + 2) * (j + 2) + 6 * j * (j + 2)) * (s1Nat K - s1Nat n1) +
      9 * (2 * b + 2) * (s2Nat K - s2Nat n1) + 9 * (s3Nat K - s3Nat n1)
  set Q := j * (j + 2) * (j + 2) * (K - n1) + 6 * (2 * b + 2) * (j + 2) * (s1Nat K - s1Nat n1) +
      (9 * j + 6 * (j + 2)) * (s2Nat K - s2Nat n1)
  omega

theorem ambCount_le_fastBoxUBNat (B J T : ℕ) :
    ExpandedGateBox6970.ambCount B J T ≤ fastBoxUBNat B J T :=
  (ambCount_le_fastBoxUB B J T).trans (fastBoxUB_le_fastBoxUBNat B J T)

/-! ### Exact `tiltedSurface` Linearity & `QTree77` Checker (`6` Schedules, `335` Boxes, `3,432` Leaves) -/

/-- Canonical tilted chamber shape `p = (b1, j1, t)` satisfying `Low6969Prices.tiltedFits p` and `InBox (b, j, t) p`. -/
def tiltedShape77 (b j t : ℕ) : Shape :=
  let j1 := max (max j (3 * t)) (3 * t + 3)
  let b1 := max (max b j1) (j1 + 1)
  ⟨b1, j1, t⟩

theorem tiltedFits_tiltedShape77 (b j t : ℕ) :
    Low6969Prices.tiltedFits (tiltedShape77 b j t) := by
  unfold Low6969Prices.tiltedFits tiltedShape77; dsimp only; omega

theorem inBox_tiltedShape77 {s : Shape} {b j t : ℕ}
    (hb : s.b ≤ b) (hj : s.j ≤ j) (ht : s.t ≤ t) :
    InBox s (tiltedShape77 b j t) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold tiltedShape77 <;> dsimp only <;> omega

abbrev taylorLen77 : ℕ := K1_13.taylorLength

def tiltedSurface77 (p q : Shape) : ℕ :=
  Low6969Prices.ambientMix [(p, 0), (q, 0), Low6969Prices.bentGraph p,
    Low6969Prices.bentLift (taylorLen77 - 4) p,
    Low6969Prices.bentLift (taylorLen77 - 3) p]

private def tiltedSurfaceSignedZ (p q : Shape) : ℤ :=
  ([(p, 0), (q, 0), Low6969Prices.bentGraph p,
      Low6969Prices.bentLift (taylorLen77 - 4) p,
      Low6969Prices.bentLift (taylorLen77 - 3) p] :
    List Low6969Prices.BentCap).sublists.foldl (fun acc boxes =>
    let s := boxes.foldl Low6969Prices.addBent (⟨0, 0, 0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) *
      Low6969Prices.bentIntegral s.1.b s.1.j s.1.t s.2) 0

theorem tiltedSurface77_eq_signedZ (p q : Shape) :
    tiltedSurface77 p q = (tiltedSurfaceSignedZ p q).toNat := by
  unfold tiltedSurface77 Low6969Prices.ambientMix tiltedSurfaceSignedZ
  rfl

/-- 4-fold finite difference `Δ₀ Δ₁ Δ₂ Δ₃` on `ℤ⁴`: kills every monomial of degree `≤ 3` in 0.05s! -/
private def dStep4 (dB dJ dT dH : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) (b j t h : ℤ) : ℤ :=
  f (b + dB) (j + dJ) (t + dT) (h + dH) - f b j t h

private theorem dStep4_add (dB dJ dT dH : ℤ) (f g : ℤ → ℤ → ℤ → ℤ → ℤ) :
    dStep4 dB dJ dT dH (fun b j t h => f b j t h + g b j t h) =
      fun b j t h => dStep4 dB dJ dT dH f b j t h + dStep4 dB dJ dT dH g b j t h := by
  funext b j t h; unfold dStep4; ring

private theorem dStep4_const_mul (dB dJ dT dH c : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) :
    dStep4 dB dJ dT dH (fun b j t h => c * f b j t h) =
      fun b j t h => c * dStep4 dB dJ dT dH f b j t h := by
  funext b j t h; unfold dStep4; ring

private theorem dStep4_const (dB dJ dT dH c : ℤ) :
    dStep4 dB dJ dT dH (fun _ _ _ _ => c) = fun _ _ _ _ => 0 := by
  funext b j t h; unfold dStep4; ring

private theorem dStep4_zero (dB dJ dT dH : ℤ) :
    dStep4 dB dJ dT dH (fun _ _ _ _ => 0) = fun _ _ _ _ => 0 := dStep4_const dB dJ dT dH 0

/-- Every degree-`≤ 3` polynomial in `(b, j, t, h)` is annihilated by 4 nested `dStep4`s! -/
private theorem d4_kill_deg3 (B0 J0 T0 H0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    let D4 (f : ℤ → ℤ → ℤ → ℤ → ℤ) : ℤ :=
      dStep4 B0 J0 T0 H0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3 f))) 0 0 0 0
    ∀ (f : ℤ → ℤ → ℤ → ℤ → ℤ),
      (∃ c : ℤ, f = fun _ _ _ _ => c) ∨
      (∃ c : ℤ, f = fun b _ _ _ => c * b) ∨
      (∃ c : ℤ, f = fun _ j _ _ => c * j) ∨
      (∃ c : ℤ, f = fun _ _ t _ => c * t) ∨
      (∃ c : ℤ, f = fun _ _ _ h => c * h) → D4 f = 0 := by
  intro D4 f hf
  rcases hf with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    simp only [D4, dStep4] <;> ring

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

private theorem dStep4_polyDeg4_zero (dB dJ dT dH : ℤ) {f : ℤ → ℤ → ℤ → ℤ → ℤ}
    (hf : PolyDeg4 0 f) : dStep4 dB dJ dT dH f = fun _ _ _ _ => 0 := by
  generalize hn : (0 : ℕ) = n at hf
  induction hf with
  | const _ c => exact dStep4_const dB dJ dT dH c
  | add _ _ ih1 ih2 =>
    rw [dStep4_add, ih1 hn, ih2 hn]; funext b j t h; ring
  | cmul c _ ih =>
    rw [dStep4_const_mul, ih hn]; funext b j t h; ring
  | mulB _ => omega
  | mulJ _ => omega
  | mulT _ => omega
  | mulH _ => omega

private theorem dStep4_polyDeg4_succ (dB dJ dT dH : ℤ) :
    ∀ {n : ℕ} {f : ℤ → ℤ → ℤ → ℤ → ℤ}, PolyDeg4 (n + 1) f →
      PolyDeg4 n (dStep4 dB dJ dT dH f) := by
  intro n f hf
  generalize hm : n + 1 = m at hf
  induction hf generalizing n with
  | const _ c => rw [dStep4_const]; exact .const n 0
  | add _ _ ih1 ih2 => rw [dStep4_add]; exact .add (ih1 hm) (ih2 hm)
  | cmul c _ ih => rw [dStep4_const_mul]; exact .cmul c (ih hm)
  | @mulB k g hg ih =>
    have hkn : k = n := by omega
    subst hkn
    have heq : dStep4 dB dJ dT dH (fun b j t h => b * g b j t h) =
        fun b j t h => (dB * dStep4 dB dJ dT dH g b j t h + dB * g b j t h) +
          b * dStep4 dB dJ dT dH g b j t h := by
      funext b j t h; unfold dStep4; ring
    rw [heq]
    cases k with
    | zero =>
      rw [dStep4_polyDeg4_zero dB dJ dT dH hg]
      have : (fun b j t h => (dB * 0 + dB * g b j t h) + b * 0) =
          fun b j t h => dB * g b j t h := by funext b j t h; ring
      rw [this]; exact .cmul dB hg
    | succ m =>
      have hd : PolyDeg4 m (dStep4 dB dJ dT dH g) := ih rfl
      exact .add (.add (.cmul dB (hd.mono (Nat.le_succ m))) (.cmul dB hg)) (.mulB hd)
  | @mulJ k g hg ih =>
    have hkn : k = n := by omega
    subst hkn
    have heq : dStep4 dB dJ dT dH (fun b j t h => j * g b j t h) =
        fun b j t h => (dJ * dStep4 dB dJ dT dH g b j t h + dJ * g b j t h) +
          j * dStep4 dB dJ dT dH g b j t h := by
      funext b j t h; unfold dStep4; ring
    rw [heq]
    cases k with
    | zero =>
      rw [dStep4_polyDeg4_zero dB dJ dT dH hg]
      have : (fun b j t h => (dJ * 0 + dJ * g b j t h) + j * 0) =
          fun b j t h => dJ * g b j t h := by funext b j t h; ring
      rw [this]; exact .cmul dJ hg
    | succ m =>
      have hd : PolyDeg4 m (dStep4 dB dJ dT dH g) := ih rfl
      exact .add (.add (.cmul dJ (hd.mono (Nat.le_succ m))) (.cmul dJ hg)) (.mulJ hd)
  | @mulT k g hg ih =>
    have hkn : k = n := by omega
    subst hkn
    have heq : dStep4 dB dJ dT dH (fun b j t h => t * g b j t h) =
        fun b j t h => (dT * dStep4 dB dJ dT dH g b j t h + dT * g b j t h) +
          t * dStep4 dB dJ dT dH g b j t h := by
      funext b j t h; unfold dStep4; ring
    rw [heq]
    cases k with
    | zero =>
      rw [dStep4_polyDeg4_zero dB dJ dT dH hg]
      have : (fun b j t h => (dT * 0 + dT * g b j t h) + t * 0) =
          fun b j t h => dT * g b j t h := by funext b j t h; ring
      rw [this]; exact .cmul dT hg
    | succ m =>
      have hd : PolyDeg4 m (dStep4 dB dJ dT dH g) := ih rfl
      exact .add (.add (.cmul dT (hd.mono (Nat.le_succ m))) (.cmul dT hg)) (.mulT hd)
  | @mulH k g hg ih =>
    have hkn : k = n := by omega
    subst hkn
    have heq : dStep4 dB dJ dT dH (fun b j t h => h * g b j t h) =
        fun b j t h => (dH * dStep4 dB dJ dT dH g b j t h + dH * g b j t h) +
          h * dStep4 dB dJ dT dH g b j t h := by
      funext b j t h; unfold dStep4; ring
    rw [heq]
    cases k with
    | zero =>
      rw [dStep4_polyDeg4_zero dB dJ dT dH hg]
      have : (fun b j t h => (dH * 0 + dH * g b j t h) + h * 0) =
          fun b j t h => dH * g b j t h := by funext b j t h; ring
      rw [this]; exact .cmul dH hg
    | succ m =>
      have hd : PolyDeg4 m (dStep4 dB dJ dT dH g) := ih rfl
      exact .add (.add (.cmul dH (hd.mono (Nat.le_succ m))) (.cmul dH hg)) (.mulH hd)

private theorem polyDeg4_mono (e0 e1 e2 e3 : ℕ) :
    PolyDeg4 (e0 + e1 + e2 + e3) (fun b j t h => b ^ e0 * j ^ e1 * t ^ e2 * h ^ e3) := by
  induction e3 with
  | zero =>
    induction e2 with
    | zero =>
      induction e1 with
      | zero =>
        induction e0 with
        | zero => simpa using PolyDeg4.const 0 1
        | succ k ih =>
          have : (fun b j t h : ℤ => b ^ (k + 1) * j ^ 0 * t ^ 0 * h ^ 0) =
              fun b j t h => b * (b ^ k * j ^ 0 * t ^ 0 * h ^ 0) := by
            funext b j t h; rw [pow_succ]; ring
          rw [this]; exact .mulB ih
      | succ k ih =>
        have : (fun b j t h : ℤ => b ^ e0 * j ^ (k + 1) * t ^ 0 * h ^ 0) =
            fun b j t h => j * (b ^ e0 * j ^ k * t ^ 0 * h ^ 0) := by
          funext b j t h; rw [pow_succ]; ring
        rw [this]; exact .mulJ ih
    | succ k ih =>
      have : (fun b j t h : ℤ => b ^ e0 * j ^ e1 * t ^ (k + 1) * h ^ 0) =
          fun b j t h => t * (b ^ e0 * j ^ e1 * t ^ k * h ^ 0) := by
        funext b j t h; rw [pow_succ]; ring
      rw [this]; exact .mulT ih
  | succ k ih =>
    have : (fun b j t h : ℤ => b ^ e0 * j ^ e1 * t ^ e2 * h ^ (k + 1)) =
        fun b j t h => h * (b ^ e0 * j ^ e1 * t ^ e2 * h ^ k) := by
      funext b j t h; rw [pow_succ]; ring
    rw [this]; exact .mulH ih

private theorem d4_kill_mono (B0 J0 T0 H0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ)
    (e0 e1 e2 e3 : ℕ) (hdeg : e0 + e1 + e2 + e3 ≤ 3) :
    dStep4 B0 J0 T0 H0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun b j t h => b ^ e0 * j ^ e1 * t ^ e2 * h ^ e3)))) 0 0 0 0 = 0 := by
  have h3 : PolyDeg4 3 (fun b j t h => b ^ e0 * j ^ e1 * t ^ e2 * h ^ e3) :=
    (polyDeg4_mono e0 e1 e2 e3).mono hdeg
  have h2 := dStep4_polyDeg4_succ B3 J3 T3 H3 h3
  have h1 := dStep4_polyDeg4_succ B2 J2 T2 H2 h2
  have h0 := dStep4_polyDeg4_succ B1 J1 T1 H1 h1
  rw [dStep4_polyDeg4_zero B0 J0 T0 H0 h0]

private theorem d4_m_h4 (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ _ _ h => h ^ 4)))) 0 0 0 0 = 0 := by unfold dStep4; ring
private theorem d4_m_th3 (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ _ t h => t * h ^ 3)))) 0 0 0 0 = 6 * T0 * H1 * H2 * H3 := by unfold dStep4; ring
private theorem d4_m_t2h2 (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ _ t h => t ^ 2 * h ^ 2)))) 0 0 0 0 =
      4 * T0 * T1 * H2 * H3 + 4 * T0 * H1 * T2 * H3 + 4 * T0 * H1 * H2 * T3 := by unfold dStep4; ring
private theorem d4_m_t3h (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ _ t h => t ^ 3 * h)))) 0 0 0 0 =
      6 * T0 * T1 * T2 * H3 + 6 * T0 * T1 * H2 * T3 + 6 * T0 * H1 * T2 * T3 := by unfold dStep4; ring
private theorem d4_m_jh3 (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ j _ h => j * h ^ 3)))) 0 0 0 0 = 6 * J0 * H1 * H2 * H3 := by unfold dStep4; ring
private theorem d4_m_jth2 (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ j t h => j * t * h ^ 2)))) 0 0 0 0 =
      2 * J0 * T1 * H2 * H3 + 2 * J0 * H1 * T2 * H3 + 2 * J0 * H1 * H2 * T3 +
      2 * T0 * J1 * H2 * H3 + 2 * T0 * H1 * J2 * H3 + 2 * T0 * H1 * H2 * J3 := by unfold dStep4; ring
private theorem d4_m_jt2h (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ j t h => j * t ^ 2 * h)))) 0 0 0 0 =
      2 * J0 * T1 * T2 * H3 + 2 * J0 * T1 * H2 * T3 + 2 * J0 * H1 * T2 * T3 +
      2 * T0 * J1 * T2 * H3 + 2 * T0 * J1 * H2 * T3 + 2 * T0 * T1 * J2 * H3 +
      2 * T0 * T1 * H2 * J3 + 2 * T0 * H1 * J2 * T3 + 2 * T0 * H1 * T2 * J3 := by unfold dStep4; ring
private theorem d4_m_j2h2 (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ j _ h => j ^ 2 * h ^ 2)))) 0 0 0 0 =
      4 * J0 * J1 * H2 * H3 + 4 * J0 * H1 * J2 * H3 + 4 * J0 * H1 * H2 * J3 := by unfold dStep4; ring
private theorem d4_m_j2th (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ j t h => j ^ 2 * t * h)))) 0 0 0 0 =
      2 * J0 * J1 * T2 * H3 + 2 * J0 * J1 * H2 * T3 + 2 * J0 * T1 * J2 * H3 +
      2 * J0 * T1 * H2 * J3 + 2 * J0 * H1 * J2 * T3 + 2 * J0 * H1 * T2 * J3 +
      2 * T0 * J1 * J2 * H3 + 2 * T0 * J1 * H2 * J3 + 2 * T0 * H1 * J2 * J3 := by unfold dStep4; ring
private theorem d4_m_j3h (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun _ j _ h => j ^ 3 * h)))) 0 0 0 0 =
      6 * J0 * J1 * J2 * H3 + 6 * J0 * J1 * H2 * J3 + 6 * J0 * H1 * J2 * J3 := by unfold dStep4; ring
private theorem d4_m_bh3 (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun b _ _ h => b * h ^ 3)))) 0 0 0 0 = 6 * B0 * H1 * H2 * H3 := by unfold dStep4; ring
private theorem d4_m_bth2 (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun b _ t h => b * t * h ^ 2)))) 0 0 0 0 =
      2 * B0 * T1 * H2 * H3 + 2 * B0 * H1 * T2 * H3 + 2 * B0 * H1 * H2 * T3 +
      2 * T0 * B1 * H2 * H3 + 2 * T0 * H1 * B2 * H3 + 2 * T0 * H1 * H2 * B3 := by unfold dStep4; ring
private theorem d4_m_bt2h (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun b _ t h => b * t ^ 2 * h)))) 0 0 0 0 =
      2 * B0 * T1 * T2 * H3 + 2 * B0 * T1 * H2 * T3 + 2 * B0 * H1 * T2 * T3 +
      2 * T0 * B1 * T2 * H3 + 2 * T0 * B1 * H2 * T3 + 2 * T0 * T1 * B2 * H3 +
      2 * T0 * T1 * H2 * B3 + 2 * T0 * H1 * B2 * T3 + 2 * T0 * H1 * T2 * B3 := by unfold dStep4; ring
private theorem d4_m_bjh2 (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun b j _ h => b * j * h ^ 2)))) 0 0 0 0 =
      2 * B0 * J1 * H2 * H3 + 2 * B0 * H1 * J2 * H3 + 2 * B0 * H1 * H2 * J3 +
      2 * J0 * B1 * H2 * H3 + 2 * J0 * H1 * B2 * H3 + 2 * J0 * H1 * H2 * B3 := by unfold dStep4; ring
private theorem d4_m_bjth (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun b j t h => b * j * t * h)))) 0 0 0 0 =
      B0 * J1 * T2 * H3 + B0 * J1 * H2 * T3 + B0 * T1 * J2 * H3 + B0 * T1 * H2 * J3 +
      B0 * H1 * J2 * T3 + B0 * H1 * T2 * J3 + J0 * B1 * T2 * H3 + J0 * B1 * H2 * T3 +
      J0 * T1 * B2 * H3 + J0 * T1 * H2 * B3 + J0 * H1 * B2 * T3 + J0 * H1 * T2 * B3 +
      T0 * B1 * J2 * H3 + T0 * B1 * H2 * J3 + T0 * J1 * B2 * H3 + T0 * J1 * H2 * B3 +
      T0 * H1 * B2 * J3 + T0 * H1 * J2 * B3 := by unfold dStep4; ring
private theorem d4_m_bj2h (B0 J0 T0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ) :
    dStep4 B0 J0 T0 0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun b j _ h => b * j ^ 2 * h)))) 0 0 0 0 =
      2 * B0 * J1 * J2 * H3 + 2 * B0 * J1 * H2 * J3 + 2 * B0 * H1 * J2 * J3 +
      2 * J0 * B1 * J2 * H3 + 2 * J0 * B1 * H2 * J3 + 2 * J0 * J1 * B2 * H3 +
      2 * J0 * J1 * H2 * B3 + 2 * J0 * H1 * B2 * J3 + 2 * J0 * H1 * J2 * B3 := by unfold dStep4; ring

private def bentFb (b j t h : ℤ) : ℤ :=
  (-960 : ℤ) * h ^ 4 + (640 : ℤ) * (t * h ^ 3) + (-1440 : ℤ) * (t ^ 2 * h ^ 2) +
  (1440 : ℤ) * (t ^ 3 * h) + (640 : ℤ) * (j * h ^ 3) + (960 : ℤ) * (j * t * h ^ 2) +
  (-1440 : ℤ) * (j * t ^ 2 * h) + (-480 : ℤ) * (j ^ 2 * h ^ 2) + (480 : ℤ) * (j ^ 2 * t * h)

private def bentFj (b j t h : ℤ) : ℤ :=
  (960 : ℤ) * h ^ 4 + (-320 : ℤ) * (t * h ^ 3) + (960 : ℤ) * (t ^ 2 * h ^ 2) +
  (-1200 : ℤ) * (t ^ 3 * h) + (-960 : ℤ) * (j * h ^ 3) + (-960 : ℤ) * (j * t * h ^ 2) +
  (1680 : ℤ) * (j * t ^ 2 * h) + (720 : ℤ) * (j ^ 2 * h ^ 2) + (-720 : ℤ) * (j ^ 2 * t * h) +
  (640 : ℤ) * (b * h ^ 3) + (960 : ℤ) * (b * t * h ^ 2) + (-1440 : ℤ) * (b * t ^ 2 * h) +
  (-960 : ℤ) * (b * j * h ^ 2) + (960 : ℤ) * (b * j * t * h)

private def bentFt (b j t h : ℤ) : ℤ :=
  (320 : ℤ) * (t * h ^ 3) + (-1440 : ℤ) * (t ^ 2 * h ^ 2) + (2160 : ℤ) * (t ^ 3 * h) +
  (-320 : ℤ) * (j * h ^ 3) + (1920 : ℤ) * (j * t * h ^ 2) + (-3600 : ℤ) * (j * t ^ 2 * h) +
  (-480 : ℤ) * (j ^ 2 * h ^ 2) + (1680 : ℤ) * (j ^ 2 * t * h) + (-240 : ℤ) * (j ^ 3 * h) +
  (640 : ℤ) * (b * h ^ 3) + (-2880 : ℤ) * (b * t * h ^ 2) + (4320 : ℤ) * (b * t ^ 2 * h) +
  (960 : ℤ) * (b * j * h ^ 2) + (-2880 : ℤ) * (b * j * t * h) + (480 : ℤ) * (b * j ^ 2 * h)

private theorem bentIntegral_linear_diff (B0 J0 T0 H0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 : ℤ)
    (xb xj xt : ℤ) :
    dStep4 B0 J0 T0 H0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3
      (fun b j t h => Low6969Prices.bentIntegral (b + xb) (j + xj) (t + xt) h -
        Low6969Prices.bentIntegral b j t h)))) 0 0 0 0 =
      dStep4 B0 J0 T0 H0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3 bentFb))) 0 0 0 0 * xb +
      dStep4 B0 J0 T0 H0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3 bentFj))) 0 0 0 0 * xj +
      dStep4 B0 J0 T0 H0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3 bentFt))) 0 0 0 0 * xt := by
  let F := Low6969Prices.bentIntegral
  let D4 (f : ℤ → ℤ → ℤ → ℤ → ℤ) : ℤ :=
    dStep4 B0 J0 T0 H0 (dStep4 B1 J1 T1 H1 (dStep4 B2 J2 T2 H2 (dStep4 B3 J3 T3 H3 f))) 0 0 0 0
  change D4 (fun b j t h => F (b + xb) (j + xj) (t + xt) h - F b j t h) =
    D4 bentFb * xb + D4 bentFj * xj + D4 bentFt * xt
  have hD4_add (f g : ℤ → ℤ → ℤ → ℤ → ℤ) :
      D4 (fun b j t h => f b j t h + g b j t h) = D4 f + D4 g := by
    simp only [D4, dStep4_add]
  have hD4_cmul (c : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) :
      D4 (fun b j t h => c * f b j t h) = c * D4 f := by
    simp only [D4, dStep4_const_mul]
  let rem (b j t h : ℤ) : ℤ :=
    F (b + xb) (j + xj) (t + xt) h - F b j t h -
      (xb * bentFb b j t h + xj * bentFj b j t h + xt * bentFt b j t h)
  have hrem_zero : D4 rem = 0 := by
    have hrem_eq : rem = fun b j t h =>
        (540*xt^4 + -1200*xj*xt^3 + 840*xj^2*xt^2 + -240*xj^3*xt + 1440*xb*xt^3 + -1440*xb*xj*xt^2 + 480*xb*xj^2*xt) * (b^0 * j^0 * t^0 * h^1) +
        (-480*xt^3 + 960*xj*xt^2 + -480*xj^2*xt + 240*xj^3 + -1440*xb*xt^2 + 960*xb*xj*xt + -480*xb*xj^2) * (b^0 * j^0 * t^0 * h^2) +
        (160*xt^2 + -320*xj*xt + -480*xj^2 + 640*xb*xt + 640*xb*xj) * (b^0 * j^0 * t^0 * h^3) +
        (2160*xt^3 + -3600*xj*xt^2 + 1680*xj^2*xt + -240*xj^3 + 4320*xb*xt^2 + -2880*xb*xj*xt + 480*xb*xj^2) * (b^0 * j^0 * t^1 * h^1) +
        (-1440*xt^2 + 1920*xj*xt + -480*xj^2 + -2880*xb*xt + 960*xb*xj) * (b^0 * j^0 * t^1 * h^2) +
        (3240*xt^2 + -3600*xj*xt + 840*xj^2 + 4320*xb*xt + -1440*xb*xj) * (b^0 * j^0 * t^2 * h^1) +
        (-1200*xt^3 + 1680*xj*xt^2 + -720*xj^2*xt + -1440*xb*xt^2 + 960*xb*xj*xt) * (b^0 * j^1 * t^0 * h^1) +
        (960*xt^2 + -960*xj*xt + 720*xj^2 + 960*xb*xt + -960*xb*xj) * (b^0 * j^1 * t^0 * h^2) +
        (-3600*xt^2 + 3360*xj*xt + -720*xj^2 + -2880*xb*xt + 960*xb*xj) * (b^0 * j^1 * t^1 * h^1) +
        (840*xt^2 + -720*xj*xt + 480*xb*xt) * (b^0 * j^2 * t^0 * h^1) +
        (1440*xt^3 + -1440*xj*xt^2 + 480*xj^2*xt) * (b^1 * j^0 * t^0 * h^1) +
        (-1440*xt^2 + 960*xj*xt + -480*xj^2) * (b^1 * j^0 * t^0 * h^2) +
        (4320*xt^2 + -2880*xj*xt + 480*xj^2) * (b^1 * j^0 * t^1 * h^1) +
        (-1440*xt^2 + 960*xj*xt) * (b^1 * j^1 * t^0 * h^1) := by
      funext b j t h
      dsimp only [rem, F, bentFb, bentFj, bentFt, Low6969Prices.bentIntegral]
      ring
    rw [hrem_eq]
    simp only [hD4_add, hD4_cmul]
    have hk (e0 e1 e2 e3 : ℕ) (h : e0 + e1 + e2 + e3 ≤ 3) :
        D4 (fun b j t h => b ^ e0 * j ^ e1 * t ^ e2 * h ^ e3) = 0 :=
      d4_kill_mono B0 J0 T0 H0 B1 J1 T1 H1 B2 J2 T2 H2 B3 J3 T3 H3 e0 e1 e2 e3 h
    rw [hk 0 0 0 1 (by decide), hk 0 0 0 2 (by decide), hk 0 0 0 3 (by decide), hk 0 0 1 1 (by decide), hk 0 0 1 2 (by decide), hk 0 0 2 1 (by decide), hk 0 1 0 1 (by decide), hk 0 1 0 2 (by decide), hk 0 1 1 1 (by decide), hk 0 2 0 1 (by decide), hk 1 0 0 1 (by decide), hk 1 0 0 2 (by decide), hk 1 0 1 1 (by decide), hk 1 1 0 1 (by decide)]
    ring
  have hsplit : (fun b j t h => F (b + xb) (j + xj) (t + xt) h - F b j t h) =
      fun b j t h => rem b j t h + (xb * bentFb b j t h + xj * bentFj b j t h + xt * bentFt b j t h) := by
    funext b j t h; dsimp [rem]; ring
  rw [hsplit, hD4_add, hrem_zero, zero_add, hD4_add, hD4_add, hD4_cmul, hD4_cmul, hD4_cmul]
  ring

private theorem dStep4_comm (b1 j1 t1 h1 b2 j2 t2 h2 : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) :
    dStep4 b1 j1 t1 h1 (dStep4 b2 j2 t2 h2 f) = dStep4 b2 j2 t2 h2 (dStep4 b1 j1 t1 h1 f) := by
  funext b j t h; unfold dStep4
  have hb : b + b1 + b2 = b + b2 + b1 := by ring
  have hj : j + j1 + j2 = j + j2 + j1 := by ring
  have ht : t + t1 + t2 = t + t2 + t1 := by ring
  have hh : h + h1 + h2 = h + h2 + h1 := by ring
  rw [hb, hj, ht, hh]; ring

private theorem tiltedSurfaceSignedZ_eq_d4 (p q : Shape) :
    let c0 : Low6969Prices.BentCap := (p, 0)
    let c1 : Low6969Prices.BentCap := Low6969Prices.bentGraph p
    let c2 : Low6969Prices.BentCap := Low6969Prices.bentLift (taylorLen77 - 4) p
    let c3 : Low6969Prices.BentCap := Low6969Prices.bentLift (taylorLen77 - 3) p
    tiltedSurfaceSignedZ p q =
      dStep4 c0.1.b c0.1.j c0.1.t c0.2
        (dStep4 c1.1.b c1.1.j c1.1.t c1.2
          (dStep4 c2.1.b c2.1.j c2.1.t c2.2
            (dStep4 c3.1.b c3.1.j c3.1.t c3.2
              (fun b j t h => Low6969Prices.bentIntegral (b + q.b) (j + q.j) (t + q.t) h -
                Low6969Prices.bentIntegral b j t h)))) 0 0 0 0 := by
  have hgen (f : ℤ → ℤ → ℤ → ℤ → ℤ) (c0 cq c1 c2 c3 : Low6969Prices.BentCap) :
      ([c0, cq, c1, c2, c3].sublists.foldl (fun acc boxes =>
        let s := boxes.foldl Low6969Prices.addBent (⟨0, 0, 0⟩, 0)
        acc + (-1 : ℤ) ^ (5 - boxes.length) * f s.1.b s.1.j s.1.t s.2) 0) =
      dStep4 c0.1.b c0.1.j c0.1.t c0.2
        (dStep4 cq.1.b cq.1.j cq.1.t cq.2
          (dStep4 c1.1.b c1.1.j c1.1.t c1.2
            (dStep4 c2.1.b c2.1.j c2.1.t c2.2
              (dStep4 c3.1.b c3.1.j c3.1.t c3.2 f)))) 0 0 0 0 := by
    have hsub : [c0, cq, c1, c2, c3].sublists =
        [[], [c0], [cq], [c0, cq], [c1], [c0, c1], [cq, c1], [c0, cq, c1],
         [c2], [c0, c2], [cq, c2], [c0, cq, c2], [c1, c2], [c0, c1, c2], [cq, c1, c2], [c0, cq, c1, c2],
         [c3], [c0, c3], [cq, c3], [c0, cq, c3], [c1, c3], [c0, c1, c3], [cq, c1, c3], [c0, cq, c1, c3],
         [c2, c3], [c0, c2, c3], [cq, c2, c3], [c0, cq, c2, c3], [c1, c2, c3], [c0, c1, c2, c3],
         [cq, c1, c2, c3], [c0, cq, c1, c2, c3]] := rfl
    rw [hsub]
    rcases c0 with ⟨⟨b0, j0, t0⟩, h0⟩
    rcases cq with ⟨⟨bq, jq, tq⟩, hq⟩
    rcases c1 with ⟨⟨b1, j1, t1⟩, h1⟩
    rcases c2 with ⟨⟨b2, j2, t2⟩, h2⟩
    rcases c3 with ⟨⟨b3, j3, t3⟩, h3⟩
    simp only [List.foldl, List.length, Low6969Prices.addBent, K1_13.Shape.plus, dStep4,
      Nat.cast_add, Nat.cast_zero, zero_add, add_zero]
    norm_num only
    ring
  intro c0 c1 c2 c3
  change ([c0, (q, 0), c1, c2, c3].sublists.foldl (fun acc boxes =>
    let s := boxes.foldl Low6969Prices.addBent (⟨0, 0, 0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) * Low6969Prices.bentIntegral s.1.b s.1.j s.1.t s.2) 0) = _
  rw [hgen Low6969Prices.bentIntegral c0 (q, 0) c1 c2 c3]
  rw [dStep4_comm q.b q.j q.t (0 : ℕ) c1.1.b c1.1.j c1.1.t c1.2]
  rw [dStep4_comm q.b q.j q.t (0 : ℕ) c2.1.b c2.1.j c2.1.t c2.2]
  rw [dStep4_comm q.b q.j q.t (0 : ℕ) c3.1.b c3.1.j c3.1.t c3.2]
  have hinner : dStep4 q.b q.j q.t (0 : ℕ) Low6969Prices.bentIntegral =
      fun b j t h => Low6969Prices.bentIntegral (b + q.b) (j + q.j) (t + q.t) h -
        Low6969Prices.bentIntegral b j t h := by
    funext b j t h; unfold dStep4; simp
  rw [hinner]

private def wbPoly77 (B J T : ℤ) : ℤ :=
  (68611335283200 : ℤ) * T + (308749468901760 : ℤ) * T ^ 2 + (463121893552320 : ℤ) * T ^ 3 +
  (137220104123520 : ℤ) * J + (-205832979267840 : ℤ) * J * T + (-463121893552320 : ℤ) * J * T ^ 2 +
  (-68610052059840 : ℤ) * J ^ 2 + (154373964517440 : ℤ) * J ^ 2 * T

private def wjPoly77 (B J T : ℤ) : ℤ :=
  (-34305667641600 : ℤ) * T + (-205832979267840 : ℤ) * T ^ 2 + (-385934911293600 : ℤ) * T ^ 3 +
  (-154372681300800 : ℤ) * J + (205832979267840 : ℤ) * J * T + (540308875811040 : ℤ) * J * T ^ 2 +
  (102915078089760 : ℤ) * J ^ 2 + (-231560946776160 : ℤ) * J ^ 2 * T +
  (137220104123520 : ℤ) * B + (-205832979267840 : ℤ) * B * T + (-463121893552320 : ℤ) * B * T ^ 2 +
  (-137220104119680 : ℤ) * B * J + (308747929034880 : ℤ) * B * J * T

private def wtPoly77 (B J T : ℤ) : ℤ :=
  (34305667641600 : ℤ) * T + (308749468901760 : ℤ) * T ^ 2 + (694682840328480 : ℤ) * T ^ 3 +
  (-34305667641600 : ℤ) * J + (-411665958535680 : ℤ) * J * T + (-1157804733880800 : ℤ) * J * T ^ 2 +
  (102916489633920 : ℤ) * J ^ 2 + (540308875811040 : ℤ) * J ^ 2 * T + (-77186982258720 : ℤ) * J ^ 3 +
  (68611335283200 : ℤ) * B + (617498937803520 : ℤ) * B * T + (1389365680656960 : ℤ) * B * T ^ 2 +
  (-205832979267840 : ℤ) * B * J + (-926243787104640 : ℤ) * B * J * T + (154373964517440 : ℤ) * B * J ^ 2

private def wbPoly77_t1 (_B J : ℤ) : ℤ :=
  (660379867458240 : ℤ) + (-445971433690560 : ℤ) * J + (77187559708800 : ℤ) * J ^ 2

private def wjPoly77_t1 (B J : ℤ) : ℤ :=
  (-480276042678240 : ℤ) + (493141341729120 : ℤ) * J + (-115781339563200 : ℤ) * J ^ 2 +
  (-445971433690560 : ℤ) * B + (154375119417600 : ℤ) * B * J

private def wtPoly77_t1 (B J : ℤ) : ℤ :=
  (780448260576480 : ℤ) + (-1183536518981280 : ℤ) * J + (454546278658080 : ℤ) * J ^ 2 +
  (-51458020253280 : ℤ) * J ^ 3 + (1560896521152960 : ℤ) * B +
  (-806176516809600 : ℤ) * B * J + (102916040506560 : ℤ) * B * J ^ 2

private theorem tiltedSurfaceSignedZ_poly_t1 (p q : Shape) (hb1 : 1 ≤ p.b) (hj2 : 2 ≤ p.j)
    (hbpj : p.j + 1 ≤ p.b) (ht1 : p.t = 1) :
    tiltedSurfaceSignedZ p q =
      wbPoly77_t1 p.b p.j * (q.b : ℤ) +
      wjPoly77_t1 p.b p.j * (q.j : ℤ) +
      wtPoly77_t1 p.b p.j * (q.t : ℤ) := by
  let c0 : Low6969Prices.BentCap := (p, 0)
  let c1 : Low6969Prices.BentCap := Low6969Prices.bentGraph p
  let c2 : Low6969Prices.BentCap := Low6969Prices.bentLift (taylorLen77 - 4) p
  let c3 : Low6969Prices.BentCap := Low6969Prices.bentLift (taylorLen77 - 3) p
  rw [tiltedSurfaceSignedZ_eq_d4, bentIntegral_linear_diff]
  have hpb : ((p.b - 1 : ℕ) : ℤ) = (p.b : ℤ) - 1 := by omega
  have hpj : ((p.j - 2 : ℕ) : ℤ) = (p.j : ℤ) - 2 := by omega
  have hmax : max p.b (p.j + 1) = p.b := max_eq_left hbpj
  have hc2h : c2.2 = 66835 := by
    dsimp only [c2, Low6969Prices.bentLift, taylorLen77, K1_13.taylorLength]; rw [ht1]; decide
  have hc3h : c3.2 = 66835 := by
    dsimp only [c3, Low6969Prices.bentLift, taylorLen77, K1_13.taylorLength]; rw [ht1]; decide
  have hpt : (p.t : ℤ) = 1 := by exact_mod_cast ht1
  have hFb :
      dStep4 c0.1.b c0.1.j c0.1.t c0.2
        (dStep4 c1.1.b c1.1.j c1.1.t c1.2
          (dStep4 c2.1.b c2.1.j c2.1.t c2.2
            (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFb))) 0 0 0 0 = wbPoly77_t1 p.b p.j := by
    change dStep4 (p.b : ℤ) (p.j : ℤ) (p.t : ℤ) 0
      (dStep4 c1.1.b c1.1.j c1.1.t c1.2
        (dStep4 c2.1.b c2.1.j c2.1.t c2.2
          (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFb))) 0 0 0 0 = wbPoly77_t1 p.b p.j
    rw [hc2h, hc3h]
    unfold bentFb
    simp only [dStep4_add, dStep4_const_mul,
      d4_m_h4, d4_m_th3, d4_m_t2h2, d4_m_t3h, d4_m_jh3, d4_m_jth2, d4_m_jt2h, d4_m_j2h2, d4_m_j2th]
    dsimp only [c1, c2, c3, Low6969Prices.bentGraph, Low6969Prices.bentLift,
      taylorLen77, K1_13.taylorLength, wbPoly77_t1]
    norm_num only; push_cast; rw [hpj, hpt]; ring
  have hFj :
      dStep4 c0.1.b c0.1.j c0.1.t c0.2
        (dStep4 c1.1.b c1.1.j c1.1.t c1.2
          (dStep4 c2.1.b c2.1.j c2.1.t c2.2
            (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFj))) 0 0 0 0 = wjPoly77_t1 p.b p.j := by
    change dStep4 (p.b : ℤ) (p.j : ℤ) (p.t : ℤ) 0
      (dStep4 c1.1.b c1.1.j c1.1.t c1.2
        (dStep4 c2.1.b c2.1.j c2.1.t c2.2
          (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFj))) 0 0 0 0 = wjPoly77_t1 p.b p.j
    rw [hc2h, hc3h]
    unfold bentFj
    simp only [dStep4_add, dStep4_const_mul,
      d4_m_h4, d4_m_th3, d4_m_t2h2, d4_m_t3h, d4_m_jh3, d4_m_jth2, d4_m_jt2h, d4_m_j2h2, d4_m_j2th,
      d4_m_bh3, d4_m_bth2, d4_m_bt2h, d4_m_bjh2, d4_m_bjth]
    dsimp only [c1, c2, c3, Low6969Prices.bentGraph, Low6969Prices.bentLift,
      taylorLen77, K1_13.taylorLength, wjPoly77_t1]
    rw [hmax]; norm_num only; push_cast; try rw [hpb]; try rw [hpj]; rw [hpt]; ring
  have hFt :
      dStep4 c0.1.b c0.1.j c0.1.t c0.2
        (dStep4 c1.1.b c1.1.j c1.1.t c1.2
          (dStep4 c2.1.b c2.1.j c2.1.t c2.2
            (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFt))) 0 0 0 0 = wtPoly77_t1 p.b p.j := by
    change dStep4 (p.b : ℤ) (p.j : ℤ) (p.t : ℤ) 0
      (dStep4 c1.1.b c1.1.j c1.1.t c1.2
        (dStep4 c2.1.b c2.1.j c2.1.t c2.2
          (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFt))) 0 0 0 0 = wtPoly77_t1 p.b p.j
    rw [hc2h, hc3h]
    unfold bentFt
    simp only [dStep4_add, dStep4_const_mul,
      d4_m_th3, d4_m_t2h2, d4_m_t3h, d4_m_jh3, d4_m_jth2, d4_m_jt2h, d4_m_j2h2, d4_m_j2th, d4_m_j3h,
      d4_m_bh3, d4_m_bth2, d4_m_bt2h, d4_m_bjh2, d4_m_bjth, d4_m_bj2h]
    dsimp only [c1, c2, c3, Low6969Prices.bentGraph, Low6969Prices.bentLift,
      taylorLen77, K1_13.taylorLength, wtPoly77_t1]
    rw [hmax]; norm_num only; push_cast; try rw [hpb]; try rw [hpj]; rw [hpt]; ring
  rw [hFb, hFj, hFt]

private theorem tiltedSurfaceSignedZ_poly (p q : Shape) (hb1 : 1 ≤ p.b) (hj2 : 2 ≤ p.j)
    (hbpj : p.j + 1 ≤ p.b) (ht2 : 2 ≤ p.t) :
    tiltedSurfaceSignedZ p q =
      wbPoly77 p.b p.j p.t * (q.b : ℤ) +
      wjPoly77 p.b p.j p.t * (q.j : ℤ) +
      wtPoly77 p.b p.j p.t * (q.t : ℤ) := by
  let c0 : Low6969Prices.BentCap := (p, 0)
  let c1 : Low6969Prices.BentCap := Low6969Prices.bentGraph p
  let c2 : Low6969Prices.BentCap := Low6969Prices.bentLift (taylorLen77 - 4) p
  let c3 : Low6969Prices.BentCap := Low6969Prices.bentLift (taylorLen77 - 3) p
  rw [tiltedSurfaceSignedZ_eq_d4, bentIntegral_linear_diff]
  have hpb : ((p.b - 1 : ℕ) : ℤ) = (p.b : ℤ) - 1 := by omega
  have hpj : ((p.j - 2 : ℕ) : ℤ) = (p.j : ℤ) - 2 := by omega
  have hmax : max p.b (p.j + 1) = p.b := max_eq_left hbpj
  have hc2h : c2.2 = 133669 := by
    dsimp only [c2, Low6969Prices.bentLift, taylorLen77, K1_13.taylorLength]
    exact min_eq_left (by omega)
  have hc3h : c3.2 = 133670 := by
    dsimp only [c3, Low6969Prices.bentLift, taylorLen77, K1_13.taylorLength]
    exact min_eq_left (by omega)
  have hFb :
      dStep4 c0.1.b c0.1.j c0.1.t c0.2
        (dStep4 c1.1.b c1.1.j c1.1.t c1.2
          (dStep4 c2.1.b c2.1.j c2.1.t c2.2
            (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFb))) 0 0 0 0 = wbPoly77 p.b p.j p.t := by
    change dStep4 (p.b : ℤ) (p.j : ℤ) (p.t : ℤ) 0
      (dStep4 c1.1.b c1.1.j c1.1.t c1.2
        (dStep4 c2.1.b c2.1.j c2.1.t c2.2
          (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFb))) 0 0 0 0 = wbPoly77 p.b p.j p.t
    rw [hc2h, hc3h]
    unfold bentFb
    simp only [dStep4_add, dStep4_const_mul,
      d4_m_h4, d4_m_th3, d4_m_t2h2, d4_m_t3h, d4_m_jh3, d4_m_jth2, d4_m_jt2h, d4_m_j2h2, d4_m_j2th]
    dsimp only [c1, c2, c3, Low6969Prices.bentGraph, Low6969Prices.bentLift,
      taylorLen77, K1_13.taylorLength, wbPoly77]
    norm_num only; push_cast; rw [hpj]; ring
  have hFj :
      dStep4 c0.1.b c0.1.j c0.1.t c0.2
        (dStep4 c1.1.b c1.1.j c1.1.t c1.2
          (dStep4 c2.1.b c2.1.j c2.1.t c2.2
            (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFj))) 0 0 0 0 = wjPoly77 p.b p.j p.t := by
    change dStep4 (p.b : ℤ) (p.j : ℤ) (p.t : ℤ) 0
      (dStep4 c1.1.b c1.1.j c1.1.t c1.2
        (dStep4 c2.1.b c2.1.j c2.1.t c2.2
          (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFj))) 0 0 0 0 = wjPoly77 p.b p.j p.t
    rw [hc2h, hc3h]
    unfold bentFj
    simp only [dStep4_add, dStep4_const_mul,
      d4_m_h4, d4_m_th3, d4_m_t2h2, d4_m_t3h, d4_m_jh3, d4_m_jth2, d4_m_jt2h, d4_m_j2h2, d4_m_j2th,
      d4_m_bh3, d4_m_bth2, d4_m_bt2h, d4_m_bjh2, d4_m_bjth]
    dsimp only [c1, c2, c3, Low6969Prices.bentGraph, Low6969Prices.bentLift,
      taylorLen77, K1_13.taylorLength, wjPoly77]
    rw [hmax]; norm_num only; push_cast; try rw [hpb]; try rw [hpj]; ring
  have hFt :
      dStep4 c0.1.b c0.1.j c0.1.t c0.2
        (dStep4 c1.1.b c1.1.j c1.1.t c1.2
          (dStep4 c2.1.b c2.1.j c2.1.t c2.2
            (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFt))) 0 0 0 0 = wtPoly77 p.b p.j p.t := by
    change dStep4 (p.b : ℤ) (p.j : ℤ) (p.t : ℤ) 0
      (dStep4 c1.1.b c1.1.j c1.1.t c1.2
        (dStep4 c2.1.b c2.1.j c2.1.t c2.2
          (dStep4 c3.1.b c3.1.j c3.1.t c3.2 bentFt))) 0 0 0 0 = wtPoly77 p.b p.j p.t
    rw [hc2h, hc3h]
    unfold bentFt
    simp only [dStep4_add, dStep4_const_mul,
      d4_m_th3, d4_m_t2h2, d4_m_t3h, d4_m_jh3, d4_m_jth2, d4_m_jt2h, d4_m_j2h2, d4_m_j2th, d4_m_j3h,
      d4_m_bh3, d4_m_bth2, d4_m_bt2h, d4_m_bjh2, d4_m_bjth, d4_m_bj2h]
    dsimp only [c1, c2, c3, Low6969Prices.bentGraph, Low6969Prices.bentLift,
      taylorLen77, K1_13.taylorLength, wtPoly77]
    rw [hmax]; norm_num only; push_cast; try rw [hpb]; try rw [hpj]; ring
  rw [hFb, hFj, hFt]


private def minN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
private def maxN (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
private def s1N (n : ℕ) : ℕ := Nat.div (Nat.mul n (Nat.sub n 1)) 2
private def s2N (n : ℕ) : ℕ := Nat.div (Nat.mul (Nat.mul n (Nat.sub n 1)) (Nat.sub (Nat.mul 2 n) 1)) 6
private def s3N (n : ℕ) : ℕ := let s := s1N n; Nat.mul s s

private theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, cond_true, min_eq_left h]
  · have hf : Nat.ble a b = false := by cases e : Nat.ble a b; rfl; exact absurd (Nat.le_of_ble_eq_true e) h
    rw [hf, cond_false, min_eq_right (by omega)]

private theorem maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, cond_true, max_eq_right h]
  · have hf : Nat.ble a b = false := by cases e : Nat.ble a b; rfl; exact absurd (Nat.le_of_ble_eq_true e) h
    rw [hf, cond_false, max_eq_left (by omega)]

private theorem s1N_eq (n : ℕ) : s1N n = s1Nat n := rfl
private theorem s2N_eq (n : ℕ) : s2N n = s2Nat n := rfl
private theorem s3N_eq (n : ℕ) : s3N n = s3Nat n := rfl

def fastBoxUBN (B J T : ℕ) : ℕ :=
  let b := minN B 4024
  let j := minN J 1679
  let t := minN T 500
  let K := Nat.add (minN (minN t b) (Nat.div j 3)) 1
  let n1 := cond (Nat.ble (Nat.add b 1) j) (minN K (Nat.div (Nat.add (Nat.sub j b) 1) 2)) 0
  let a := Nat.add b 4
  let b2 := Nat.sub a n1
  let p1 := Nat.sub (Nat.div (Nat.mul (Nat.mul (Nat.mul a (Nat.sub a 1)) (Nat.sub a 2)) (Nat.sub a 3)) 24)
                    (Nat.div (Nat.mul (Nat.mul (Nat.mul b2 (Nat.sub b2 1)) (Nat.sub b2 2)) (Nat.sub b2 3)) 24)
  let d0 := Nat.sub K n1
  let d1 := Nat.sub (s1N K) (s1N n1)
  let d2 := Nat.sub (s2N K) (s2N n1)
  let d3 := Nat.sub (s3N K) (s3N n1)
  let C := Nat.add j 2
  let C2 := Nat.mul C C
  let bb2 := Nat.add (Nat.mul 2 b) 2
  let pos := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul bb2 C2) d0) (Nat.mul (Nat.add C2 (Nat.mul (Nat.mul 6 j) C)) d1)) (Nat.mul (Nat.mul 9 bb2) d2)) (Nat.mul 9 d3)
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul j C2) d0) (Nat.mul (Nat.mul (Nat.mul 6 bb2) C) d1)) (Nat.mul (Nat.add (Nat.mul 9 j) (Nat.mul 6 C)) d2)
  Nat.add p1 (Nat.div (Nat.sub pos neg) 8)

theorem fastBoxUBN_eq (B J T : ℕ) : fastBoxUBN B J T = fastBoxUBNat B J T := by
  unfold fastBoxUBN fastBoxUBNat
  simp only [minN_eq, s1N_eq, s2N_eq, s3N_eq]
  have hcond : ∀ b j : ℕ, ∀ x : ℕ,
      cond (Nat.ble (Nat.add b 1) j) x 0 = if b < j then x else 0 := by
    intro b j x
    by_cases h : b < j
    · rw [if_pos h, Nat.ble_eq_true_of_le (show Nat.add b 1 ≤ j by change b + 1 ≤ j; omega), cond_true]
    · have hf : Nat.ble (Nat.add b 1) j = false := by
        cases e : Nat.ble (Nat.add b 1) j
        · rfl
        · have hle : b + 1 ≤ j := Nat.le_of_ble_eq_true e; omega
      rw [if_neg h, hf, cond_false]
  rw [hcond]
  change (let b := min B 4024; let j := min J 1679; let t := min T 500;
    let K := min (min t b) (j / 3) + 1;
    let n1 := if b < j then min K ((j - b + 1) / 2) else 0;
    let a := b + 4; let b2 := a - n1;
    let p1 := a * (a - 1) * (a - 2) * (a - 3) / 24 - b2 * (b2 - 1) * (b2 - 2) * (b2 - 3) / 24;
    let d0 := K - n1; let d1 := s1Nat K - s1Nat n1; let d2 := s2Nat K - s2Nat n1; let d3 := s3Nat K - s3Nat n1;
    let C := j + 2; let C2 := C * C; let bb2 := 2 * b + 2;
    let pos := bb2 * C2 * d0 + (C2 + 6 * j * C) * d1 + 9 * bb2 * d2 + 9 * d3;
    let neg := j * C2 * d0 + 6 * bb2 * C * d1 + (9 * j + 6 * C) * d2;
    p1 + (pos - neg) / 8) = _
  dsimp only
  congr 1; congr 1; congr 1
  · ring
  · ring

theorem ambCount_le_fastBoxUBN (B J T : ℕ) :
    ExpandedGateBox6970.ambCount B J T ≤ fastBoxUBN B J T := by
  rw [fastBoxUBN_eq]; exact ambCount_le_fastBoxUBNat B J T

private def convexCapN (w : ℕ) : ℕ :=
  cond (Nat.ble w 750) (Nat.mul 243000000000000 w)
    (Nat.add 182250000000000000 (Nat.mul 373000000000000 (Nat.sub w 750)))

private theorem convexCapN_eq (w : ℕ) : convexCapN w = convexCap77 w := by
  unfold convexCapN convexCap77
  by_cases h : w ≤ 750
  · rw [Nat.ble_eq_true_of_le h, cond_true, if_pos h]; rfl
  · have hf : Nat.ble w 750 = false := by cases e : Nat.ble w 750; rfl; exact absurd (Nat.le_of_ble_eq_true e) h
    rw [hf, cond_false, if_neg h]; rfl

private def tiltedWeights3N (b j t : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  let j1 := maxN j (Nat.add (Nat.mul 3 t) 3)
  let B := maxN b (Nat.add j1 1)
  let J := j1
  let J2 := Nat.mul J J
  let (wbp, wbn, wjp, wjn, wtp, wtn) :=
    match t with
    | 1 =>
      (Nat.add 660379867458240 (Nat.mul 77187559708800 J2),
       Nat.mul 445971433690560 J,
       Nat.add (Nat.mul 493141341729120 J) (Nat.mul (Nat.mul 154375119417600 B) J),
       Nat.add (Nat.add 480276042678240 (Nat.mul 115781339563200 J2)) (Nat.mul 445971433690560 B),
       Nat.add (Nat.add (Nat.add 780448260576480 (Nat.mul 454546278658080 J2)) (Nat.mul 1560896521152960 B)) (Nat.mul (Nat.mul 102916040506560 B) J2),
       Nat.add (Nat.add (Nat.mul 1183536518981280 J) (Nat.mul (Nat.mul 51458020253280 J2) J)) (Nat.mul (Nat.mul 806176516809600 B) J))
    | T =>
      let T2 := Nat.mul T T
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 68611335283200 T) (Nat.mul 308749468901760 T2)) (Nat.mul (Nat.mul 463121893552320 T2) T)) (Nat.mul 137220104123520 J)) (Nat.mul (Nat.mul 154373964517440 J2) T),
       Nat.add (Nat.add (Nat.mul (Nat.mul 205832979267840 J) T) (Nat.mul (Nat.mul 463121893552320 J) T2)) (Nat.mul 68610052059840 J2),
       Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 205832979267840 J) T) (Nat.mul (Nat.mul 540308875811040 J) T2)) (Nat.mul 102915078089760 J2)) (Nat.mul 137220104123520 B)) (Nat.mul (Nat.mul (Nat.mul 308747929034880 B) J) T),
       Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 34305667641600 T) (Nat.mul 205832979267840 T2)) (Nat.mul (Nat.mul 385934911293600 T2) T)) (Nat.mul 154372681300800 J)) (Nat.mul (Nat.mul 231560946776160 J2) T)) (Nat.mul (Nat.mul 205832979267840 B) T)) (Nat.mul (Nat.mul 463121893552320 B) T2)) (Nat.mul (Nat.mul 137220104119680 B) J),
       Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 34305667641600 T) (Nat.mul 308749468901760 T2)) (Nat.mul (Nat.mul 694682840328480 T2) T)) (Nat.mul 102916489633920 J2)) (Nat.mul (Nat.mul 540308875811040 J2) T)) (Nat.mul 68611335283200 B)) (Nat.mul (Nat.mul 617498937803520 B) T)) (Nat.mul (Nat.mul 1389365680656960 B) T2)) (Nat.mul (Nat.mul 154373964517440 B) J2),
       Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 34305667641600 J) (Nat.mul (Nat.mul 411665958535680 J) T)) (Nat.mul (Nat.mul 1157804733880800 J) T2)) (Nat.mul (Nat.mul 77186982258720 J2) J)) (Nat.mul (Nat.mul 205832979267840 B) J)) (Nat.mul (Nat.mul (Nat.mul 926243787104640 B) J) T))
  (Nat.ble wbn wbp && Nat.ble wtn wtp, Nat.sub wbp wbn, Nat.sub wjp wjn, Nat.sub wjn wjp, Nat.sub wtp wtn)

private def lin3N (wb wjp wjn wt qb qj qt : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul wb qb) (Nat.mul wjp qj)) (Nat.mul wt qt)) (Nat.mul wjn qj)

private theorem lin3N_mono_qb_qt (wb wjp wjn wt : ℕ) {qb1 qb2 qj qt1 qt2 : ℕ}
    (hb : qb1 ≤ qb2) (ht : qt1 ≤ qt2) :
    lin3N wb wjp wjn wt qb1 qj qt1 ≤ lin3N wb wjp wjn wt qb2 qj qt2 := by
  unfold lin3N
  exact Nat.sub_le_sub_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left wb hb) _) (Nat.mul_le_mul_left wt ht)) _

private theorem tiltedSurface_le_lin3N {b j t : ℕ} (ht1 : 1 ≤ t)
    (hok : (tiltedWeights3N b j t).1 = true) (q : Shape) :
    let (_, wb, wjp, wjn, wt) := tiltedWeights3N b j t
    tiltedSurface77 (tiltedShape77 b j t) q ≤ lin3N wb wjp wjn wt q.b q.j q.t := by
  have hb1 : 1 ≤ (tiltedShape77 b j t).b := by unfold tiltedShape77; dsimp only; omega
  have hj2 : 2 ≤ (tiltedShape77 b j t).j := by unfold tiltedShape77; dsimp only; omega
  have hbpj : (tiltedShape77 b j t).j + 1 ≤ (tiltedShape77 b j t).b := by unfold tiltedShape77; dsimp only; omega
  have hB : maxN b (Nat.add (maxN j (Nat.add (Nat.mul 3 t) 3)) 1) = (tiltedShape77 b j t).b := by
    unfold tiltedShape77; simp only [maxN_eq]; change max b (max j (3 * t + 3) + 1) = _; omega
  have hJ : maxN j (Nat.add (Nat.mul 3 t) 3) = (tiltedShape77 b j t).j := by
    unfold tiltedShape77; simp only [maxN_eq]; change max j (3 * t + 3) = _; omega
  have haux : ∀ (wbp wbn wjp wjn wtp wtn : ℕ),
      (Nat.ble wbn wbp && Nat.ble wtn wtp) = true →
      ((((wbp : ℤ) - (wbn : ℤ)) * (q.b : ℤ) + ((wjp : ℤ) - (wjn : ℤ)) * (q.j : ℤ) +
        ((wtp : ℤ) - (wtn : ℤ)) * (q.t : ℤ)).toNat) ≤
        lin3N (Nat.sub wbp wbn) (Nat.sub wjp wjn) (Nat.sub wjn wjp) (Nat.sub wtp wtn) q.b q.j q.t := by
    intro wbp wbn wjp wjn wtp wtn hble
    rw [Bool.and_eq_true] at hble
    have h1 : wbn ≤ wbp := Nat.le_of_ble_eq_true hble.1
    have h2 : wtn ≤ wtp := Nat.le_of_ble_eq_true hble.2
    unfold lin3N
    change _ ≤ ((wbp - wbn) * q.b + (wjp - wjn) * q.j + (wtp - wtn) * q.t) - (wjn - wjp) * q.j
    have hsub1 : ((wbp - wbn : ℕ) : ℤ) = (wbp : ℤ) - (wbn : ℤ) := by omega
    have hsub2 : ((wtp - wtn : ℕ) : ℤ) = (wtp : ℤ) - (wtn : ℤ) := by omega
    have hsubJ : ((wjp - wjn : ℕ) : ℤ) - ((wjn - wjp : ℕ) : ℤ) = (wjp : ℤ) - (wjn : ℤ) := by omega
    have hlin : (((wbp : ℤ) - (wbn : ℤ)) * (q.b : ℤ) + ((wjp : ℤ) - (wjn : ℤ)) * (q.j : ℤ) +
        ((wtp : ℤ) - (wtn : ℤ)) * (q.t : ℤ)) =
        (((wbp - wbn) * q.b + (wjp - wjn) * q.j + (wtp - wtn) * q.t : ℕ) : ℤ) -
          (((wjn - wjp) * q.j : ℕ) : ℤ) := by
      push_cast; rw [hsub1, hsub2, ← hsubJ]; ring
    rw [hlin]; omega
  rw [tiltedSurface77_eq_signedZ]
  rcases Nat.eq_or_lt_of_le ht1 with rfl | ht2
  · rw [tiltedSurfaceSignedZ_poly_t1 _ _ hb1 hj2 hbpj rfl]
    unfold tiltedWeights3N at hok ⊢
    dsimp only at hok ⊢
    rw [hB, hJ] at hok ⊢
    set B := (tiltedShape77 b j 1).b
    set J := (tiltedShape77 b j 1).j
    have heq := haux
      (Nat.add 660379867458240 (Nat.mul 77187559708800 (Nat.mul J J)))
      (Nat.mul 445971433690560 J)
      (Nat.add (Nat.mul 493141341729120 J) (Nat.mul (Nat.mul 154375119417600 B) J))
      (Nat.add (Nat.add 480276042678240 (Nat.mul 115781339563200 (Nat.mul J J))) (Nat.mul 445971433690560 B))
      (Nat.add (Nat.add (Nat.add 780448260576480 (Nat.mul 454546278658080 (Nat.mul J J))) (Nat.mul 1560896521152960 B)) (Nat.mul (Nat.mul 102916040506560 B) (Nat.mul J J)))
      (Nat.add (Nat.add (Nat.mul 1183536518981280 J) (Nat.mul (Nat.mul 51458020253280 (Nat.mul J J)) J)) (Nat.mul (Nat.mul 806176516809600 B) J))
      hok
    have hlhs : wbPoly77_t1 B J * (q.b : ℤ) + wjPoly77_t1 B J * (q.j : ℤ) + wtPoly77_t1 B J * (q.t : ℤ) =
        (((Nat.add 660379867458240 (Nat.mul 77187559708800 (Nat.mul J J)) : ℕ) : ℤ) -
          ((Nat.mul 445971433690560 J : ℕ) : ℤ)) * (q.b : ℤ) +
        (((Nat.add (Nat.mul 493141341729120 J) (Nat.mul (Nat.mul 154375119417600 B) J) : ℕ) : ℤ) -
          ((Nat.add (Nat.add 480276042678240 (Nat.mul 115781339563200 (Nat.mul J J))) (Nat.mul 445971433690560 B) : ℕ) : ℤ)) * (q.j : ℤ) +
        (((Nat.add (Nat.add (Nat.add 780448260576480 (Nat.mul 454546278658080 (Nat.mul J J))) (Nat.mul 1560896521152960 B)) (Nat.mul (Nat.mul 102916040506560 B) (Nat.mul J J)) : ℕ) : ℤ) -
          ((Nat.add (Nat.add (Nat.mul 1183536518981280 J) (Nat.mul (Nat.mul 51458020253280 (Nat.mul J J)) J)) (Nat.mul (Nat.mul 806176516809600 B) J) : ℕ) : ℤ)) * (q.t : ℤ) := by
      unfold wbPoly77_t1 wjPoly77_t1 wtPoly77_t1
      change _ = (((660379867458240 + 77187559708800 * (J * J) : ℕ) : ℤ) - ((445971433690560 * J : ℕ) : ℤ)) * (q.b : ℤ) +
        (((493141341729120 * J + 154375119417600 * B * J : ℕ) : ℤ) - ((480276042678240 + 115781339563200 * (J * J) + 445971433690560 * B : ℕ) : ℤ)) * (q.j : ℤ) +
        (((780448260576480 + 454546278658080 * (J * J) + 1560896521152960 * B + 102916040506560 * B * (J * J) : ℕ) : ℤ) -
          ((1183536518981280 * J + 51458020253280 * (J * J) * J + 806176516809600 * B * J : ℕ) : ℤ)) * (q.t : ℤ)
      push_cast; ring
    rw [hlhs]; exact heq
  · have ht2' : 2 ≤ t := by omega
    obtain ⟨t'', rfl⟩ : ∃ t'', t = t'' + 2 := ⟨t - 2, by omega⟩
    rw [tiltedSurfaceSignedZ_poly _ _ hb1 hj2 hbpj ht2']
    unfold tiltedWeights3N at hok ⊢
    dsimp only at hok ⊢
    rw [hB, hJ] at hok ⊢
    set B := (tiltedShape77 b j (t'' + 2)).b
    set J := (tiltedShape77 b j (t'' + 2)).j
    set T := t'' + 2
    have hT : (tiltedShape77 b j T).t = T := rfl
    rw [hT]
    have heq := haux
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 68611335283200 T) (Nat.mul 308749468901760 (Nat.mul T T))) (Nat.mul (Nat.mul 463121893552320 (Nat.mul T T)) T)) (Nat.mul 137220104123520 J)) (Nat.mul (Nat.mul 154373964517440 (Nat.mul J J)) T))
      (Nat.add (Nat.add (Nat.mul (Nat.mul 205832979267840 J) T) (Nat.mul (Nat.mul 463121893552320 J) (Nat.mul T T))) (Nat.mul 68610052059840 (Nat.mul J J)))
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 205832979267840 J) T) (Nat.mul (Nat.mul 540308875811040 J) (Nat.mul T T))) (Nat.mul 102915078089760 (Nat.mul J J))) (Nat.mul 137220104123520 B)) (Nat.mul (Nat.mul (Nat.mul 308747929034880 B) J) T))
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 34305667641600 T) (Nat.mul 205832979267840 (Nat.mul T T))) (Nat.mul (Nat.mul 385934911293600 (Nat.mul T T)) T)) (Nat.mul 154372681300800 J)) (Nat.mul (Nat.mul 231560946776160 (Nat.mul J J)) T)) (Nat.mul (Nat.mul 205832979267840 B) T)) (Nat.mul (Nat.mul 463121893552320 B) (Nat.mul T T))) (Nat.mul (Nat.mul 137220104119680 B) J))
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 34305667641600 T) (Nat.mul 308749468901760 (Nat.mul T T))) (Nat.mul (Nat.mul 694682840328480 (Nat.mul T T)) T)) (Nat.mul 102916489633920 (Nat.mul J J))) (Nat.mul (Nat.mul 540308875811040 (Nat.mul J J)) T)) (Nat.mul 68611335283200 B)) (Nat.mul (Nat.mul 617498937803520 B) T)) (Nat.mul (Nat.mul 1389365680656960 B) (Nat.mul T T))) (Nat.mul (Nat.mul 154373964517440 B) (Nat.mul J J)))
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 34305667641600 J) (Nat.mul (Nat.mul 411665958535680 J) T)) (Nat.mul (Nat.mul 1157804733880800 J) (Nat.mul T T))) (Nat.mul (Nat.mul 77186982258720 (Nat.mul J J)) J)) (Nat.mul (Nat.mul 205832979267840 B) J)) (Nat.mul (Nat.mul (Nat.mul 926243787104640 B) J) T))
      hok
    have hlhs : wbPoly77 B J T * (q.b : ℤ) + wjPoly77 B J T * (q.j : ℤ) + wtPoly77 B J T * (q.t : ℤ) =
        (((68611335283200 * T + 308749468901760 * (T * T) + 463121893552320 * (T * T) * T + 137220104123520 * J + 154373964517440 * (J * J) * T : ℕ) : ℤ) -
          ((205832979267840 * J * T + 463121893552320 * J * (T * T) + 68610052059840 * (J * J) : ℕ) : ℤ)) * (q.b : ℤ) +
        (((205832979267840 * J * T + 540308875811040 * J * (T * T) + 102915078089760 * (J * J) + 137220104123520 * B + 308747929034880 * B * J * T : ℕ) : ℤ) -
          ((34305667641600 * T + 205832979267840 * (T * T) + 385934911293600 * (T * T) * T + 154372681300800 * J + 231560946776160 * (J * J) * T + 205832979267840 * B * T + 463121893552320 * B * (T * T) + 137220104119680 * B * J : ℕ) : ℤ)) * (q.j : ℤ) +
        (((34305667641600 * T + 308749468901760 * (T * T) + 694682840328480 * (T * T) * T + 102916489633920 * (J * J) + 540308875811040 * (J * J) * T + 68611335283200 * B + 617498937803520 * B * T + 1389365680656960 * B * (T * T) + 154373964517440 * B * (J * J) : ℕ) : ℤ) -
          ((34305667641600 * J + 411665958535680 * J * T + 1157804733880800 * J * (T * T) + 77186982258720 * (J * J) * J + 205832979267840 * B * J + 926243787104640 * B * J * T : ℕ) : ℤ)) * (q.t : ℤ) := by
      unfold wbPoly77 wjPoly77 wtPoly77; push_cast; ring
    rw [hlhs]; exact heq

/-! ### Exact `O(1)`-Flat + Pure-`Nat` Taper Verification of All `335` Boxes & `6` Schedules -/

private def denRaw (u : ℕ) : ℕ :=
  let q := Nat.div u 6
  let r := Nat.mod u 6
  Nat.add (Nat.add (Nat.add (Nat.add 1 (Nat.div (Nat.mul r (Nat.add r 1)) 2))
    (Nat.mul q (Nat.add (Nat.add 22 (Nat.mul 7 r)) (Nat.div (Nat.mul r (Nat.sub r 1)) 2))))
    (Nat.mul (Nat.add 57 (Nat.mul 6 r)) (Nat.div (Nat.mul q (Nat.sub q 1)) 2)))
    (Nat.mul (Nat.mul (Nat.mul 6 q) (Nat.sub q 1)) (Nat.sub q 2))

private def dgRaw (v c : ℕ) : ℕ := cond (Nat.ble c v) (denRaw (Nat.sub v c)) 0

private def cumPRaw (d u : ℕ) : ℕ :=
  let V := minN u (Nat.mul 3 d)
  Nat.add (Nat.add (Nat.add (dgRaw V 0) (dgRaw V (Nat.add (Nat.mul 2 d) 3)))
    (dgRaw V (Nat.add (Nat.mul 2 d) 4))) (dgRaw V (Nat.add (Nat.mul 2 d) 5))

private def cumQRaw (d u : ℕ) : ℕ :=
  let V := minN u (Nat.mul 3 d)
  Nat.add (Nat.add (Nat.add (dgRaw V (Nat.add d 1)) (dgRaw V (Nat.add d 2)))
    (dgRaw V (Nat.add d 3))) (dgRaw V (Nat.add (Nat.mul 3 d) 6))

private def taperCapRaw (q : ℕ) : ℕ :=
  cond (Nat.ble q 3513) 1679 (Nat.div (Nat.sub 131312 (Nat.mul 26 q)) 25)

private def gradeCapRaw (q : ℕ) : ℕ := minN q (taperCapRaw q)

private theorem denRaw_eq (u : ℕ) : denRaw u = Low6969GateCell.denN u := rfl
private theorem dgRaw_eq (v c : ℕ) : dgRaw v c = Low6969GateCell.dg v c := rfl

private theorem cumPRaw_eq (d u : ℕ) : cumPRaw d u = Low6969GateCell.cumP d u := by
  unfold cumPRaw Low6969GateCell.cumP Low6969GateCell.cumPV
  simp only [minN_eq, dgRaw_eq]; rfl

private theorem cumQRaw_eq (d u : ℕ) : cumQRaw d u = Low6969GateCell.cumQ d u := by
  unfold cumQRaw Low6969GateCell.cumQ Low6969GateCell.cumQV
  simp only [minN_eq, dgRaw_eq]; rfl

private theorem taperCapRaw_eq (q : ℕ) : taperCapRaw q = ExpandedTaper6970.cap q := by
  unfold taperCapRaw ExpandedTaper6970.cap
  by_cases h : q < 3514
  · rw [if_pos h, Nat.ble_eq_true_of_le (by omega), cond_true]
  · have hf : Nat.ble q 3513 = false := by
      cases e : Nat.ble q 3513; rfl; exact absurd (Nat.le_of_ble_eq_true e) (by omega)
    rw [if_neg h, hf, cond_false]; rfl

private theorem gradeCapRaw_eq (q : ℕ) : gradeCapRaw q = ExpandedColumns6970.gradeCap q := by
  unfold gradeCapRaw ExpandedColumns6970.gradeCap
  rw [minN_eq, taperCapRaw_eq]

def exact4dO1Raw (b j t : ℕ) : ℕ :=
  let K := Nat.add (minN (minN t b) (Nat.div j 3)) 1
  let d0 := K
  let d1 := s1N K
  let d2 := s2N K
  let d3 := s3N K
  let C := Nat.add j 2
  let C2 := Nat.mul C C
  let bb2 := Nat.add (Nat.mul 2 b) 2
  let pos := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul bb2 C2) d0)
    (Nat.mul (Nat.add C2 (Nat.mul (Nat.mul 6 j) C)) d1))
    (Nat.mul (Nat.mul 9 bb2) d2)) (Nat.mul 9 d3)
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul j C2) d0)
    (Nat.mul (Nat.mul (Nat.mul 6 bb2) C) d1))
    (Nat.mul (Nat.add (Nat.mul 9 j) (Nat.mul 6 C)) d2)
  let jpar := Nat.mod j 2
  let k0 := Nat.sub 1 jpar
  let cntOdd := Nat.div (Nat.add K jpar) 2
  let sumK := Nat.mul cntOdd (Nat.sub (Nat.add k0 cntOdd) 1)
  let oddCorr := Nat.add (Nat.mul (Nat.sub bb2 j) cntOdd) sumK
  Nat.div (Nat.sub (Nat.sub pos neg) oddCorr) 8

private theorem card_strip3_eq (B J : ℕ) (hJB : J ≤ B) :
    8 * ((((Finset.range (J / 2 + 1)).sigma fun m2 =>
        (Finset.range (J - 2 * m2 + 1)).sigma fun m1 =>
          Finset.range (B - m2 - m1 + 1)).card : ℕ) : ℤ) =
      (2 * (B : ℤ) - (J : ℤ) + 2) * (((J : ℤ) + 2) ^ 2 - ((J % 2 : ℕ) : ℤ)) := by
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
      · intro k hk; exact ⟨R - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
          by have := Finset.mem_range.mp hk; omega⟩
      · intro m1 hm1; have := Finset.mem_range.mp hm1; omega
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Finset.sum_range_id]
    obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self (R + 1)).two_dvd
    have hk' : (R + 1) * R = 2 * k := hk
    have hdiv : (R + 1) * R / 2 = k := by rw [hk', Nat.mul_div_cancel_left k (by decide : 0 < 2)]
    rw [show R + 1 - 1 = R from rfl, hdiv]
    have : 2 * ((R + 1) * (B - m2 - R + 1) + k) = (R + 1) * (2 * (B - m2 - R + 1) + R) := by
      calc 2 * ((R + 1) * (B - m2 - R + 1) + k) = 2 * ((R + 1) * (B - m2 - R + 1)) + 2 * k := by ring
        _ = 2 * ((R + 1) * (B - m2 - R + 1)) + (R + 1) * R := by rw [← hk']
        _ = (R + 1) * (2 * (B - m2 - R + 1) + R) := by ring
    rw [this]; congr 1; omega
  have h2sum : 2 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
      (B - m2 - m1 + 1) =
      (∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1)) * (2 * B - J + 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl hinner
  have hodd_sum : 4 * ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1) + J % 2 = (J + 2) ^ 2 := by
    have hex : ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1) =
        (J / 2 + 1) * (J + 1 - J / 2) := by
      have hstep : ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1) +
          2 * ∑ m2 ∈ Finset.range (J / 2 + 1), m2 =
          ∑ _ ∈ Finset.range (J / 2 + 1), (J + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m2 hm2 => ?_
        have := Finset.mem_range.mp hm2; omega
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id] at hstep
      obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self (J / 2 + 1)).two_dvd
      have hk' : (J / 2 + 1) * (J / 2) = 2 * k := hk
      have hdiv : (J / 2 + 1) * (J / 2) / 2 = k := by rw [hk', Nat.mul_div_cancel_left k (by decide : 0 < 2)]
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
      rw [h1', h]; have : (J + 2) ^ 2 = 4 * ((q + 1) * (q + 1)) := by rw [hJ]; ring
      omega
    · have hJ : J = 2 * q + 1 := by omega
      have h1' : J + 1 - q = q + 2 := by omega
      rw [h1', h]; have : (J + 2) ^ 2 = 4 * ((q + 1) * (q + 2)) + 1 := by rw [hJ]; ring
      omega
  have h8z : ((8 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
      (B - m2 - m1 + 1) : ℕ) : ℤ) =
      (((2 * B - J + 2 : ℕ) : ℤ)) * (((J + 2) ^ 2 : ℕ) - (J % 2 : ℕ)) := by
    have h4z : ((4 * ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1) : ℕ) : ℤ) =
        (((J + 2) ^ 2 : ℕ) : ℤ) - ((J % 2 : ℕ) : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hodd_sum; rw [Nat.cast_add] at this; linarith
    have h8eq : 8 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
        (B - m2 - m1 + 1) =
        (4 * ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1)) * (2 * B - J + 2) := by
      calc 8 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
            (B - m2 - m1 + 1)
          = 4 * (2 * ∑ m2 ∈ Finset.range (J / 2 + 1), ∑ m1 ∈ Finset.range (J - 2 * m2 + 1),
              (B - m2 - m1 + 1)) := by ring
        _ = (4 * ∑ m2 ∈ Finset.range (J / 2 + 1), (J - 2 * m2 + 1)) * (2 * B - J + 2) := by
              rw [h2sum]; ring
    rw [h8eq, Nat.cast_mul, h4z]; ring
  have hcast : (((2 * B - J + 2) : ℕ) : ℤ) = 2 * (B : ℤ) - (J : ℤ) + 2 := by omega
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, hcast] using h8z

private theorem oddCorr_sum_eq (b j K : ℕ) (hjb : j ≤ b) :
    ∑ k ∈ Finset.range K, ((2 * b + 2 - j + k) * ((j + k) % 2)) =
      (2 * b + 2 - j) * ((K + j % 2) / 2) +
        ((K + j % 2) / 2) * (1 - j % 2 + (K + j % 2) / 2 - 1) := by
  induction K with
  | zero =>
    have h0 : (0 + j % 2) / 2 = 0 := by omega
    simp [h0]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hpar : (j + K) % 2 = 0 ∨ (j + K) % 2 = 1 := by omega
    rcases hpar with hev | hodd
    · have hc : (K + 1 + j % 2) / 2 = (K + j % 2) / 2 := by omega
      rw [hev, hc]; simp
    · set c := (K + j % 2) / 2
      set r := 1 - j % 2
      have hc1 : (K + 1 + j % 2) / 2 = c + 1 := by omega
      have hKeq : K = 2 * c + r := by omega
      rw [hodd, hc1, mul_one]
      have hstep : (c + 1) * (r + (c + 1) - 1) = c * (r + c - 1) + K := by
        rcases Nat.eq_zero_or_pos c with hc0 | hcpos
        · rw [hc0] at hKeq ⊢
          have e0 : r + (0 + 1) - 1 = r := by omega
          rw [e0]; omega
        · obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          rw [hc'] at hKeq ⊢
          have e1 : r + (c' + 1 + 1) - 1 = r + c' + 1 := by omega
          have e2 : r + (c' + 1) - 1 = r + c' := by omega
          rw [e1, e2, hKeq]; ring
      rw [hstep, Nat.mul_add, mul_one]; omega

theorem exact4dO1Raw_eq (b j t : ℕ) (hb : b ≤ 4024) (hj : j ≤ 1679) (ht : t ≤ 500)
    (hjb : j ≤ b) (hcap : ∀ q ≤ b, j ≤ ExpandedTaper6970.cap q) :
    exact4dO1Raw b j t = ExpandedGateBox6970.ambCount b j t := by
  let K := min (min t b) (j / 3) + 1
  let fib (k : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.range ((j - 3 * k) / 2 + 1)).sigma fun m2 =>
      (Finset.range (j - 3 * k - 2 * m2 + 1)).sigma fun m1 =>
        Finset.range (b - k - m2 - m1 + 1)
  let dom : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) := (Finset.range K).sigma fib
  have hcard : ExpandedGateBox6970.ambCount b j t = dom.card := by
    unfold ExpandedGateBox6970.ambCount
    refine Finset.card_bij (fun m _ => ⟨m 3, ⟨m 2, ⟨m 1, m 0⟩⟩⟩) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hcol, hfit⟩ := Finset.mem_filter.mp hm
      set m0 := m 0; set m1 := m 1; set m2 := m 2; set m3 := m 3
      have hb_m : m0 + m1 + m2 + m3 ≤ b := by
        have h1 := hfit.1; rw [ExpandedColumns6970.sumGrade] at h1; exact h1
      have hj_m : m1 + 2 * m2 + 3 * m3 ≤ j := by
        have h1 := hfit.2.1; rw [ExpandedColumns6970.sumOld] at h1; exact h1
      have ht_m : m3 ≤ t := hfit.2.2
      change (⟨m3, ⟨m2, ⟨m1, m0⟩⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ dom
      simp only [dom, fib, Finset.mem_sigma, Finset.mem_range]
      exact ⟨by dsimp [K]; omega, by omega, by omega, by omega⟩
    · intro m1 _ m2 _ heq
      have h3 : m1 3 = m2 3 := congrArg Sigma.fst heq
      have h2 : m1 2 = m2 2 := by simpa using congrArg (fun x => x.2.1) heq
      have h1 : m1 1 = m2 1 := by simpa using congrArg (fun x => x.2.2.1) heq
      have h0 : m1 0 = m2 0 := by simpa using congrArg (fun x => x.2.2.2) heq
      ext i; fin_cases i <;> assumption
    · intro ⟨k, ⟨m2, ⟨m1, m0⟩⟩⟩ hx
      obtain ⟨hk, hm⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hm2, hm'⟩ := Finset.mem_sigma.mp hm
      obtain ⟨hm1, hm0⟩ := Finset.mem_sigma.mp hm'
      have hk' : k < K := Finset.mem_range.mp hk
      have hm2' : m2 < (j - 3 * k) / 2 + 1 := Finset.mem_range.mp hm2
      have hm1' : m1 < j - 3 * k - 2 * m2 + 1 := Finset.mem_range.mp hm1
      have hm0' : m0 < b - k - m2 - m1 + 1 := Finset.mem_range.mp hm0
      let e : K1_13_2_2.JetExp := Finsupp.equivFunOnFinite.symm ![m0, m1, m2, k]
      have he0 : e 0 = m0 := rfl
      have he1 : e 1 = m1 := rfl
      have he2 : e 2 = m2 := rfl
      have he3 : e 3 = k := rfl
      have hq : e.weight K1_13_2_2.gradeWeight = m0 + m1 + m2 + k := by
        rw [ExpandedColumns6970.sumGrade, he0, he1, he2, he3]
      have hold : e.weight K1_13_2_2.oldWeight = m1 + 2 * m2 + 3 * k := by
        rw [ExpandedColumns6970.sumOld, he1, he2, he3]
      have hkb : k ≤ b := by dsimp [K] at hk'; omega
      have hkj : 3 * k ≤ j := by dsimp [K] at hk'; omega
      have hkt : k ≤ t := by dsimp [K] at hk'; omega
      have hqb : m0 + m1 + m2 + k ≤ b := by omega
      have hjok : m1 + 2 * m2 + 3 * k ≤ j := by omega
      have hcapq : m1 + m2 + k ≤ ExpandedTaper6970.cap (e.weight K1_13_2_2.gradeWeight) := by
        rw [hq]; exact (by omega : m1 + m2 + k ≤ j).trans (hcap (m0 + m1 + m2 + k) hqb)
      refine ⟨e, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr
          ⟨hq.trans_le (hqb.trans hb), hold.trans_le (hjok.trans hj), he3.trans_le (hkt.trans ht),
           by simpa [he1, he2, he3] using hcapq⟩
      · exact ⟨hq.trans_le hqb, hold.trans_le hjok, he3.trans_le hkt⟩
  have h8 : 8 * (dom.card : ℤ) =
      ((2 * b + 2) * (j + 2) * (j + 2) * K + ((j + 2) * (j + 2) + 6 * j * (j + 2)) * s1Nat K +
        9 * (2 * b + 2) * s2Nat K + 9 * s3Nat K : ℕ) -
      (j * (j + 2) * (j + 2) * K + 6 * (2 * b + 2) * (j + 2) * s1Nat K +
        (9 * j + 6 * (j + 2)) * s2Nat K : ℕ) -
      ((2 * b + 2 - j) * ((K + j % 2) / 2) +
        ((K + j % 2) / 2) * (1 - j % 2 + (K + j % 2) / 2 - 1) : ℕ) := by
    rw [Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    have hpt (k : ℕ) (hk : k ∈ Finset.range K) :
        8 * ((fib k).card : ℤ) =
          ((2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2) ^ 2 +
            (((j : ℤ) + 2) ^ 2 - 6 * (2 * (b : ℤ) - (j : ℤ) + 2) * ((j : ℤ) + 2)) * (k : ℤ) +
            (9 * (2 * (b : ℤ) - (j : ℤ) + 2) - 6 * ((j : ℤ) + 2)) * ((k : ℤ) ^ 2) +
            9 * ((k : ℤ) ^ 3)) -
          (((2 * b + 2 - j + k) * ((j + k) % 2) : ℕ) : ℤ) := by
      have hk' : k < K := Finset.mem_range.mp hk
      have hkb : k ≤ b := by dsimp [K] at hk'; omega
      have hkj : 3 * k ≤ j := by dsimp [K] at hk'; omega
      have hc := card_strip3_eq (b - k) (j - 3 * k) (by omega)
      change 8 * ((fib k).card : ℤ) = _ at hc
      rw [hc]
      have hbk : ((b - k : ℕ) : ℤ) = (b : ℤ) - (k : ℤ) := by omega
      have hjk : ((j - 3 * k : ℕ) : ℤ) = (j : ℤ) - 3 * (k : ℤ) := by omega
      have hmod : (j - 3 * k) % 2 = (j + k) % 2 := by omega
      have hbj : ((2 * b + 2 - j : ℕ) : ℤ) = 2 * (b : ℤ) + 2 - (j : ℤ) := by omega
      rw [hbk, hjk, hmod]
      push_cast; rw [hbj]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Nat.cast_sum, oddCorr_sum_eq b j K hjb]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← s1Z_eq, ← s2Z_eq, ← s3Z_eq, ← s1Nat_eq, ← s2Nat_eq, ← s3Nat_eq]
    push_cast; ring
  rw [hcard]
  unfold exact4dO1Raw
  simp only [minN_eq, s1N_eq, s2N_eq, s3N_eq]
  change _ = dom.card
  set pos := (2 * b + 2) * ((j + 2) * (j + 2)) * K + ((j + 2) * (j + 2) + 6 * j * (j + 2)) * s1Nat K +
      9 * (2 * b + 2) * s2Nat K + 9 * s3Nat K
  set neg := j * ((j + 2) * (j + 2)) * K + 6 * (2 * b + 2) * (j + 2) * s1Nat K +
      (9 * j + 6 * (j + 2)) * s2Nat K
  set oc := (2 * b + 2 - j) * ((K + j % 2) / 2) +
      ((K + j % 2) / 2) * (1 - j % 2 + (K + j % 2) / 2 - 1)
  have h8' : 8 * (dom.card : ℤ) = (pos : ℤ) - (neg : ℤ) - (oc : ℤ) := by
    rw [h8]; dsimp only [pos, neg, oc]; push_cast; ring
  have hpos_ge : neg + oc ≤ pos := by omega
  have h8n : 8 * dom.card = pos - neg - oc := by omega
  change (pos - neg - oc) / 8 = dom.card
  rw [← h8n, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

private def checkBoxGo (cnt jj tt flatVal : ℕ) (q accP accN : ℕ) : ℕ → Bool
  | 0 => Nat.ble (Nat.add cnt accN) (Nat.add flatVal accP)
  | fuel + 1 =>
    let d := gradeCapRaw q
    let p1 := cumPRaw d jj
    let q1 := cumQRaw d jj
    let has2 := Nat.ble (Nat.add tt 1) d && Nat.ble (Nat.mul 3 (Nat.add tt 1)) jj
    let p2 := cond has2 (cumQRaw (Nat.sub d (Nat.add tt 1)) (Nat.sub jj (Nat.mul 3 (Nat.add tt 1)))) 0
    let q2 := cond has2 (cumPRaw (Nat.sub d (Nat.add tt 1)) (Nat.sub jj (Nat.mul 3 (Nat.add tt 1)))) 0
    checkBoxGo cnt jj tt flatVal (Nat.add q 1) (Nat.add (Nat.add accP p1) p2) (Nat.add (Nat.add accN q1) q2) fuel

def checkBoxRaw (b j t cnt : ℕ) : Bool :=
  let bb := minN b 4024
  let jj := minN j 1679
  let tt := minN t 500
  let qFlat := minN bb (maxN 3513 (Nat.div (Nat.sub 131312 (Nat.mul 25 jj)) 26))
  let flatVal := exact4dO1Raw qFlat jj tt
  Nat.ble jj qFlat && checkBoxGo cnt jj tt flatVal (Nat.add qFlat 1) 0 0 (Nat.sub bb qFlat)

theorem checkBoxRaw_sound {b j t cnt : ℕ} (h : checkBoxRaw b j t cnt = true) :
    cnt ≤ ExpandedGateBox6970.ambCount b j t := by
  unfold checkBoxRaw at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hjjq, hgo⟩ := h
  set bb := min b 4024
  set jj := min j 1679
  set tt := min t 500
  set qFlat := min bb (max 3513 ((131312 - 25 * jj) / 26))
  have hbb_eq : minN b 4024 = bb := minN_eq b 4024
  have hjj_eq : minN j 1679 = jj := minN_eq j 1679
  have htt_eq : minN t 500 = tt := minN_eq t 500
  have hqF_eq : minN (minN b 4024) (maxN 3513 (Nat.div (Nat.sub 131312 (Nat.mul 25 (minN j 1679))) 26)) = qFlat := by
    simp only [hbb_eq, hjj_eq, minN_eq, maxN_eq]; rfl
  have hjj_le : jj ≤ qFlat := by
    change Nat.ble (minN j 1679) (minN (minN b 4024) (maxN 3513 (Nat.div (Nat.sub 131312 (Nat.mul 25 (minN j 1679))) 26))) = true at hjjq
    rw [hqF_eq, hjj_eq] at hjjq
    exact Nat.le_of_ble_eq_true hjjq
  have hcap : ∀ q ≤ qFlat, jj ≤ ExpandedTaper6970.cap q := by
    intro q hq
    unfold ExpandedTaper6970.cap
    split_ifs with hlt
    · dsimp [jj]; omega
    · have hq2 : q ≤ (131312 - 25 * jj) / 26 := by dsimp [qFlat] at hq; omega
      have h26 : 26 * q ≤ 131312 - 25 * jj := by omega
      omega
  have hflat : exact4dO1Raw qFlat jj tt = ExpandedGateBox6970.ambCount qFlat jj tt :=
    exact4dO1Raw_eq qFlat jj tt (by dsimp [qFlat, bb]; omega) (by dsimp [jj]; omega)
      (by dsimp [tt]; omega) hjj_le hcap
  have hstep_z (q : ℕ) :
      let d := gradeCapRaw q
      let p1 := cumPRaw d jj
      let q1 := cumQRaw d jj
      let has2 := Nat.ble (Nat.add tt 1) d && Nat.ble (Nat.mul 3 (Nat.add tt 1)) jj
      let p2 := cond has2 (cumQRaw (Nat.sub d (Nat.add tt 1)) (Nat.sub jj (Nat.mul 3 (Nat.add tt 1)))) 0
      let q2 := cond has2 (cumPRaw (Nat.sub d (Nat.add tt 1)) (Nat.sub jj (Nat.mul 3 (Nat.add tt 1)))) 0
      ((p1 + p2 : ℕ) : ℤ) - ((q1 + q2 : ℕ) : ℤ) =
        Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap q) jj tt := by
    dsimp only
    rw [gradeCapRaw_eq, cumPRaw_eq, cumQRaw_eq, cumPRaw_eq, cumQRaw_eq]
    unfold Low6969GateCell.cappedN
    have hsub : ExpandedColumns6970.gradeCap q - tt - 1 = ExpandedColumns6970.gradeCap q - (tt + 1) := by omega
    rw [hsub]
    cases (Nat.ble (tt + 1) (ExpandedColumns6970.gradeCap q) && Nat.ble (3 * (tt + 1)) jj) <;>
      simp <;> ring
  have hgo_inv : ∀ fuel q accP accN,
      checkBoxGo cnt jj tt (exact4dO1Raw qFlat jj tt) q accP accN fuel = true →
      (cnt : ℤ) + (accN : ℤ) ≤
        (exact4dO1Raw qFlat jj tt : ℤ) + (accP : ℤ) +
          ∑ i ∈ Finset.range fuel, Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap (q + i)) jj tt := by
    intro fuel
    induction fuel with
    | zero =>
      intro q accP accN hg
      unfold checkBoxGo at hg
      have hle : cnt + accN ≤ exact4dO1Raw qFlat jj tt + accP := Nat.le_of_ble_eq_true hg
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      omega
    | succ f ih =>
      intro q accP accN hg
      unfold checkBoxGo at hg
      have hrec := ih (q + 1) _ _ hg
      have hst := hstep_z q
      have hsum_split : ∑ i ∈ Finset.range (f + 1),
          Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap (q + i)) jj tt =
          Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap q) jj tt +
          ∑ i ∈ Finset.range f,
            Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap (q + 1 + i)) jj tt := by
        rw [Finset.sum_range_succ']
        simp only [add_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show q + (i + 1) = q + 1 + i by omega]
      rw [hsum_split]
      set d := gradeCapRaw q
      set p1 := cumPRaw d jj
      set q1 := cumQRaw d jj
      set has2 := Nat.ble (Nat.add tt 1) d && Nat.ble (Nat.mul 3 (Nat.add tt 1)) jj
      set p2 := cond has2 (cumQRaw (Nat.sub d (Nat.add tt 1)) (Nat.sub jj (Nat.mul 3 (Nat.add tt 1)))) 0
      set q2 := cond has2 (cumPRaw (Nat.sub d (Nat.add tt 1)) (Nat.sub jj (Nat.mul 3 (Nat.add tt 1)))) 0
      change (cnt : ℤ) + ((accN + q1 + q2 : ℕ) : ℤ) ≤
        (exact4dO1Raw qFlat jj tt : ℤ) + ((accP + p1 + p2 : ℕ) : ℤ) + _ at hrec
      change ((p1 + p2 : ℕ) : ℤ) - ((q1 + q2 : ℕ) : ℤ) = _ at hst
      push_cast at hrec hst
      linarith
  have hgo' : checkBoxGo cnt jj tt (exact4dO1Raw qFlat jj tt) (qFlat + 1) 0 0 (bb - qFlat) = true := by
    change checkBoxGo cnt (minN j 1679) (minN t 500)
      (exact4dO1Raw (minN (minN b 4024) (maxN 3513 (Nat.div (Nat.sub 131312 (Nat.mul 25 (minN j 1679))) 26)))
        (minN j 1679) (minN t 500))
      (Nat.add (minN (minN b 4024) (maxN 3513 (Nat.div (Nat.sub 131312 (Nat.mul 25 (minN j 1679))) 26))) 1)
      0 0 (Nat.sub (minN b 4024) (minN (minN b 4024) (maxN 3513 (Nat.div (Nat.sub 131312 (Nat.mul 25 (minN j 1679))) 26)))) = true at hgo
    rw [hqF_eq, hbb_eq, hjj_eq, htt_eq] at hgo
    exact hgo
  have hmain := hgo_inv (bb - qFlat) (qFlat + 1) 0 0 hgo'
  simp only [Nat.cast_zero, add_zero] at hmain
  rw [hflat] at hmain
  have hqF_le_bb : qFlat ≤ bb := by dsimp [qFlat]; omega
  have hIco : ∑ i ∈ Finset.range (bb - qFlat),
      Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap (qFlat + 1 + i)) jj tt =
      ∑ q ∈ Finset.Ico (qFlat + 1) (bb + 1),
        Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap q) jj tt := by
    refine Finset.sum_bij (fun i _ => qFlat + 1 + i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
    · intro a _ c _ h; omega
    · intro q hq; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hq
      exact ⟨q - (qFlat + 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hIco] at hmain
  have hcnt_b : (ExpandedGateBox6970.ambCount b j t : ℤ) =
      ∑ q ∈ Finset.range (bb + 1),
        Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap q) jj tt := by
    rw [← ExpandedExactAmbient6970.count_eq]
    unfold ExpandedExactAmbient6970.count ExpandedExactAmbient6970.bound ExpandedExactAmbient6970.index
    rw [Low6969GateCell.sumUpTo_eq]
    have hb1 : min 4025 (b + 1) = bb + 1 := by dsimp [bb]; omega
    have hj1 : min 1679 j = jj := by dsimp [jj]; omega
    have ht1 : min 500 t = tt := by dsimp [tt]; omega
    rw [hb1, hj1, ht1]
  have hcnt_q : (ExpandedGateBox6970.ambCount qFlat jj tt : ℤ) =
      ∑ q ∈ Finset.range (qFlat + 1),
        Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap q) jj tt := by
    rw [← ExpandedExactAmbient6970.count_eq]
    unfold ExpandedExactAmbient6970.count ExpandedExactAmbient6970.bound ExpandedExactAmbient6970.index
    rw [Low6969GateCell.sumUpTo_eq]
    have hb1 : min 4025 (qFlat + 1) = qFlat + 1 := by dsimp [qFlat, bb]; omega
    have hj1 : min 1679 jj = jj := by dsimp [jj]; omega
    have ht1 : min 500 tt = tt := by dsimp [tt]; omega
    rw [hb1, hj1, ht1]
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun q => Low6969GateCell.cappedN (ExpandedColumns6970.gradeCap q) jj tt)
    (show qFlat + 1 ≤ bb + 1 by omega)
  rw [← hcnt_b, ← hcnt_q] at hsplit
  omega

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
    `pr714LayerNeed77 ≤ ∑ r ∈ Icc 1 11662, d r`, `∀ r, d r ≤ 427286700047`, and for each `r ∈ Icc 1 11662`,
    a `GenericField`-subspace `U r ⊆ restrictSupport GenericField jetColumns` of dimension `d r`
    whose nonzero elements clear denominators to `Row 4` polynomials of `OrderAt ≥ r`! -/
theorem pr714_generic_layers_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) :
    ∃ (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField)),
      pr714LayerNeed77 ≤ ∑ r ∈ Finset.Icc 1 11662, d r ∧
      (∀ r, d r ≤ 427286700047) ∧
      ∀ r ∈ Finset.Icc 1 11662,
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
      ∑ u ∈ Finset.range pr714Width77, ∑ r ∈ Finset.Icc 1 11662, val u r :=
    hpart_gen pr714Cutoff77 pr714Width77 11662
      (by norm_num [pr714Width77]) (by norm_num [pr714Cutoff77, pr714Width77])
  have hex_u : ∃ u ∈ Finset.range pr714Width77,
      pr714LayerNeed77 ≤ ∑ r ∈ Finset.Icc 1 11662, val u r := by
    by_contra hno; push_neg at hno
    have hlt : ∑ u ∈ Finset.range pr714Width77, ∑ r ∈ Finset.Icc 1 11662, val u r ≤
        pr714Width77 * (pr714LayerNeed77 - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range pr714Width77, (pr714LayerNeed77 - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = pr714Width77 * (pr714LayerNeed77 - 1) := by simp
    have hgt := pr714_ceil_gt_77
    omega
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < pr714Width77 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 11662 then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 11662)
      (hle : (r - 1) * pr714Width77 + u₀ ≤ pr714Cutoff77) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; rw [if_pos hr, if_pos hle]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 11662 then
      if hle : (r - 1) * pr714Width77 + u₀ ≤ pr714Cutoff77 then
        Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; rw [if_pos hr, if_neg hle]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; rw [if_neg hr]); omega)
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let U (r : ℕ) : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    Submodule.span GenericField (Set.range (fun i : Fin (d r) => toG (rowGen r i)))
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 11662) (i : Fin (d r)) :
      PR714BankRow77 w (Tof u₀ r) (rowGen r i) ∧ (r - 1) * pr714Width77 + u₀ ≤ pr714Cutoff77 := by
    have hle : (r - 1) * pr714Width77 + u₀ ≤ pr714Cutoff77 := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; rw [if_pos hr, if_neg h]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; rw [dif_pos hr, dif_pos hle]
    exact (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 11662) :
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
  have hsupp_gen (r : ℕ) (hr : r ∈ Finset.Icc 1 11662) (P : MvPolynomial (Fin 4) GenericField) (hP : P ∈ U r) :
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
    by_cases hr : r ∈ Finset.Icc 1 11662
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

/-- General 3-coordinate box cofactor rank bound over `GenericField` (cloning `Height2307Cofactor.rank`). -/
theorem cofactor_rank_generic {B J T b j t : ℕ}
    (P : MvPolynomial (Fin 4) GenericField) (hP : P ≠ 0)
    (hB : P.totalDegree = b) (hJ : MvPolynomial.weightedTotalDegree oldWeight P = j)
    (hT : P.degreeOf 3 = t)
    (V : Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (hVbox : ∀ q ∈ V, q.support ⊆ jetColumns.filter (ExpandedGateBox6970.fitsBox B J T))
    (hVdvd : ∀ q ∈ V, P ∣ q) :
    Module.finrank GenericField V ≤
      if b ≤ B ∧ j ≤ J ∧ t ≤ T then ExpandedGateBox6970.ambCount (B - b) (J - j) (T - t) else 0 := by
  classical
  have hdown {x y : JetExp} (h : x + y ∈ jetExponents) : y ∈ jetExponents := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    change (x + y).weight gradeWeight ≤ 4024 at h1
    change (x + y).weight oldWeight ≤ 1679 at h2
    change (x + y) 3 ≤ 500 at h3
    change (x + y) 1 + (x + y) 2 + (x + y) 3 ≤ ExpandedTaper6970.cap ((x + y).weight gradeWeight) at h4
    rw [map_add] at h1 h2 h4
    simp only [Finsupp.add_apply] at h3 h4
    have hc := ExpandedTaper6970.cap_antitone
      (show y.weight gradeWeight ≤ x.weight gradeWeight + y.weight gradeWeight by omega)
    exact ⟨by omega, by omega, by omega, by omega⟩
  have htop_mul (f g : MvPolynomial (Fin 4) GenericField) (hf : f ≠ 0) (hg : g ≠ 0) :
      (f * g).degreeOf 3 = f.degreeOf 3 + g.degreeOf 3 := by
    have h1 := MvPolynomial.weightedTotalDegree_mul (Pi.single (3 : Fin 4) 1) f g hf hg
    simpa only [MvPolynomial.weightedTotalDegree_piSingle] using h1
  by_cases hfit : b ≤ B ∧ j ≤ J ∧ t ≤ T
  · rw [if_pos hfit]
    let C := jetColumns.filter (ExpandedGateBox6970.fitsBox (B - b) (J - j) (T - t))
    let W := MvPolynomial.restrictSupport GenericField (C : Set JetExp)
    let U := MvPolynomial.restrictSupport GenericField
      ((jetColumns.filter (ExpandedGateBox6970.fitsBox B J T) : Finset JetExp) : Set JetExp)
    let Qsub := U.comap (LinearMap.mulLeft GenericField P)
    have hlead (q : MvPolynomial (Fin 4) GenericField) (hq : q ≠ 0)
        (hPq : (P * q).support ⊆ jetColumns.filter (ExpandedGateBox6970.fitsBox B J T)) :
        MonomialOrder.degLex.degree q ∈ C := by
      let m := MonomialOrder.degLex.degree q
      have hm : m ∈ q.support := MonomialOrder.degLex.degree_mem_support hq
      have hpm := hPq (MonomialOrder.degLex.degree_mem_support (mul_ne_zero hP hq))
      rw [MonomialOrder.degLex.degree_mul hP hq] at hpm
      obtain ⟨hcol, _⟩ := Finset.mem_filter.mp hpm
      have hd : m ∈ jetExponents := hdown (ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp hcol)
      have bd : (P * q).totalDegree ≤ B := by
        rw [← MvPolynomial.weightedTotalDegree_one]
        exact Finset.sup_le fun a ha => (Finset.mem_filter.mp (hPq ha)).2.1
      have id : MvPolynomial.weightedTotalDegree oldWeight (P * q) ≤ J :=
        Finset.sup_le fun a ha => (Finset.mem_filter.mp (hPq ha)).2.2.1
      have td : (P * q).degreeOf 3 ≤ T := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun a ha => (Finset.mem_filter.mp (hPq ha)).2.2.2
      rw [MvPolynomial.totalDegree_mul_of_isDomain hP hq, hB] at bd
      rw [MvPolynomial.weightedTotalDegree_mul _ _ _ hP hq, hJ] at id
      rw [htop_mul P q hP hq, hT] at td
      have bq : m.weight gradeWeight ≤ q.totalDegree := by
        rw [← MvPolynomial.weightedTotalDegree_one]; exact MvPolynomial.le_weightedTotalDegree gradeWeight hm
      have jq : m.weight oldWeight ≤ MvPolynomial.weightedTotalDegree oldWeight q :=
        MvPolynomial.le_weightedTotalDegree oldWeight hm
      have tq : m 3 ≤ q.degreeOf 3 := MvPolynomial.le_degreeOf_of_mem_support 3 hm
      exact Finset.mem_filter.mpr ⟨ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr hd,
        ⟨by change m.weight gradeWeight ≤ B - b; omega,
         by change m.weight oldWeight ≤ J - j; omega,
         by change m 3 ≤ T - t; omega⟩⟩
    -- Build an injective linear map `Qsub →ₗ[GenericField] (C → GenericField)` via coefficient projection!
    have hVle : V ≤ LinearMap.range ((LinearMap.mulLeft GenericField P).domRestrict Qsub) := by
      intro x hx
      obtain ⟨q, hq⟩ := hVdvd x hx
      refine ⟨⟨q, (MvPolynomial.mem_restrictSupport_iff GenericField).mpr fun m hm =>
        hVbox x hx (hq ▸ hm)⟩, hq.symm⟩
    let proj : Qsub →ₗ[GenericField] (C → GenericField) :=
      { toFun := fun q m => q.val.coeff m.val
        map_add' := fun a b => by ext m; simp
        map_smul' := fun c a => by ext m; simp }
    have hker : LinearMap.ker proj = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro q hz; apply Subtype.ext; by_contra hq
      have hPq : (P * q.val).support ⊆ jetColumns.filter (ExpandedGateBox6970.fitsBox B J T) :=
        fun m hm => (MvPolynomial.mem_restrictSupport_iff GenericField).mp q.property hm
      have hmem := hlead q.val hq hPq
      have hc := congrFun hz ⟨MonomialOrder.degLex.degree q.val, hmem⟩
      exact (MonomialOrder.degLex.coeff_degree_ne_zero_iff.mpr hq) hc
    have hinj : Function.Injective proj := fun a b hab => sub_eq_zero.mp (by
      have hmem : a - b ∈ LinearMap.ker proj := by rw [LinearMap.mem_ker, map_sub proj a b, hab, sub_self]
      rw [hker] at hmem; exact hmem)
    letI : Module.Finite GenericField Qsub := Module.Finite.of_injective proj hinj
    have h1 : Module.finrank GenericField V ≤ Module.finrank GenericField
        (LinearMap.range ((LinearMap.mulLeft GenericField P).domRestrict Qsub)) := Submodule.finrank_mono hVle
    have h2 : Module.finrank GenericField
        (LinearMap.range ((LinearMap.mulLeft GenericField P).domRestrict Qsub)) ≤
        Module.finrank GenericField Qsub := LinearMap.finrank_range_le _
    have h3 : Module.finrank GenericField Qsub ≤ Module.finrank GenericField (C → GenericField) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Fintype.card_coe] at h3
    exact h1.trans (h2.trans h3)
  · rw [if_neg hfit]
    have hVbot : V = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hxne
      obtain ⟨q, rfl⟩ := hVdvd x hx
      have hqne : q ≠ 0 := fun h0 => hxne (by simp [h0])
      have bd : (P * q).totalDegree ≤ B := by
        rw [← MvPolynomial.weightedTotalDegree_one]
        exact Finset.sup_le fun a ha => (Finset.mem_filter.mp (hVbox _ hx ha)).2.1
      have id : MvPolynomial.weightedTotalDegree oldWeight (P * q) ≤ J :=
        Finset.sup_le fun a ha => (Finset.mem_filter.mp (hVbox _ hx ha)).2.2.1
      have td : (P * q).degreeOf 3 ≤ T := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun a ha => (Finset.mem_filter.mp (hVbox _ hx ha)).2.2.2
      rw [MvPolynomial.totalDegree_mul_of_isDomain hP hqne, hB] at bd
      rw [MvPolynomial.weightedTotalDegree_mul _ _ _ hP hqne, hJ] at id
      rw [htop_mul P q hP hqne, hT] at td
      exact hfit ⟨by omega, by omega, by omega⟩
    rw [hVbot, finrank_bot]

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

theorem orderAtPrime_separant_iter_ge (ZP : Ideal GeoJets) [ZP.IsPrime]
    {f : Row 4} (k : ℕ) (hf : toGeneric ((separant^[k]) f) ≠ 0) :
    orderAtPrime ZP (toGeneric f) - k ≤ orderAtPrime ZP (toGeneric ((separant^[k]) f)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_ne : toGeneric ((separant^[k]) f) ≠ 0 := by
      intro h0; apply hf
      rw [Function.iterate_succ_apply']
      change MvPolynomial.map genericCoeffs (MvPolynomial.pderiv 3 ((separant^[k]) f)) = 0
      rw [← MvPolynomial.pderiv_map, show MvPolynomial.map genericCoeffs ((separant^[k]) f) = 0 from h0, map_zero]
    have hne_pd : MvPolynomial.pderiv (3 : Fin 4) (toGeneric ((separant^[k]) f)) ≠ 0 := by
      change MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.map genericCoeffs ((separant^[k]) f)) ≠ 0
      rw [MvPolynomial.pderiv_map]
      change toGeneric (separant ((separant^[k]) f)) ≠ 0
      rwa [← Function.iterate_succ_apply' separant k f]
    have hstep := orderAtPrime_pderiv_ge ZP 3 hk_ne hne_pd
    have hih := ih hk_ne
    rw [Function.iterate_succ_apply']
    change _ ≤ orderAtPrime ZP (MvPolynomial.map genericCoeffs (MvPolynomial.pderiv 3 ((separant^[k]) f)))
    rw [← MvPolynomial.pderiv_map]
    change orderAtPrime ZP (toGeneric f) - (k + 1) ≤ orderAtPrime ZP (MvPolynomial.pderiv 3 (toGeneric ((separant^[k]) f)))
    omega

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

/-- Corollary: on any non-cylinder height-2 prime `ZP`, `orderAtPrime ZP (toGeneric f) ≤ (shape f).t`! -/
private theorem orderAtPrime_le_topDeg {F f : Row 4} {ZP : Ideal GeoJets}
    (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hFZ : toGeneric F ∈ ZP) (hsepFZ : toGeneric (separant F) ∉ ZP)
    (hf : Irreducible f) (ht1 : 1 ≤ (shape f).t) (htp : (shape f).t < K1.p)
    (hfZ : toGeneric f ∈ ZP) :
    orderAtPrime ZP (toGeneric f) ≤ (shape f).t := by
  letI : ZP.IsPrime := hZ
  obtain ⟨r, hrt, _, _, hsep_not⟩ := canonical_chart_of_irred_on_noncyl hZ hZht hFZ hsepFZ hf ht1 htp hfZ
  by_contra hgt
  have hge : r + 1 ≤ orderAtPrime ZP (toGeneric f) - 1 := by omega
  have hne : toGeneric ((separant^[r + 1]) f) ≠ 0 := by
    intro h0; apply hsep_not
    rw [← Function.iterate_succ_apply' separant r f, h0]; exact ZP.zero_mem
  have hord := orderAtPrime_separant_iter_ge ZP (f := f) (r + 1) hne
  have hmem : toGeneric ((separant^[r + 1]) f) ∈ ZP :=
    (orderAtPrime_ge_one_iff ZP hne).mp (by omega)
  exact hsep_not (by rwa [← Function.iterate_succ_apply' separant r f])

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

def bentCaps77 (p q : Shape) : Fin 5 → Low48BentLattice.Cap :=
  ![(p, 0), (q, 0), Low48BentSupport.graph p,
    Low48BentSupport.lifted p (taylorLen77 - 4),
    Low48BentSupport.lifted p (taylorLen77 - 3)]

theorem bentCaps77_chamber {p q : Shape} (hb : p.j ≤ p.b) (ht : 1 ≤ p.t) (hj : 3 * p.t + 3 ≤ p.j)
    (hq : Low48BentLattice.Chamber (q, 0)) : ∀ i, Low48BentLattice.Chamber (bentCaps77 p q i) := by
  intro i
  fin_cases i
  · exact ⟨hb, show 3 * p.t ≤ p.j by omega, Nat.zero_le _⟩
  · exact hq
  · exact Low48BentSupport.graph_chamber ht hj
  · exact Low48BentSupport.lifted_chamber hb hj (by decide : 3 ≤ taylorLen77 - 4)
  · exact Low48BentSupport.lifted_chamber hb hj (by decide : 3 ≤ taylorLen77 - 3)

theorem bentCaps77_doubled (p q : Shape) :
    Low6969ActiveCycle.Doubled (Low48BentCycle.rawFamily (bentCaps77 p q))
      (Low48BentCycle.capFamily (bentCaps77 p q)) where
  zero_mem i := by simp [Low48BentCycle.rawFamily, Low48BentLattice.Allowed]
  pair_mem _ _ ha _ hb := Low48BentSupport.raw_add ha hb
  last_coordinate v := by
    let k := taylorLen77 - 3
    have hk_val : k = 133669 := rfl
    have hb' : 1 ≤ 1 + k * (p.b - 1) := Nat.le_add_right 1 _
    have hj' : 4 ≤ 4 + k * (p.j - 2) := Nat.le_add_right 4 _
    have ht' : 2 ≤ 2 + k * p.t := Nat.le_add_right 2 _
    have hd' : 1 ≤ min (1 + k) ((2 + k * p.t) / 2) :=
      le_min (by omega) (by have : 2 ≤ 2 + k * p.t := ht'; omega)
    fin_cases v <;> simp [bentCaps77, Low48BentCycle.rawFamily, Low48BentSupport.lifted, Low48BentLattice.Allowed,
      ← show k = taylorLen77 - 3 from rfl] <;> omega

theorem bentCaps77_budget {p q : Shape} (h : ∀ i, Low48BentLattice.Chamber (bentCaps77 p q i)) :
    (60 * 32 : ℚ) * Low48BentCycle.mixedDegree (Low48BentCycle.capFamily (bentCaps77 p q)) ⊥ Finset.univ ≤
      (tiltedSurface77 p q : ℚ) := by
  let integr (a : Low48BentLattice.Cap) : ℚ := Low48BentCycle.integral a
  let signedZ : ℤ :=
    ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ (5 - J.card) *
      Low48BentCycle.integral (Low48BentLattice.Sum J (bentCaps77 p q))
  have hbase : tiltedSurface77 p q = signedZ.toNat := by
    change Low48Price.ambientMix (Low48BentCycle.slots.map (bentCaps77 p q)) = _
    exact Low48BentCycle.ambient_list (bentCaps77 p q)
  have hnorm :
      (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
          integr (Low48BentCycle.capSum (bentCaps77 p q) (K1_13_6_2_4_1.positiveDiagonal J))) =
        (signedZ : ℚ) := by
    have H := Low48BentPolarization.remove_baseline (bentCaps77 p q)
    change _ = _ at H
    rw [show (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        integr (Low48BentCycle.capSum (bentCaps77 p q) (K1_13_6_2_4_1.positiveDiagonal J))) =
        ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
          integr (Low48BentLattice.Sum J (bentCaps77 p q)) from H]
    dsimp only [signedZ, integr]; push_cast; rfl
  have hcoeff (a : Low48BentLattice.Cap) (ha : Low48BentLattice.Chamber a) :
      (affineHilbertPolynomial (Ideal.comap
        (MvPolynomial.monomialMap GeoField (Low48BentLattice.latticePoints a)).toRingHom ⊥)).coeff 5 =
        integr a / 60 := by
    rw [Low48BentVolume.ambient_coeff a ha]
    dsimp only [integr, Low48BentCycle.integral]
    rw [Low48BentVolume.cast_price_integral a]
  rw [mul_assoc, Low48BentCycle.ambient_cap (bentCaps77 p q) h (fun a => integr a / 60) hcoeff]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (60 : ℚ) ≠ 0),
    hnorm, hbase]
  exact_mod_cast (show signedZ ≤ (signedZ.toNat : ℤ) by omega)

-- Branch helpers for `K1_13_6_2.Branch` at `K1_13.taylorLength = 133,672` (cloned cleanly from `Jet4_Case2C`!)
private def bWeight77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) : ℕ := by
  classical
  exact if cycleLength (divisorIdeal b.surface (K1_13_6.membershipTest b.g)) b.curve
      b.divisor.isPrime = 1 then 1 else 2

private theorem bWeight77_le {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    (bWeight77 b : ℕ∞) ≤
      cycleLength (divisorIdeal b.surface (K1_13_6.membershipTest b.g)) b.curve b.divisor.isPrime := by
  classical
  unfold bWeight77
  split_ifs with h1
  · rw [h1]; exact le_rfl
  · have hpos : (1 : ℕ∞) ≤ cycleLength (divisorIdeal b.surface (K1_13_6.membershipTest b.g))
        b.curve b.divisor.isPrime := by
      have hne : cycleLength (divisorIdeal b.surface (K1_13_6.membershipTest b.g))
          b.curve b.divisor.isPrime ≠ 0 := by
        intro hz
        let _ := b.divisor.isPrime
        have htop : Subsingleton (Localization.AtPrime b.curve ⧸
            (divisorIdeal b.surface (K1_13_6.membershipTest b.g)).map
              (algebraMap GeoJets (Localization.AtPrime b.curve))) :=
          (Module.length_eq_zero_iff (R := Localization.AtPrime b.curve)).mp hz
        have h10 : (1 : Localization.AtPrime b.curve ⧸
            (divisorIdeal b.surface (K1_13_6.membershipTest b.g)).map
              (algebraMap GeoJets (Localization.AtPrime b.curve))) = 0 := Subsingleton.elim _ _
        have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h10
        exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime b.curve)).ne_top (Ideal.eq_top_of_isUnit_mem _
          ((Localization.AtPrime.map_eq_maximalIdeal (R := GeoJets) (I := b.curve)) ▸
            Ideal.map_mono b.divisor.le hmem) isUnit_one)
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
    exact Order.succ_le_of_lt (lt_of_le_of_ne hpos (Ne.symm h1))

private def bLocalCurve77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) : Ideal b.Local :=
  b.curve.map b.localMap

private def bRegEval77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) : b.Local →+* GeoField :=
  IsLocalization.Away.lift b.sigma (g := MvPolynomial.eval p) (isUnit_iff_ne_zero.mpr h.2)

private def bLiftedEval77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) : K1_13_6_2.GeoJets5 →+* GeoField :=
  (bRegEval77 b p h).comp b.onGraph

private def bGraphLift77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (P : Ideal GeoJets) : Ideal K1_13_6_2.GeoJets5 :=
  (P.map b.localMap).comap b.onGraph

private theorem bRegEval77_localMap {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) (P : GeoJets) :
    bRegEval77 b p h (b.localMap P) = MvPolynomial.eval p P :=
  IsLocalization.Away.lift_eq b.sigma (isUnit_iff_ne_zero.mpr h.2) P

private theorem bGraph_on_old77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    b.onGraph.comp K1_13_6_2_4.oldEmbedding = b.localMap := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [K1_13_6_2.Branch.onGraph, K1_13_6_2_4.oldEmbedding]
  · intro i; simp [K1_13_6_2.Branch.onGraph, K1_13_6_2_4.oldEmbedding]

private theorem bGraph_old77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (D : GeoJets) :
    b.onGraph (K1_13_6_2_4.oldEmbedding D) = b.localMap D :=
  RingHom.congr_fun (bGraph_on_old77 b) D

private theorem bOnGraph_lift4_77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (P : Row 4) :
    b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 P)) = b.localMap (toGeneric P) := by
  have heq : K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 P) = K1_13_6_2_4.oldEmbedding (toGeneric P) := by
    simp [K1_13_6_2_2.generic5, K1_13_6_2_2.lift4, K1_13_6_2_4.oldEmbedding, toGeneric,
      MvPolynomial.map_rename]
  rw [heq, bGraph_old77]

private theorem bOnGraph_graph77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    b.onGraph b.graph = 0 := by
  have heq : b.graph = K1_13_6_2_4.oldEmbedding (toGeneric (partialFlow b.g)) +
      K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * b.sigma) *
        MvPolynomial.X (Fin.last 4) := by
    simp [K1_13_6_2.Branch.graph, K1_13_6_2_4.oldEmbedding]
  rw [heq, map_add, map_mul, bGraph_old77, bGraph_old77, map_mul]
  have hx : b.onGraph (MvPolynomial.X (Fin.last 4)) =
      b.localMap (MvPolynomial.C (-(4 : GeoField)⁻¹) * toGeneric (partialFlow b.g)) *
        IsLocalization.Away.invSelf b.sigma := by
    rw [K1_13_6_2.Branch.onGraph, MvPolynomial.eval₂Hom_X', Fin.lastCases_last]
  have hσ : b.localMap b.sigma * IsLocalization.Away.invSelf b.sigma = 1 :=
    IsLocalization.Away.mul_invSelf b.sigma
  have h4 : b.localMap (MvPolynomial.C (4 : GeoField)) *
      b.localMap (MvPolynomial.C (-(4 : GeoField)⁻¹)) = -1 := by
    rw [← map_mul, ← map_mul, mul_neg, mul_inv_cancel₀ K1_13_6_2_4_5.four_ne_zero,
      map_neg, map_one, map_neg, map_one]
  rw [hx, map_mul]
  calc
    _ = b.localMap (toGeneric (partialFlow b.g)) +
        (b.localMap (MvPolynomial.C (4 : GeoField)) *
          b.localMap (MvPolynomial.C (-(4 : GeoField)⁻¹))) *
        (b.localMap b.sigma * IsLocalization.Away.invSelf b.sigma) *
        b.localMap (toGeneric (partialFlow b.g)) := by ac_rfl
    _ = 0 := by rw [h4, hσ, mul_one, neg_one_mul, add_neg_cancel]

private def toBranch77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    K1_13_6_2_2_2.Chart b.g →+* b.Local :=
  IsLocalization.Away.lift (separant b.g)
    (g := b.localMap.comp (MvPolynomial.map genericCoeffs))
    (IsLocalization.Away.algebraMap_isUnit b.sigma)

private theorem toBranch77_incl {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (P : Row 4) :
    toBranch77 b (K1_13_6_2_2_2.incl b.g P) = b.localMap (toGeneric P) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem toBranch77_inv {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    toBranch77 b (K1_13_6_2_2_2.invS b.g) = IsLocalization.Away.invSelf b.sigma := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := b.Local) b.sigma).mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf]
  have hm := congrArg (toBranch77 b) (K1_13_6_2_2_2.S_mul_invS b.g)
  simpa only [K1_13_6_2_2_2.S, map_mul, toBranch77_incl, map_one,
    K1_13_6_2.Branch.sigma, K1_13_6_2.Branch.localMap] using hm

private theorem toBranch77_graph {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (P : Row 5) :
    toBranch77 b (K1_13_6_2_2_2.graphMap b.g P) = b.onGraph (K1_13_6_2_2.generic5 P) := by
  have hold (U : Row 4) : toBranch77 b (K1_13_6_2_2_2.graphMap b.g (K1_13_6_2_2.lift4 U)) =
      b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 U)) := by
    rw [K1_13_6_2_2_2.graphMap_lift, toBranch77_incl, bOnGraph_lift4_77]
  have h : (toBranch77 b).comp (K1_13_6_2_2_2.graphMap b.g) = b.onGraph.comp K1_13_6_2_2.generic5 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa only [MvPolynomial.rename_C, RingHom.comp_apply] using hold (MvPolynomial.C a)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hq : genericCoeffs (Polynomial.C K1_13_6_2_2_2.negQuarter) = -(4 : GeoField)⁻¹ := by
          change (genericCoeffs.comp Polynomial.C) K1_13_6_2_2_2.negQuarter = _
          rw [K1_13_6_2_2_2.negQuarter, map_neg, map_inv₀, map_ofNat]
        change toBranch77 b (K1_13_6_2_2_2.graphMap b.g (MvPolynomial.X (Fin.last 4))) =
          b.onGraph (K1_13_6_2_2.generic5 (MvPolynomial.X (Fin.last 4)))
        rw [K1_13_6_2_2_2.graphMap_X_last, MvPolynomial.map_X, K1_13_6_2.Branch.onGraph,
          MvPolynomial.eval₂Hom_X', Fin.lastCases_last]
        simp only [K1_13_6_2_2_2.W, K1_13_6_2_2_2.q, K1_13_6_2_2_2.constants, RingHom.comp_apply,
          map_mul, toBranch77_incl, toBranch77_inv, toGeneric, MvPolynomial.map_C, hq]
      · simpa only [MvPolynomial.rename_X, RingHom.comp_apply] using hold (MvPolynomial.X j)
  exact DFunLike.congr_fun h P

private theorem bDenom_onGraph77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (k : ℕ) :
    b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator b.g k)) = b.localMap b.sigma ^ k := by
  rw [K1_13_6_2_2.denominator, map_pow, map_pow, bOnGraph_lift4_77]
  rfl

private theorem bCompare_onGraph77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (k : ℕ) :
    b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g k)) * b.localMap b.sigma ^ (k + 8) =
      b.localMap (toGeneric (K1_13_6.jetNumerator b.g (k + 4))) := by
  have h := congrArg (toBranch77 b) (K1_13_6_2_2_2.compare_numerators b.g k)
  simpa only [map_mul, map_pow, toBranch77_graph, K1_13_6_2_2_2.S, toBranch77_incl,
    K1_13_6_2.Branch.sigma] using h

private theorem bNum_associated77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (k : ℕ) :
    Associated (b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g k)))
      (b.localMap (toGeneric (K1_13_6.jetNumerator b.g (k + 4)))) := by
  rw [← bCompare_onGraph77 b k]
  exact associated_mul_unit_right _ _ (IsLocalization.Away.algebraMap_pow_isUnit b.sigma (k + 8))

private theorem bG_actual77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    {S : Polynomial Geom} (h : b.Contains (K1_13_6_2.actualPoint S)) : atJet b.g S = 0 := by
  have hgS : toGeneric b.g ∈ b.curve := (le_sup_left.trans b.divisor.le) (b.chart.2.1 b.r le_rfl)
  have hev := h.1 hgS
  change MvPolynomial.eval (K1_13_6_2.actualPoint S) (toGeneric b.g) = 0 at hev
  rw [show MvPolynomial.eval (K1_13_6_2.actualPoint S) (toGeneric b.g) =
    genericCoeffs (atJet b.g S) from (MvPolynomial.map_eval genericCoeffs (K1_13.jet S) b.g).symm] at hev
  have hinj : Function.Injective genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  exact hinj (hev.trans (map_zero _).symm)

private def bValuePoly77 (M : ℕ) (g : Row 4) (k : ℕ) (x a : K) : K1_13_6_2.GeoJets5 :=
  (∑ i ∈ Finset.range M, MvPolynomial.C (K1_13_6_2_2.taylorScalar (embed x) i) *
      K1_13_6_2_2.generic5 (K1_13_6_2_2.padded g k i)) -
    MvPolynomial.C (K1_13_6_2_2.const (embed a)) *
      K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator g k)

private theorem bValuePoly77_section {p : Shape} {g : Row 4}
    (hp : p.j ≤ p.b ∧ 3 * p.t ≤ p.j) (ht : 1 ≤ p.t) (hG : InBox (shape g) p)
    (M k : ℕ) (hk : M ≤ k + 5) (x a : K) :
    Low48BentSupport.Box (Low48BentSupport.lifted p k) (bValuePoly77 M g k x a) := by
  have hcs := Low48BentSupport.chart_support hp ht hG
  have hmulC (c : GeoField) (D : K1_13_6_2.GeoJets5)
      (hD : Low48BentSupport.Box (Low48BentSupport.lifted p k) D) :
      Low48BentSupport.Box (Low48BentSupport.lifted p k) (MvPolynomial.C c * D) := by
    intro m hm
    have hsub : (MvPolynomial.C c * D).support ⊆ D.support := fun u hu => by
      by_contra hnu; apply MvPolynomial.mem_support_iff.mp hu
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnu, mul_zero]
    exact hD m (hsub hm)
  intro m hm
  unfold bValuePoly77 at hm
  rw [sub_eq_add_neg] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hs | hd
  · obtain ⟨i, hi, him⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    exact hmulC _ _ ((hcs.2 k).2 i (by have := Finset.mem_range.mp hi; omega)) m him
  · rw [MvPolynomial.support_neg] at hd
    exact hmulC _ _ (hcs.2 k).1 m hd

private theorem bValue_section77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (x a : K) :
    ∀ S : Polynomial K, S.natDegree < taylorLen77 →
      ∀ h : b.Contains (K1_13_6_2.actualPoint (extend S)),
        bLiftedEval77 b (K1_13_6_2.actualPoint (extend S)) h
          (bValuePoly77 taylorLen77 b.g (taylorLen77 - 3) x a) = 0 ↔ S.eval x = a := by
  have hM : taylorLen77 ≤ K1.p := by decide
  let k := taylorLen77 - 3
  have eval_const (p : K1_13_6_2.JetPoint) (h : b.Contains p) (c : GeoField) :
      bLiftedEval77 b p h (MvPolynomial.C c) = c := by
    simp [bLiftedEval77, bRegEval77_localMap]
  have eval_den (p : K1_13_6_2.JetPoint) (h : b.Contains p) (m : ℕ) :
      bLiftedEval77 b p h (K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator b.g m)) =
        MvPolynomial.eval p b.sigma ^ m := by
    simp [bLiftedEval77, bDenom_onGraph77, bRegEval77_localMap]
  have eval_pad {T : Polynomial Geom} (h : b.Contains (K1_13_6_2.actualPoint T))
      (m i : ℕ) (hi : i ≤ m + 4) :
      bLiftedEval77 b (K1_13_6_2.actualPoint T) h
          (K1_13_6_2_2.generic5 (K1_13_6_2_2.padded b.g m i)) =
        K1_13_6_2_2.ordinary T i * MvPolynomial.eval (K1_13_6_2.actualPoint T) b.sigma ^ m := by
    by_cases hi4 : i < 4
    · rw [K1_13_6_2_2.padded, dite_eq_left hi4]
      simp only [map_mul, MvPolynomial.map_C, eval_const, eval_den]
      have he : bLiftedEval77 b (K1_13_6_2.actualPoint T) h
          (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 (MvPolynomial.X ⟨i, hi4⟩))) =
          genericCoeffs (Polynomial.hasseDeriv i T) := by
        change bRegEval77 b (K1_13_6_2.actualPoint T) h
          (b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 (MvPolynomial.X _)))) = _
        rw [bOnGraph_lift4_77, bRegEval77_localMap]
        simp [toGeneric, K1_13_6_2.actualPoint, K1_13.jet]
      rw [he, K1_13_6_2_2.ordinary, K1_13_6_2_2.ordinary_eq_hasse, map_mul]
    · rw [K1_13_6_2_2.padded, dite_eq_right hi4]
      simp only [map_mul, eval_den]
      let j := i - 4
      have hj : j + 4 = i := by dsimp only [j]; omega
      have hjk : j ≤ m := by omega
      have hg := bG_actual77 b h
      let sv := MvPolynomial.eval (K1_13_6_2.actualPoint T) b.sigma
      let e := bRegEval77 b (K1_13_6_2.actualPoint T) h
      have he := congrArg e (bCompare_onGraph77 b j)
      simp only [map_mul, map_pow, e, bRegEval77_localMap] at he
      have hEval (P : Row 4) :
          MvPolynomial.eval (K1_13_6_2.actualPoint T) (toGeneric P) = genericCoeffs (atJet P T) :=
        (MvPolynomial.map_eval genericCoeffs (K1_13.jet T) P).symm
      rw [hEval, K1_13_6.eval_jetNumerator _ _ hg, map_mul, map_pow, hj] at he
      have hs : genericCoeffs (atJet (separant b.g) T) = sv := (hEval _).symm
      rw [hs, show 2 * i = j + (j + 8) by omega, pow_add sv j (j + 8)] at he
      have hnum : bLiftedEval77 b (K1_13_6_2.actualPoint T) h
          (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g j)) =
          K1_13_6_2_2.ordinary T i * sv ^ j := by
        apply mul_right_cancel₀ (pow_ne_zero (j + 8) h.2)
        exact he.trans (show sv ^ j * sv ^ (j + 8) * K1_13_6_2_2.ordinary T i =
          (K1_13_6_2_2.ordinary T i * sv ^ j) * sv ^ (j + 8) by ac_rfl)
      change bLiftedEval77 b (K1_13_6_2.actualPoint T) h
          (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g j)) * sv ^ (m - j) =
        K1_13_6_2_2.ordinary T i * sv ^ m
      rw [hnum, mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  intro S hS h
  let p := K1_13_6_2.actualPoint (extend S)
  let e := bLiftedEval77 b p h
  let sv := MvPolynomial.eval p b.sigma
  have hsum :
      (∑ i ∈ Finset.range taylorLen77,
        e (MvPolynomial.C (K1_13_6_2_2.taylorScalar (embed x) i) *
          K1_13_6_2_2.generic5 (K1_13_6_2_2.padded b.g k i))) =
        K1_13_6_2_2.const ((extend S).eval (embed x)) * sv ^ k := by
    have hd : (Polynomial.taylor K1_13_6_2_2.centre ((extend S).map K1_13_6_2_2.const)).natDegree <
        taylorLen77 := by
      rw [Polynomial.natDegree_taylor, Polynomial.natDegree_map]
      exact Polynomial.natDegree_map_le.trans_lt hS
    have htay :
        (∑ i ∈ Finset.range taylorLen77,
          K1_13_6_2_2.taylorScalar (embed x) i * K1_13_6_2_2.ordinary (extend S) i) =
          K1_13_6_2_2.const ((extend S).eval (embed x)) := by
      rw [← Polynomial.eval_map_apply K1_13_6_2_2.const (embed x),
        ← Polynomial.taylor_eval_sub K1_13_6_2_2.centre, Polynomial.eval_eq_sum_range' hd]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hcent (P : Polynomial Geom) :
          (P.map K1_13_6_2_2.const).eval K1_13_6_2_2.centre = genericCoeffs P := by
        rw [Polynomial.eval_map]
        simpa only [Polynomial.eval₂_C_X] using
          (Polynomial.hom_eval₂ P Polynomial.C genericCoeffs Polynomial.X).symm
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, hcent]
      have hord : K1_13_6_2_2.ordinary (extend S) i =
          (i.factorial : GeoField) * genericCoeffs (Polynomial.hasseDeriv i (extend S)) := by
        unfold K1_13_6_2_2.ordinary
        rw [K1_13_6_2_2.ordinary_eq_hasse, map_mul, Polynomial.C_eq_natCast, map_natCast]
      have hn : i < K1.p := (Finset.mem_range.mp hi).trans_le hM
      rw [hord, K1_13_6_2_2.taylorScalar]
      calc
        _ = ((i.factorial : GeoField)⁻¹ * (i.factorial : GeoField)) *
              (genericCoeffs (Polynomial.hasseDeriv i (extend S)) *
                (K1_13_6_2_2.const (embed x) - K1_13_6_2_2.centre) ^ i) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (K1_13_6_2_2.factorial_ne_zero hn), one_mul]
    rw [← htay, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hki : i ≤ k + 4 := by have := Finset.mem_range.mp hi; dsimp only [k]; omega
    simp only [map_mul, e, eval_const, p, eval_pad h k i hki, sv, mul_assoc]
  change e (bValuePoly77 taylorLen77 b.g k x a) = 0 ↔ _
  unfold bValuePoly77
  rw [map_sub, map_sum, hsum, map_mul, eval_const, eval_den]
  change K1_13_6_2_2.const ((extend S).eval (embed x)) * sv ^ k -
    K1_13_6_2_2.const (embed a) * sv ^ k = 0 ↔ _
  rw [Polynomial.eval_map_apply, ← sub_mul, mul_eq_zero,
    or_iff_left (pow_ne_zero k h.2), sub_eq_zero]
  exact ⟨fun he => embed.injective (K1_13_6_2_2.const.injective he),
    fun he => congrArg (K1_13_6_2_2.const.comp embed) he⟩

private theorem bGraphLift_comap77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (P : Ideal GeoJets) (hP : P.IsPrime) (hreg : b.sigma ∉ P) :
    (bGraphLift77 b P).comap K1_13_6_2_4.oldEmbedding = P := by
  rw [bGraphLift77, Ideal.comap_comap, bGraph_on_old77]
  ext D
  change algebraMap GeoJets b.Local D ∈ P.map (algebraMap GeoJets b.Local) ↔ D ∈ P
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers b.sigma) b.Local]
  constructor
  · rintro ⟨m, ⟨n, rfl⟩, hm⟩
    exact (hP.mem_or_mem hm).resolve_left (fun hpow => hreg (hP.mem_of_pow_mem n hpow))
  · intro hD; exact ⟨1, (Submonoid.powers b.sigma).one_mem, by simpa using hD⟩

private theorem bFactor_onGraph77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    {A : Type*} [CommRing A] (k : K1_13_6_2.GeoJets5 →+* A)
    (hs : IsUnit (k (K1_13_6_2_4.oldEmbedding b.sigma))) (hg : k b.graph = 0) :
    k = (IsLocalization.Away.lift b.sigma (g := k.comp K1_13_6_2_4.oldEmbedding) hs).comp b.onGraph := by
  have heq : b.graph = K1_13_6_2_4.oldEmbedding (toGeneric (partialFlow b.g)) +
      K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * b.sigma) *
        MvPolynomial.X (Fin.last 4) := by
    simp [K1_13_6_2.Branch.graph, K1_13_6_2_4.oldEmbedding]
  let φ : b.Local →+* A := IsLocalization.Away.lift b.sigma (g := k.comp K1_13_6_2_4.oldEmbedding) hs
  let ψ := φ.comp b.onGraph
  have hold (D : GeoJets) : ψ (K1_13_6_2_4.oldEmbedding D) = k (K1_13_6_2_4.oldEmbedding D) := by
    change φ (b.onGraph (K1_13_6_2_4.oldEmbedding D)) = _
    rw [bGraph_old77]
    exact IsLocalization.Away.lift_eq b.sigma hs D
  have hψ : ψ b.graph = 0 := by simp [ψ, bOnGraph_graph77]
  change k = ψ
  apply MvPolynomial.ringHom_ext
  · intro a; simpa [K1_13_6_2_4.oldEmbedding] using (hold (MvPolynomial.C a)).symm
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [heq, map_add, map_mul] at hg hψ
      rw [hold, hold] at hψ
      have hμ : IsUnit (k (K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * b.sigma))) := by
        rw [map_mul, map_mul]
        exact ((isUnit_iff_ne_zero.mpr K1_13_6_2_4_5.four_ne_zero).map
          (k.comp (K1_13_6_2_4.oldEmbedding.comp MvPolynomial.C))).mul hs
      exact hμ.mul_right_inj.mp (add_left_cancel (hg.trans hψ.symm))
    · simpa [K1_13_6_2_4.oldEmbedding] using (hold (MvPolynomial.X j)).symm

private theorem bGraphLift_prime77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (P : Ideal GeoJets) (hP : P.IsPrime) (hs : b.sigma ∉ P) :
    (bGraphLift77 b P).IsPrime := by
  have hdis : Disjoint (↑(Submonoid.powers b.sigma) : Set GeoJets) P := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨n, rfl⟩ hn
    exact hs (hP.mem_of_pow_mem n hn)
  let : (P.map b.localMap).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers b.sigma) b.Local P hP hdis
  exact Ideal.comap_isPrime b.onGraph _

private theorem bPrime_eq_graphLift77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (T : Ideal K1_13_6_2.GeoJets5) (hT : T.IsPrime)
    (hs : K1_13_6_2_4.oldEmbedding b.sigma ∉ T) (hg : b.graph ∈ T) :
    T = bGraphLift77 b (T.comap K1_13_6_2_4.oldEmbedding) := by
  let := hT
  let A := FractionRing (K1_13_6_2.GeoJets5 ⧸ T)
  let k := (algebraMap (K1_13_6_2.GeoJets5 ⧸ T) A).comp (Ideal.Quotient.mk T)
  have hk (x : K1_13_6_2.GeoJets5) : k x = 0 ↔ x ∈ T := by
    change algebraMap (K1_13_6_2.GeoJets5 ⧸ T) A (Ideal.Quotient.mk T x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hs' : IsUnit (k (K1_13_6_2_4.oldEmbedding b.sigma)) := isUnit_iff_ne_zero.mpr (mt (hk _).mp hs)
  let φ : b.Local →+* A := IsLocalization.Away.lift b.sigma (g := k.comp K1_13_6_2_4.oldEmbedding) hs'
  have hφ : φ.comp b.localMap = k.comp K1_13_6_2_4.oldEmbedding :=
    IsLocalization.Away.lift_comp b.sigma hs'
  have hker : (RingHom.ker φ).comap b.localMap = T.comap K1_13_6_2_4.oldEmbedding := by
    ext x
    change φ (b.localMap x) = 0 ↔ K1_13_6_2_4.oldEmbedding x ∈ T
    rw [show φ (b.localMap x) = k (K1_13_6_2_4.oldEmbedding x) from RingHom.congr_fun hφ x, hk]
  rw [bGraphLift77, ← hker]
  have he : ((RingHom.ker φ).comap b.localMap).map b.localMap =
      RingHom.ker φ := IsLocalization.map_under (Submonoid.powers b.sigma) b.Local _
  rw [he]
  ext D
  change D ∈ T ↔ φ (b.onGraph D) = 0
  exact (hk D).symm.trans (Iff.of_eq (congrArg (fun j : K1_13_6_2.GeoJets5 →+* A => j D = 0)
    (bFactor_onGraph77 b k hs' ((hk _).mpr hg))))

private theorem bHgraph77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (hZ : (K1_13_6_2_4.cylinder b.surface).IsPrime)
    (hZd : K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder b.surface) 3) :
    b.graph ∉ K1_13_6_2_4.cylinder b.surface ∧
    K1_13_6_2_4.Component (K1_13_6_2_4.cylinder b.surface) b.graph (bGraphLift77 b b.surface) 1 ∧
    K1_13_6_2_4.OfDim (bGraphLift77 b b.surface) 2 := by
  have heq : b.graph = K1_13_6_2_4.oldEmbedding (toGeneric (partialFlow b.g)) +
      K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * b.sigma) *
        MvPolynomial.X (Fin.last 4) := by
    simp [K1_13_6_2.Branch.graph, K1_13_6_2_4.oldEmbedding]
  have hproper : b.graph ∉ K1_13_6_2_4.cylinder b.surface := by
    intro h
    have hm (x : GeoJets) : K1_13_6_2_4_5.substituteLast x b.graph ∈ b.surface := by
      have hle : K1_13_6_2_4.cylinder b.surface ≤ b.surface.comap (K1_13_6_2_4_5.substituteLast x) := by
        rw [K1_13_6_2_4.cylinder, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
          K1_13_6_2_4_5.substituteLast_old, Ideal.comap_id]
      exact hle h
    have evalGraph (x : GeoJets) : K1_13_6_2_4_5.substituteLast x b.graph =
        toGeneric (partialFlow b.g) + (MvPolynomial.C (4 : GeoField) * b.sigma) * x := by
      have ho (D : GeoJets) : K1_13_6_2_4_5.substituteLast x (K1_13_6_2_4.oldEmbedding D) = D :=
        RingHom.congr_fun (K1_13_6_2_4_5.substituteLast_old x) D
      rw [heq, map_add, map_mul, ho, ho, K1_13_6_2_4_5.substituteLast, MvPolynomial.eval₂Hom_X',
        Fin.lastCases_last]
    have h0 := hm 0; have h1 := hm 1
    rw [evalGraph, mul_zero, add_zero] at h0
    rw [evalGraph, mul_one] at h1
    have hσ : MvPolynomial.C (4 : GeoField) * b.sigma ∈ b.surface :=
      (b.surface.add_mem_iff_right h0).mp h1
    have hu : IsUnit (MvPolynomial.C (4 : GeoField) : GeoJets) :=
      (isUnit_iff_ne_zero.mpr K1_13_6_2_4_5.four_ne_zero).map MvPolynomial.C
    exact b.chart.2.2 ((b.base.isPrime.mem_or_mem hσ).resolve_left
      (fun hc => b.base.isPrime.ne_top (b.surface.eq_top_of_isUnit_mem hc hu)))
  have hG : (K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder b.surface) b.graph).IsMinimalPrime
      (bGraphLift77 b b.surface) := by
    refine ⟨⟨bGraphLift_prime77 b b.surface b.base.isPrime b.chart.2.2,
      sup_le (by
          rw [K1_13_6_2_4.cylinder, Ideal.map_le_iff_le_comap, bGraphLift77, Ideal.comap_comap,
            bGraph_on_old77]
          exact Ideal.le_comap_map)
        ((Ideal.span_singleton_le_iff_mem _).mpr (by
          change b.onGraph b.graph ∈ b.surface.map b.localMap
          rw [bOnGraph_graph77]; exact Ideal.zero_mem _))⟩, ?_⟩
    intro T hT hTG
    have hs : K1_13_6_2_4.oldEmbedding b.sigma ∉ T := by
      intro h
      have hm : b.sigma ∈ (bGraphLift77 b b.surface).comap K1_13_6_2_4.oldEmbedding := hTG h
      rw [bGraphLift_comap77 b b.surface b.base.isPrime b.chart.2.2] at hm
      exact b.chart.2.2 hm
    have hg : b.graph ∈ T := hT.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hb : b.surface ≤ T.comap K1_13_6_2_4.oldEmbedding :=
      Ideal.map_le_iff_le_comap.mp (le_sup_left.trans hT.2)
    rw [bPrime_eq_graphLift77 b T hT.1 hs hg]
    exact Ideal.comap_mono (Ideal.map_mono hb)
  exact ⟨hproper, ⟨hG, K1_13_6_2_4.one_le_length hG⟩,
    K1_13_6_2_4_5.dim_after_proper_cut (d := 2) hZ hZd hproper hG⟩

private theorem bHmember77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    {E : K1_13_6_2.GeoJets5}
    (hprime : (bGraphLift77 b b.surface).IsPrime)
    (hdim : K1_13_6_2_4.OfDim (bGraphLift77 b b.surface) 2)
    (hE : Associated (b.onGraph E) (b.localMap b.member)) :
    E ∉ bGraphLift77 b b.surface ∧
    K1_13_6_2_4.Component (bGraphLift77 b b.surface) E (bGraphLift77 b b.curve) (bWeight77 b) ∧
    K1_13_6_2_4.OfDim (bGraphLift77 b b.curve) 1 := by
  classical
  have hEprop : E ∉ bGraphLift77 b b.surface := by
    intro hmem
    have hlocal : b.localMap b.member ∈ b.surface.map b.localMap :=
      (b.surface.map b.localMap).mem_of_dvd hE.dvd hmem
    have hold : K1_13_6_2_4.oldEmbedding b.member ∈ bGraphLift77 b b.surface := by
      change b.onGraph (K1_13_6_2_4.oldEmbedding b.member) ∈ b.surface.map b.localMap
      rw [bGraph_old77]; exact hlocal
    have hcont := bGraphLift_comap77 b b.surface b.base.isPrime b.chart.2.2
    exact b.proper (hcont ▸ hold)
  have hC : (K1_13_6_2_4.sectionIdeal (bGraphLift77 b b.surface) E).IsMinimalPrime
      (bGraphLift77 b b.curve) := by
    have hSC : b.surface ≤ b.curve := le_sup_left.trans b.divisor.le
    have hm : b.member ∈ b.curve := b.divisor.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    refine ⟨⟨bGraphLift_prime77 b b.curve b.divisor.isPrime b.regularCurve,
      sup_le (Ideal.comap_mono (Ideal.map_mono hSC)) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩, ?_⟩
    · change b.onGraph E ∈ b.curve.map b.localMap
      exact (b.curve.map b.localMap).mem_of_dvd hE.dvd' (Ideal.mem_map_of_mem _ hm)
    · intro T hT hTC
      let P := T.comap K1_13_6_2_4.oldEmbedding
      have hP : P.IsPrime := by let := hT.1; exact Ideal.comap_isPrime K1_13_6_2_4.oldEmbedding _
      have hPC : P ≤ b.curve := by
        have hle := Ideal.comap_mono (f := K1_13_6_2_4.oldEmbedding) hTC
        rwa [bGraphLift_comap77 b b.curve b.divisor.isPrime b.regularCurve] at hle
      have hS : b.surface ≤ P := by
        have hle := Ideal.comap_mono (f := K1_13_6_2_4.oldEmbedding)
          (le_sup_left.trans hT.2 : bGraphLift77 b b.surface ≤ T)
        rwa [bGraphLift_comap77 b b.surface b.base.isPrime b.chart.2.2] at hle
      have hreg : b.sigma ∉ P := fun h => b.regularCurve (hPC h)
      have hEq : T = bGraphLift77 b P := bPrime_eq_graphLift77 b T hT.1 hreg
        (hT.2 (Ideal.mem_sup_left (by
          change b.onGraph b.graph ∈ b.surface.map b.localMap
          rw [bOnGraph_graph77]; exact Ideal.zero_mem _)))
      have hEmem : E ∈ T := hT.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      rw [hEq] at hEmem
      have hold : K1_13_6_2_4.oldEmbedding b.member ∈ bGraphLift77 b P := by
        change b.onGraph (K1_13_6_2_4.oldEmbedding b.member) ∈ P.map b.localMap
        rw [bGraph_old77]
        exact (P.map b.localMap).mem_of_dvd hE.dvd hEmem
      have hmP : b.member ∈ P := by
        have hh : b.member ∈ (bGraphLift77 b P).comap K1_13_6_2_4.oldEmbedding := hold
        rwa [bGraphLift_comap77 b P hP hreg] at hh
      have hCP : b.curve ≤ P :=
        b.divisor.2 ⟨hP, sup_le hS ((Ideal.span_singleton_le_iff_mem _).mpr hmP)⟩ hPC
      rw [hEq]
      exact Ideal.comap_mono (Ideal.map_mono hCP)
  have hlen : cycleLength (divisorIdeal b.surface (K1_13_6.membershipTest b.g)) b.curve b.divisor.isPrime ≤
      K1_13_6_2_4.LengthAt (K1_13_6_2_4.sectionIdeal (bGraphLift77 b b.surface) E)
        (bGraphLift77 b b.curve) hC.isPrime := by
    let C := bGraphLift77 b b.curve
    let : C.IsPrime := hC.isPrime
    let : b.curve.IsPrime := b.divisor.isPrime
    let A := Localization.AtPrime C
    let B := Localization.AtPrime b.curve
    let M := IsLocalRing.maximalIdeal B
    let I := K1_13_6_2_4.sectionIdeal (bGraphLift77 b b.surface) E
    let J := divisorIdeal b.surface (K1_13_6.membershipTest b.g)
    let L := J.map (algebraMap GeoJets B)
    have hσ : IsUnit (algebraMap GeoJets B b.sigma) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff B b.curve b.sigma).mpr b.regularCurve
    let φ : b.Local →+* B := IsLocalization.Away.lift b.sigma hσ
    let θ := φ.comp b.onGraph
    have hφ : φ.comp b.localMap = algebraMap GeoJets B :=
      IsLocalization.Away.lift_comp b.sigma hσ
    have hφM : M.comap φ = b.curve.map b.localMap := by
      have hco : (M.comap φ).comap b.localMap = b.curve := by
        rw [Ideal.comap_comap, hφ]
        exact IsLocalization.AtPrime.under_maximalIdeal B b.curve
      calc
        M.comap φ = ((M.comap φ).comap b.localMap).map b.localMap :=
          (IsLocalization.map_under (Submonoid.powers b.sigma) b.Local (M.comap φ)).symm
        _ = _ := congrArg (Ideal.map b.localMap) hco
    have hθM : M.comap θ = C := by
      change M.comap (φ.comp b.onGraph) = (b.curve.map b.localMap).comap b.onGraph
      rw [← Ideal.comap_comap, hφM]
    have hθold : θ.comp K1_13_6_2_4.oldEmbedding = algebraMap GeoJets B := by
      change (φ.comp b.onGraph).comp K1_13_6_2_4.oldEmbedding = _
      rw [RingHom.comp_assoc, bGraph_on_old77, hφ]
    have hθunit (x : C.primeCompl) : IsUnit (θ x) := by
      have hn : θ x ∉ M := by
        intro hm
        have hh : (x : K1_13_6_2.GeoJets5) ∈ M.comap θ := hm
        rw [hθM] at hh
        exact x.2 hh
      simpa only [M, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] using hn
    let ψ : A →+* B := IsLocalization.lift hθunit
    have hψ : ψ.comp (algebraMap K1_13_6_2.GeoJets5 A) = θ := IsLocalization.lift_comp hθunit
    have hsurj : Function.Surjective ψ := by
      apply (IsLocalization.lift_surjective_iff hθunit).mpr
      intro v
      obtain ⟨⟨num, den⟩, hv⟩ := IsLocalization.surj b.curve.primeCompl v
      have hden : K1_13_6_2_4.oldEmbedding den ∈ C.primeCompl := by
        change K1_13_6_2_4.oldEmbedding den ∉ C
        intro hd
        have hm : (den : GeoJets) ∈ C.comap K1_13_6_2_4.oldEmbedding := hd
        change (den : GeoJets) ∈ (bGraphLift77 b b.curve).comap K1_13_6_2_4.oldEmbedding at hm
        rw [bGraphLift_comap77 b b.curve b.divisor.isPrime b.regularCurve] at hm
        exact den.2 hm
      refine ⟨⟨K1_13_6_2_4.oldEmbedding num, ⟨K1_13_6_2_4.oldEmbedding den, hden⟩⟩, ?_⟩
      change v * θ (K1_13_6_2_4.oldEmbedding den) = θ (K1_13_6_2_4.oldEmbedding num)
      have hold (x : GeoJets) : θ (K1_13_6_2_4.oldEmbedding x) = algebraMap GeoJets B x :=
        RingHom.congr_fun hθold x
      simpa only [hold] using hv
    have hI : I ≤ L.comap θ := by
      apply sup_le
      · change (b.surface.map b.localMap).comap b.onGraph ≤ L.comap (φ.comp b.onGraph)
        rw [← Ideal.comap_comap]
        apply Ideal.comap_mono
        apply Ideal.map_le_iff_le_comap.mp
        rw [Ideal.map_map, hφ]
        exact Ideal.map_mono le_sup_left
      · apply (Ideal.span_singleton_le_iff_mem _).mpr
        change φ (b.onGraph E) ∈ L
        have hm : b.member ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        have hm' : φ (b.localMap b.member) ∈ L := by
          rw [show φ (b.localMap b.member) = algebraMap GeoJets B b.member from
            RingHom.congr_fun hφ _]
          exact Ideal.mem_map_of_mem _ hm
        exact L.mem_of_dvd (map_dvd φ hE.dvd') hm'
    have hIL : I.map (algebraMap K1_13_6_2.GeoJets5 A) ≤ L.comap ψ := by
      rwa [Ideal.map_le_iff_le_comap, Ideal.comap_comap, hψ]
    exact K1_13_6_2_4_5.length_le_of_surjection ψ hsurj hIL
  exact ⟨hEprop, ⟨hC, (bWeight77_le b).trans hlen⟩,
    K1_13_6_2_4_5.dim_after_proper_cut (d := 1) hprime hdim hEprop hC⟩

private def bLiftedPoint77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) : Fin 5 → GeoField := by
  classical
  exact if h : b.Contains p then fun i => bLiftedEval77 b p h (MvPolynomial.X i)
    else Fin.lastCases 0 p

private theorem bEval_liftedPoint77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) :
    MvPolynomial.eval (bLiftedPoint77 b p) = bLiftedEval77 b p h := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [bLiftedEval77, K1_13_6_2.Branch.onGraph, bRegEval77_localMap]
  · intro i; simp [bLiftedPoint77, h]

private theorem bLiftedPoint_old77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) (i : Fin 4) :
    bLiftedPoint77 b p i.castSucc = p i := by
  simp [bLiftedPoint77, h, bLiftedEval77, K1_13_6_2.Branch.onGraph, bRegEval77_localMap]

private theorem bLiftedPoint_mem77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) :
    bGraphLift77 b b.curve ≤ K1_13_6_2_4.pointIdeal (bLiftedPoint77 b p) := by
  have hk : bLocalCurve77 b ≤ RingHom.ker (bRegEval77 b p h) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro P hP
    change bRegEval77 b p h (b.localMap P) = 0
    rw [bRegEval77_localMap]
    exact h.1 hP
  intro D hD
  change MvPolynomial.eval (bLiftedPoint77 b p) D = 0
  rw [bEval_liftedPoint77 b p h]
  exact hk hD

private theorem bNext_actual77 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    {S : Polynomial Geom} (h : b.Contains (K1_13_6_2.actualPoint S))
    (hdeg : S.natDegree < taylorLen77) :
    MvPolynomial.eval (K1_13_6_2.actualPoint S) b.next = 0 := by
  have hg := bG_actual77 b h
  change MvPolynomial.eval (genericCoeffs ∘ K1_13.jet S)
    (MvPolynomial.map genericCoeffs (K1_13_6.jetNumerator b.g (taylorLen77 + 1))) = 0
  rw [← MvPolynomial.map_eval genericCoeffs (K1_13.jet S) _]
  change genericCoeffs (atJet (K1_13_6.jetNumerator b.g (taylorLen77 + 1)) S) = 0
  rw [K1_13_6.eval_jetNumerator _ _ hg]
  have h0 : (Polynomial.derivative^[taylorLen77 + 1]) S = 0 :=
    Polynomial.iterate_derivative_eq_zero (by omega)
  rw [h0, mul_zero, map_zero]

private theorem bGraphLift_same_chart77 {f Q : Row 4} {l : ℕ}
    (c₁ c₂ : K1_13_6_2.Branch f Q l) (hr : c₁.r = c₂.r) (hs : c₁.surface = c₂.surface) :
    bGraphLift77 c₁ c₁.surface = bGraphLift77 c₂ c₂.surface := by
  cases c₁; cases c₂; dsimp only at hr hs; subst hr; subst hs; rfl

private theorem bMember_same_chart77 {f Q : Row 4} {l : ℕ}
    (c₁ c₂ : K1_13_6_2.Branch f Q l) (hr : c₁.r = c₂.r) (E : K1_13_6_2.GeoJets5) :
    Associated (c₁.onGraph E) (c₁.localMap c₁.member) ↔ Associated (c₂.onGraph E) (c₂.localMap c₂.member) := by
  cases c₁; cases c₂; dsimp only at hr; subst hr; rfl

/-- **Core Bent Mixed-Volume Bound at `K1_13.taylorLength = 133,672` (ZERO `SmallFactor`):**
    For ANY irreducible `f : Row 4` (`1 ≤ t`), ANY `cut : Row 4` (`¬ f ∣ cut`),
    chamber boxes `p` (containing `f`) and `q` (containing `cut`), and ANY `Γ_sub ⊆ Γ`
    covered by branches `b : K1_13_6_2.Branch f cut 1` with `l ≤ cycleLength (f, cut) b.surface`,
    we have **`1920 * l * Γ_sub.card ≤ tiltedSurface77 p q`**! -/
theorem bent_mixed_bound_77 {w Γ s} (hm : Messages6977 w Γ s)
    (f cut : Row 4) (hf : Irreducible f) (hft : 1 ≤ (shape f).t) (hproper : ¬ f ∣ cut)
    (p q : Shape) (hf_box : InBox (shape f) p) (hcut_box : InBox (shape cut) q)
    (hp_ch : p.j ≤ p.b ∧ 3 * p.t + 3 ≤ p.j ∧ 1 ≤ p.t)
    (hq_ch : Low48BentLattice.Chamber (q, 0))
    (l : ℕ)
    (hcov : ∀ γ ∈ Γ, ∃ b : K1_13_6_2.Branch f cut 1,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f cut) b.surface b.base.isPrime ∧
      b.Contains (K1_13_6_2.actualPoint (extend (s γ)))) :
    1920 * l * Γ.card ≤ tiltedSurface77 p q := by
  classical
  let R := Low48BentCycle.rawFamily (bentCaps77 p q)
  let B := Low48BentCycle.capFamily (bentCaps77 p q)
  have hDB : Low6969ActiveCycle.Doubled R B := bentCaps77_doubled p q
  have hCh : ∀ i, Low48BentLattice.Chamber (bentCaps77 p q i) :=
    bentCaps77_chamber hp_ch.1 hp_ch.2.2 hp_ch.2.1 hq_ch
  have hbudget := bentCaps77_budget hCh
  have hfbox : Low6969ActiveCycle.Section R 0 (K1_13_6_2_4.oldEmbedding (toGeneric f)) :=
    Low48BentCycle.old_section hf_box
  have hQbox : Low6969ActiveCycle.Section R 1 (K1_13_6_2_4.oldEmbedding (toGeneric cut)) :=
    Low48BentCycle.old_section hcut_box
  let point (γ : K) := K1_13_6_2.actualPoint (extend (s γ))
  let assign (γ : Γ) : K1_13_6_2.Branch f cut 1 := Classical.choose (hcov γ.val γ.property)
  have hassign_l (γ : Γ) : (l : ℕ∞) ≤ cycleLength (intersectionIdeal f cut) (assign γ).surface (assign γ).base.isPrime :=
    (Classical.choose_spec (hcov γ.val γ.property)).1
  have hassign_c (γ : Γ) : (assign γ).Contains (point γ.val) :=
    (Classical.choose_spec (hcov γ.val γ.property)).2
  -- Canonicalize branches on the same `(surface, curve)` so `bGraphLift77` is injective per surface fibre!
  let branches0 := Γ.attach.image assign
  -- Pick one representative branch per `(b.surface, b.curve)` pair!
  let key (b : K1_13_6_2.Branch f cut 1) : Ideal GeoJets × Ideal GeoJets := (b.surface, b.curve)
  let keys := branches0.image key
  have hrep (k : Ideal GeoJets × Ideal GeoJets) (hk : k ∈ keys) :
      ∃ b ∈ branches0, key b = k := Finset.mem_image.mp hk
  let rep (k : keys) : K1_13_6_2.Branch f cut 1 := Classical.choose (hrep k.val k.property)
  have hrep_mem (k : keys) : rep k ∈ branches0 := (Classical.choose_spec (hrep k.val k.property)).1
  have hrep_key (k : keys) : key (rep k) = k.val := (Classical.choose_spec (hrep k.val k.property)).2
  let branches := keys.attach.image rep
  have hbranches_sub : branches ⊆ branches0 := by
    intro b hb; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb; exact hrep_mem k
  have hbranches_inj : ∀ b₁ ∈ branches, ∀ b₂ ∈ branches,
      b₁.surface = b₂.surface → b₁.curve = b₂.curve → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ hs hc
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hb₂
    have hk : k₁.val = k₂.val := by
      rw [← hrep_key k₁, ← hrep_key k₂]; exact Prod.ext hs hc
    exact congrArg rep (Subtype.ext hk)
  have hbranches_l (b : K1_13_6_2.Branch f cut 1) (hb : b ∈ branches) :
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f cut) b.surface b.base.isPrime := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp (hbranches_sub hb)
    exact hassign_l γ
  -- Assign every `γ ∈ Γ` to the unique `b ∈ branches` matching `key (assign γ)`!
  let assignB (γ : Γ) : K1_13_6_2.Branch f cut 1 :=
    rep ⟨key (assign γ), Finset.mem_image.mpr ⟨assign γ, Finset.mem_image.mpr ⟨γ, Finset.mem_attach _ _, rfl⟩, rfl⟩⟩
  have hassignB_mem (γ : Γ) : assignB γ ∈ branches :=
    Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩
  have hassignB_contains (γ : Γ) : (assignB γ).Contains (point γ.val) := by
    have hk : key (assignB γ) = key (assign γ) := hrep_key _
    have hs : (assignB γ).surface = (assign γ).surface := congrArg Prod.fst hk
    have hc : (assignB γ).curve = (assign γ).curve := congrArg Prod.snd hk
    have hr : (assignB γ).r = (assign γ).r :=
      P0_9_6_3.canonical_unique (hs ▸ (assignB γ).chart) (assign γ).chart
    have hsig : (assignB γ).sigma = (assign γ).sigma := by
      simp [K1_13_6_2.Branch.sigma, K1_13_6_2.Branch.g, hr]
    exact ⟨hc.symm ▸ (hassign_c γ).1, hsig.symm ▸ (hassign_c γ).2⟩
  let labels (b : K1_13_6_2.Branch f cut 1) : Finset K :=
    Γ.filter (fun γ => ∃ h : γ ∈ Γ, assignB ⟨γ, h⟩ = b)
  have label_sub (b : K1_13_6_2.Branch f cut 1) : labels b ⊆ Γ := Finset.filter_subset _ _
  have contains_label (b : K1_13_6_2.Branch f cut 1) (γ : K) (hγ : γ ∈ labels b) : b.Contains (point γ) := by
    obtain ⟨h, rfl⟩ := (Finset.mem_filter.mp hγ).2; exact hassignB_contains ⟨γ, h⟩
  have labels_nonempty (b : K1_13_6_2.Branch f cut 1) (hb : b ∈ branches) : (labels b).Nonempty := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨γ, _, hγeq⟩ := Finset.mem_image.mp (hrep_mem k)
    refine ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property, γ.property, ?_⟩⟩
    have hkey_eq : key (assignB γ) = key (rep k) := by
      have h1 : key (assignB γ) = key (assign γ) := hrep_key _
      have h2 : key (rep k) = k.val := hrep_key k
      rw [h1, hγeq, h2]
    exact hbranches_inj (assignB γ) (hassignB_mem γ) (rep k)
      (Finset.mem_image.mpr ⟨k, Finset.mem_attach _ _, rfl⟩)
      (congrArg Prod.fst hkey_eq) (congrArg Prod.snd hkey_eq)
  let isSimple (b : K1_13_6_2.Branch f cut 1) : Prop :=
    cycleLength (divisorIdeal b.surface (K1_13_6.membershipTest b.g)) b.curve b.divisor.isPrime = 1
  have available (b : K1_13_6_2.Branch f cut 1) : ∃ T ⊆ labels b,
      (isSimple b → T = labels b) ∧
      (b ∈ branches → ¬ isSimple b → 0 < T.card ∧ K1_13_6.CurveSections (labels b) s T.card ∧
        K1_13_6_2.Demand (labels b) s T) := by
    by_cases hs : isSimple b
    · exact ⟨labels b, Finset.Subset.rfl, fun _ => rfl, fun _ hn => (hn hs).elim⟩
    by_cases hb : b ∈ branches
    · obtain ⟨T, hsub, hd⟩ := K1_13_6_2.maximal_demand (labels b) s (labels_nonempty b hb)
      exact ⟨T, hsub, fun h => (hs h).elim, fun _ _ => hd⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => (hs h).elim, fun h _ => (hb h).elim⟩
  choose demanded demand_sub demand_simple demand_multiple using available
  let points (b : K1_13_6_2.Branch f cut 1) := (demanded b).image point
  have points_card (b : K1_13_6_2.Branch f cut 1) : (points b).card = (demanded b).card := by
    apply Finset.card_image_of_injOn
    intro γ hγ δ hδ heq
    exact hm.distinct (label_sub b (demand_sub b hγ)) (label_sub b (demand_sub b hδ))
      (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective heq))
  have points_on (b : K1_13_6_2.Branch f cut 1) (y : K1_13_6_2.JetPoint) (hy : y ∈ points b) : b.Contains y := by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
    exact contains_label b γ (demand_sub b hγ)
  have hdegΓ (γ : K) (hγ : γ ∈ Γ) : (s γ).natDegree < taylorLen77 :=
    (hm.degree γ hγ).trans_lt (by decide : bankDegree6977 < taylorLen77)
  -- Chart support for any `b : K1_13_6_2.Branch f cut 1`: `InBox (shape b.g) p`!
  have hb_inbox (b : K1_13_6_2.Branch f cut 1) : InBox (shape b.g) p := by
    have hiter : ∀ r : ℕ, InBox (shape ((separant^[r]) f)) (shape f) := by
      intro r; induction r with
      | zero => exact ⟨le_rfl, le_rfl, le_rfl⟩
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨?_, ?_, ?_⟩
        · change ((separant ((separant^[r]) f))).totalDegree ≤ f.totalDegree
          simpa only [← Function.iterate_succ_apply'] using P0_9_6_3.iterate_separant_degree f (r + 1)
        · change indexDegree (MvPolynomial.pderiv 3 ((separant^[r]) f)) ≤ indexDegree f
          refine (Finset.sup_le fun m hm => ?_).trans ih.2.1
          have hmem : m + Finsupp.single (3 : Fin 4) 1 ∈ ((separant^[r]) f).support := by
            rw [MvPolynomial.mem_support_iff] at hm ⊢
            rw [MvPolynomial.coeff_pderiv] at hm
            exact left_ne_zero_of_mul hm
          have hle := Finset.le_sup (f := fun s : JetExp => s.sum fun i a => i.val * a) hmem
          have hadd : (m + Finsupp.single (3 : Fin 4) 1).sum (fun i a => i.val * a) =
              m.sum (fun i a => i.val * a) + 3 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
            simp only [Fin.sum_univ_four, Finsupp.add_apply, Finsupp.single_apply]
            norm_num; omega
          have hle' : m.sum (fun i a => i.val * a) + 3 ≤
              ((separant^[r]) f).support.sup (fun s => s.sum fun i a => i.val * a) := hadd ▸ hle
          change m.sum (fun i a => i.val * a) ≤ ((separant^[r]) f).support.sup (fun s => s.sum fun i a => i.val * a)
          omega
        · change (MvPolynomial.pderiv 3 ((separant^[r]) f)).degreeOf 3 ≤ f.degreeOf 3
          exact ((MvPolynomial.degreeOf_pderiv_le_sub_one 3 _).trans (Nat.sub_le _ _)).trans ih.2.2
    have h1 := hiter b.r
    exact ⟨h1.1.trans hf_box.1, h1.2.1.trans hf_box.2.1, h1.2.2.trans hf_box.2.2⟩
  have hchart (b : K1_13_6_2.Branch f cut 1) :
      Low6969ActiveCycle.Section R 2 b.graph ∧
      (∃ E, Low6969ActiveCycle.Section R 3 E ∧ Associated (b.onGraph E) (b.localMap b.member)) ∧
      (∃ H, Low6969ActiveCycle.Section R 4 H ∧ Associated (b.onGraph H) (b.localMap b.next)) ∧
      (∀ x a : K, Low6969ActiveCycle.Section R 4 (bValuePoly77 taylorLen77 b.g (taylorLen77 - 3) x a)) := by
    have htl : taylorLen77 = 133672 := rfl
    have hcs := Low48BentSupport.chart_support ⟨hp_ch.1, by omega⟩ hp_ch.2.2 (hb_inbox b)
    have hE_sec : Low6969ActiveCycle.Section R 3
        (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g (taylorLen77 - 4))) := by
      have hpad := (hcs.2 (taylorLen77 - 4)).2 taylorLen77 (by omega)
      have heq : K1_13_6_2_2.padded b.g (taylorLen77 - 4) taylorLen77 =
          K1_13_6_2_2.numerator b.g (taylorLen77 - 4) := by
        rw [K1_13_6_2_2.padded, dite_eq_right (by omega : ¬ taylorLen77 < 4)]
        simp [K1_13_6_2_2.denominator]
      rw [heq] at hpad; exact hpad
    have hH_sec : Low6969ActiveCycle.Section R 4
        (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g (taylorLen77 - 3))) := by
      have hpad := (hcs.2 (taylorLen77 - 3)).2 (taylorLen77 + 1) (by omega)
      have heq : K1_13_6_2_2.padded b.g (taylorLen77 - 3) (taylorLen77 + 1) =
          K1_13_6_2_2.numerator b.g (taylorLen77 - 3) := by
        rw [K1_13_6_2_2.padded, dite_eq_right (by omega : ¬ taylorLen77 + 1 < 4)]
        simp [K1_13_6_2_2.denominator]
      rw [heq] at hpad; exact hpad
    have hgraph_eq : K1_13_6_2_2.generic5 (K1_13_6_2_2.rawGraph b.g) = b.graph := by
      unfold K1_13_6_2.Branch.graph K1_13_6_2_2.generic5 K1_13_6_2_2.rawGraph
      simp [K1_13_6_2.Branch.sigma, K1_13_6_2_2.lift4, toGeneric, MvPolynomial.map_rename, map_ofNat]
    refine ⟨hgraph_eq ▸ hcs.1,
      ⟨_, hE_sec, by simpa [K1_13_6_2.Branch.member, K1_13_6.membershipTest,
        show taylorLen77 - 4 + 4 = taylorLen77 by omega] using bNum_associated77 b (taylorLen77 - 4)⟩,
      ⟨_, hH_sec, by simpa [K1_13_6_2.Branch.next, K1_13_6.nextTest,
        show taylorLen77 - 3 + 4 = taylorLen77 + 1 by omega] using bNum_associated77 b (taylorLen77 - 3)⟩,
      fun x a => bValuePoly77_section ⟨hp_ch.1, by omega⟩ hp_ch.2.2 (hb_inbox b)
        taylorLen77 (taylorLen77 - 3) (by omega) x a⟩
  -- Initial 2-cut bound on `S := branches.image Branch.surface`!
  let S := branches.image K1_13_6_2.Branch.surface
  let A0 := K1_13_6_2_4.sectionIdeal ⊥ (K1_13_6_2_4.oldEmbedding (toGeneric f))
  let J0 := K1_13_6_2_4.sectionIdeal A0 (K1_13_6_2_4.oldEmbedding (toGeneric cut))
  obtain ⟨hregQ, hAlgebra⟩ := P0_9_6_2_3.cylinder_comparison f cut hf hproper
  have hregf : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal K1_13_6_2.GeoJets5)
      (K1_13_6_2_4.oldEmbedding (toGeneric f))) := by
    apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
    exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne
      (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero)
  have hA0dim : K1_13_6_2_4.DimLE A0 4 := K1_13_6_2_4.dim_le_after_section hregf K1_13_6_2_4.ambient_dim
  have hJ0dim : K1_13_6_2_4.DimLE J0 3 := K1_13_6_2_4.dim_le_after_section hregQ hA0dim
  have hgeom (P : Ideal GeoJets) (hP : P ∈ S) :
      (K1_13_6_2_4.cylinder P).IsPrime ∧ K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder P) 3 ∧
      ∃ hc : J0.IsMinimalPrime (K1_13_6_2_4.cylinder P),
        (l : ℕ∞) ≤ K1_13_6_2_4.LengthAt J0 (K1_13_6_2_4.cylinder P) hc.isPrime := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hd, hc, hl⟩ := hAlgebra b.surface b.base
    exact ⟨hc.isPrime, hd, hc, (hbranches_l b hb).trans hl⟩
  have hsumZ : (∑ P ∈ S, (l : ℚ) * Low48BentCycle.mixedDegree B (K1_13_6_2_4.cylinder P) {2, 3, 4}) ≤
      Low48BentCycle.mixedDegree B ⊥ Finset.univ := by
    have hs := Low48BentCycle.cycleComparison B hDB.double_zero hDB.double_coordinates J0 {2, 3, 4}
      hJ0dim S K1_13_6_2_4.cylinder (fun _ => l) K1_13_6_2_4.cylinder_injective.injOn
      (fun P hP => (hgeom P hP).2.2)
    have hcutQ := Low48BentCycle.properCut B hDB.double_zero A0 {2, 3, 4} 1 (by decide) hA0dim
      (K1_13_6_2_4.oldEmbedding (toGeneric cut))
      (fun m hm => hDB.raw_mem (hQbox m hm)) (Low6969ActiveCycle.square_support hDB hQbox) hregQ
    have hcutf := Low48BentCycle.properCut B hDB.double_zero ⊥ {1, 2, 3, 4} 0 (by decide)
      K1_13_6_2_4.ambient_dim (K1_13_6_2_4.oldEmbedding (toGeneric f))
      (fun m hm => hDB.raw_mem (hfbox m hm)) (Low6969ActiveCycle.square_support hDB hfbox) hregf
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    rw [hall] at hcutf
    exact hs.trans (hcutQ.trans hcutf)
  -- Per-surface fibre bound: `∑ c ∈ fibre P, bWeight77 c * (points c).card ≤ mixedDegree B (cylinder P) {2, 3, 4}`!
  let fibre (P : Ideal GeoJets) := branches.filter fun b => b.surface = P
  have hfibre (P : Ideal GeoJets) (hP : P ∈ S) :
      (∑ c ∈ fibre P, (bWeight77 c : ℚ) * ((points c).card : ℚ)) ≤
        Low48BentCycle.mixedDegree B (K1_13_6_2_4.cylinder P) {2, 3, 4} := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    let G := bGraphLift77 b b.surface
    let C (c : K1_13_6_2.Branch f cut 1) := bGraphLift77 c c.curve
    obtain ⟨hboxG, ⟨E, hboxE, hE⟩, _, _⟩ := hchart b
    obtain ⟨hZprime, hZdim, _⟩ := hgeom _ hP
    obtain ⟨hproperG, hG, hGdim⟩ := bHgraph77 b hZprime hZdim
    have hsame_chart (c : K1_13_6_2.Branch f cut 1) (hcs : c.surface = b.surface) :
        c.r = b.r := P0_9_6_3.canonical_unique (hcs ▸ c.chart) b.chart
    have hC (c : K1_13_6_2.Branch f cut 1) (hcs : c.surface = b.surface) :
        K1_13_6_2_4.Component G E (C c) (bWeight77 c) ∧ K1_13_6_2_4.OfDim (C c) 1 := by
      have hr : c.r = b.r := hsame_chart c hcs
      have hGeq : bGraphLift77 c c.surface = G := bGraphLift_same_chart77 c b hr hcs
      have hE' : Associated (c.onGraph E) (c.localMap c.member) := (bMember_same_chart77 c b hr E).mpr hE
      have hm := bHmember77 c (hGeq.symm ▸ hG.minimal.isPrime) (hGeq.symm ▸ hGdim) hE'
      exact ⟨hGeq ▸ hm.2.1, hm.2.2⟩
    have hproperE : E ∉ G := (bHmember77 b hG.minimal.isPrime hGdim hE).1
    have inj : Set.InjOn C (fibre b.surface : Set (K1_13_6_2.Branch f cut 1)) := by
      intro c hc d hd he
      have hcF := (Finset.mem_filter.mp hc).1
      have hcs := (Finset.mem_filter.mp hc).2
      have hdF := (Finset.mem_filter.mp hd).1
      have hds := (Finset.mem_filter.mp hd).2
      apply hbranches_inj c hcF d hdF (hcs.trans hds.symm)
      rw [← bGraphLift_comap77 c c.curve c.divisor.isPrime c.regularCurve,
        ← bGraphLift_comap77 d d.curve d.divisor.isPrime d.regularCurve]
      exact congrArg (Ideal.comap K1_13_6_2_4.oldEmbedding) he
    have hmarks : (∑ c ∈ fibre b.surface, (bWeight77 c : ℚ) * ((points c).card : ℚ)) ≤
        ∑ c ∈ fibre b.surface, (bWeight77 c : ℚ) * Low48BentCycle.mixedDegree B (C c) {4} := by
      refine Finset.sum_le_sum fun c hc => ?_
      obtain ⟨hcF, hcs⟩ := Finset.mem_filter.mp hc
      obtain ⟨hcomp, hdim⟩ := hC c hcs
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      let U := (points c).image (bLiftedPoint77 c)
      have hUcard : U.card = (points c).card := Finset.card_image_of_injOn fun x hx y hy he => by
        funext i
        have hz := congrFun he i.castSucc
        rwa [bLiftedPoint_old77 c x (points_on c x hx), bLiftedPoint_old77 c y (points_on c y hy)] at hz
      rw [← hUcard]
      apply Low6969ActiveCycle.point_bound hDB (C c) hcomp.minimal.isPrime hdim U
      · intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact bLiftedPoint_mem77 c y (points_on c y hy)
      · obtain ⟨_, _, ⟨H, hHsec, hHeq⟩, hval⟩ := hchart c
        by_cases hsimp : isSimple c
        · -- Simple branch: `c.next ∉ c.curve`, so `H ∉ C c` and `H` vanishes on all `U`!
          have hnext_not : c.next ∉ c.curve := c.terminal.resolve_left (not_not.mpr hsimp)
          have hH_not : H ∉ C c := by
            intro hmem
            have hloc : c.localMap c.next ∈ c.curve.map c.localMap :=
              (c.curve.map c.localMap).mem_of_dvd hHeq.dvd hmem
            have hold : K1_13_6_2_4.oldEmbedding c.next ∈ bGraphLift77 c c.curve := by
              change c.onGraph (K1_13_6_2_4.oldEmbedding c.next) ∈ c.curve.map c.localMap
              rw [bGraph_old77]; exact hloc
            exact hnext_not (bGraphLift_comap77 c c.curve c.divisor.isPrime c.regularCurve ▸ hold)
          refine Or.inr ⟨H, hHsec, hH_not, fun z hz => ?_⟩
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
          rw [bEval_liftedPoint77 c (point γ) (points_on c _ hy)]
          have h0 := bNext_actual77 c (points_on c _ hy) (by
            rw [Polynomial.natDegree_map]; exact hdegΓ γ (label_sub c (demand_sub c hγ)))
          obtain ⟨u, hu⟩ := hHeq
          have h1 := congrArg (bRegEval77 c (point γ) (points_on c _ hy)) hu
          rw [map_mul, bRegEval77_localMap, h0] at h1
          have hune : bRegEval77 c (point γ) (points_on c _ hy) u ≠ 0 :=
            (u.isUnit.map (bRegEval77 c (point γ) (points_on c _ hy))).ne_zero
          exact (mul_eq_zero.mp h1).resolve_right hune
        · -- Multiple branch: use `demand_multiple c hcF hsimp`!
          rcases (demand_multiple c hcF hsimp).2.2 with hone | ⟨x, a, ⟨δ, hδ, hδval⟩, heq⟩
          · exact Or.inl (by rw [hUcard, points_card, hone])
          · refine Or.inr ⟨bValuePoly77 taylorLen77 c.g (taylorLen77 - 3) x a, hval x a, ?_, ?_⟩
            · intro hmem
              have hδon := contains_label c δ hδ
              have h0 : MvPolynomial.eval (bLiftedPoint77 c (point δ))
                  (bValuePoly77 taylorLen77 c.g (taylorLen77 - 3) x a) = 0 :=
                bLiftedPoint_mem77 c (point δ) hδon hmem
              rw [bEval_liftedPoint77 c (point δ) hδon] at h0
              exact hδval ((bValue_section77 c x a (s δ) (hdegΓ δ (label_sub c hδ)) hδon).mp h0)
            · intro z hz
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
              rw [bEval_liftedPoint77 c (point γ) (points_on c _ hy)]
              have hvalγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
              exact (bValue_section77 c x a (s γ) (hdegΓ γ (label_sub c (demand_sub c hγ)))
                (points_on c _ hy)).mpr hvalγ
    have hEbound := Low48BentCycle.divisorBound B hDB.double_zero hDB.double_coordinates G {4} 3
      hG.minimal.isPrime (by decide) hGdim E (fun m hm => hDB.raw_mem (hboxE m hm))
      (Low6969ActiveCycle.square_support hDB hboxE) hproperE
      (fibre b.surface) C bWeight77 inj (fun c hc => (hC c (Finset.mem_filter.mp hc).2).1)
    have hGbound := Low48BentCycle.divisorBound B hDB.double_zero hDB.double_coordinates
      (K1_13_6_2_4.cylinder b.surface) {3, 4} 2 hZprime (by decide) hZdim
      b.graph (fun m hm => hDB.raw_mem (hboxG m hm))
      (Low6969ActiveCycle.square_support hDB hboxG) hproperG {G} id (fun _ => 1)
      (fun _ _ _ _ h => h) (fun P hP => by obtain rfl := Finset.mem_singleton.mp hP; exact hG)
    have hGbound' : Low48BentCycle.mixedDegree B G {3, 4} ≤
        Low48BentCycle.mixedDegree B (K1_13_6_2_4.cylinder b.surface) {2, 3, 4} := by
      simpa only [Finset.sum_singleton, Nat.cast_one, one_mul, id_eq] using hGbound
    exact hmarks.trans (hEbound.trans hGbound')
  -- Assemble total weighted charge `l * ∑ b ∈ branches, bWeight77 b * (points b).card ≤ mixedDegree B ⊥ univ`!
  have hcharge : (l : ℚ) * (∑ b ∈ branches, (bWeight77 b : ℚ) * ((points b).card : ℚ)) ≤
      Low48BentCycle.mixedDegree B ⊥ Finset.univ := by
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := K1_13_6_2.Branch.surface)
      (fun b hb => Finset.mem_image_of_mem _ hb)]
    refine le_trans (Finset.sum_le_sum fun P hP => ?_) hsumZ
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hfibre P hP) (Nat.cast_nonneg _)
  -- Split `branches` into `simple` (`bWeight77 = 1`, `points = labels`) and `multiple` (`bWeight77 = 2`, `CurveSections`)!
  let simple := branches.filter isSimple
  let multiple := branches.filter (fun b => ¬ isSimple b)
  let eM := multiple.equivFin
  let C_pieces : K1_13_6.Pieces Γ :=
    { n := multiple.card
      piece := fun i => labels (eM.symm i).val
      subset := fun i => label_sub (eM.symm i).val
      degree := fun i => (demanded (eM.symm i).val).card }
  let B_simple := simple.biUnion labels
  have hmult_mem (i : Fin C_pieces.n) := Finset.mem_filter.mp (eM.symm i).property
  have hC_curves : C_pieces.curves s := fun i => (demand_multiple _ (hmult_mem i).1 (hmult_mem i).2).2.1
  have hC_pos : ∀ i, 0 < C_pieces.degree i := fun i => (demand_multiple _ (hmult_mem i).1 (hmult_mem i).2).1
  have hC_cap : C_pieces.union.card ≤ 2 * C_pieces.total :=
    Koala6978.Jet4.Case2C.pieces_curve_capacity_integral_78 C_pieces hm.to6978 hC_curves hC_pos
  have hcover : Γ ⊆ C_pieces.union ∪ B_simple := by
    intro γ hγ
    let b := assignB ⟨γ, hγ⟩
    have hb : b ∈ branches := hassignB_mem ⟨γ, hγ⟩
    have hlab : γ ∈ labels b := Finset.mem_filter.mpr ⟨hγ, hγ, rfl⟩
    by_cases hs : isSimple b
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hs⟩, hlab⟩)
    · have hbm : b ∈ multiple := Finset.mem_filter.mpr ⟨hb, hs⟩
      apply Finset.mem_union_left _
      refine Finset.mem_biUnion.mpr ⟨eM ⟨b, hbm⟩, Finset.mem_univ _, ?_⟩
      change γ ∈ labels (eM.symm (eM ⟨b, hbm⟩)).val
      simpa only [Equiv.symm_apply_apply] using hlab
  have htotal : C_pieces.total = ∑ b ∈ multiple, (demanded b).card := by
    change ∑ i : Fin multiple.card, (demanded (eM.symm i).val).card = _
    rw [Fintype.sum_equiv eM.symm (fun i => (demanded (eM.symm i).val).card)
      (fun b : multiple => (demanded b.val).card) (fun _ => rfl), Finset.univ_eq_attach]
    exact Finset.sum_attach multiple (fun b => (demanded b).card)
  have hsimple_sum : (∑ b ∈ simple, bWeight77 b * (points b).card) = ∑ b ∈ simple, (labels b).card := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hs := (Finset.mem_filter.mp hb).2
    rw [points_card, demand_simple b hs, bWeight77, if_pos hs, one_mul]
  have hmult_sum : (∑ b ∈ multiple, bWeight77 b * (points b).card) = 2 * C_pieces.total := by
    rw [htotal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hs := (Finset.mem_filter.mp hb).2
    rw [points_card, bWeight77, if_neg hs]
  have hpart : (∑ b ∈ simple, bWeight77 b * (points b).card) +
      (∑ b ∈ multiple, bWeight77 b * (points b).card) =
      ∑ b ∈ branches, bWeight77 b * (points b).card :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hpay : Γ.card ≤ ∑ b ∈ branches, bWeight77 b * (points b).card := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le C_pieces.union B_simple)
    have h2 : B_simple.card ≤ ∑ b ∈ simple, (labels b).card := Finset.card_biUnion_le
    omega
  have hcount := (mul_le_mul_of_nonneg_left hcharge (by norm_num : (0 : ℚ) ≤ 60 * 32)).trans hbudget
  have hcountN : 1920 * l * (∑ b ∈ branches, bWeight77 b * (points b).card) ≤ tiltedSurface77 p q := by
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    simpa only [← mul_assoc, show (60 : ℚ) * 32 = 1920 by norm_num] using hcount
  exact (Nat.mul_le_mul_left (1920 * l) hpay).trans hcountN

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

/-- Helper: given `U r ⊆ restrictSupport GenericField jetColumns` of dim `d r` with
    `d r > (427286700047 - boxCnt) + cofactorBound`, produces `Q : Row 4` in box `(B, J, T)` with
    `¬ f ^ cur ∣ Q` and `∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r`! -/
theorem exists_pr714_not_pow_dvd {Γ : Finset K} {s : K → Polynomial K} {r : ℕ}
    (U : Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (d_r : ℕ) (hfin : Module.finrank GenericField U = d_r)
    (hsupp : ∀ P ∈ U, P.support ⊆ jetColumns)
    (hclear : ∀ P ∈ U, P ≠ 0 →
      ∃ Q : Row 4, Q ≠ 0 ∧ Q.support = P.support ∧
        (∃ c : Polynomial Geom, c ≠ 0 ∧
          MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) Q =
            MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) ∧
        ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r)
    (f : Row 4) (hf : f ≠ 0) (B J T boxCnt cur : ℕ)
    (hbox_cnt : boxCnt ≤ ExpandedGateBox6970.ambCount B J T)
    (hgt : (427286700047 - boxCnt) +
      (if cur * (shape f).b ≤ B ∧ cur * (shape f).j ≤ J ∧ cur * (shape f).t ≤ T then
        ExpandedGateBox6970.ambCount (B - cur * (shape f).b) (J - cur * (shape f).j) (T - cur * (shape f).t)
       else 0) < d_r) :
    ∃ Q : Row 4, Q ≠ 0 ∧ InBox (shape Q) ⟨B, J, T⟩ ∧ InBox (shape Q) ExpandedPrimary6970.primaryBox ∧
      ¬ (f ^ cur ∣ Q) ∧ ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r := by
  classical
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let inBoxSet := jetColumns.filter (ExpandedGateBox6970.fitsBox B J T)
  let outSet := jetColumns \ inBoxSet
  let W : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    U ⊓ MvPolynomial.restrictSupport GenericField (inBoxSet : Set JetExp)
  -- Project `U` onto `outSet → GenericField`; ker = `W`, so `finrank W + outSet.card ≥ d_r`!
  let projOut : U →ₗ[GenericField] (outSet → GenericField) :=
    { toFun := fun P m => P.val.coeff m.val
      map_add' := fun a b => by ext m; simp
      map_smul' := fun c a => by ext m; simp }
  have hker_proj : ∀ P : U, P ∈ LinearMap.ker projOut ↔ P.val ∈ W := by
    intro P
    simp only [projOut, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, _root_.funext_iff, Pi.zero_apply,
      Subtype.forall, W, Submodule.mem_inf, MvPolynomial.mem_restrictSupport_iff, Finset.mem_coe]
    constructor
    · intro h0
      refine ⟨P.property, fun m hm => ?_⟩
      have hm_col : m ∈ jetColumns := hsupp P.val P.property hm
      by_contra hnot
      exact (MvPolynomial.mem_support_iff.mp hm) (h0 m (Finset.mem_sdiff.mpr ⟨hm_col, hnot⟩))
    · rintro ⟨_, hW⟩ m hm
      have hnot : m ∉ inBoxSet := (Finset.mem_sdiff.mp hm).2
      exact MvPolynomial.notMem_support_iff.mp fun hsup => hnot (hW hsup)
  let evAll : U →ₗ[GenericField] (jetColumns → GenericField) :=
    { toFun := fun P m => P.val.coeff m.val
      map_add' := fun a b => by ext m; simp
      map_smul' := fun c a => by ext m; simp }
  have hevAll : Function.Injective evAll := fun a b h => by
    apply Subtype.ext
    ext m
    by_cases hm : m ∈ jetColumns
    · exact congrFun h ⟨m, hm⟩
    · have h1 : a.val.coeff m = 0 := MvPolynomial.notMem_support_iff.mp fun hs => hm (hsupp a.val a.property hs)
      have h2 : b.val.coeff m = 0 := MvPolynomial.notMem_support_iff.mp fun hs => hm (hsupp b.val b.property hs)
      exact h1.trans h2.symm
  have hU_fin : Module.Finite GenericField U := Module.Finite.of_injective evAll hevAll
  haveI : Module.Finite GenericField U := hU_fin
  have hW_fin : Module.Finite GenericField W :=
    Module.Finite.of_injective (evAll.comp (Submodule.inclusion inf_le_left))
      (hevAll.comp (Submodule.inclusion_injective inf_le_left))
  have hker_eq_W : Module.finrank GenericField (LinearMap.ker projOut) = Module.finrank GenericField W := by
    let e : LinearMap.ker projOut ≃ₗ[GenericField] W :=
      { toFun := fun P => ⟨P.val.val, (hker_proj P.val).mp P.property⟩
        invFun := fun Q => ⟨⟨Q.val, Q.property.1⟩, (hker_proj ⟨Q.val, Q.property.1⟩).mpr Q.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrk_all : ∀ {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
      {α : Type} [Fintype α] (L : V →ₗ[F] (α → F)),
      Module.finrank F V ≤ Fintype.card α + Module.finrank F (LinearMap.ker L) := by
    intro F _ V _ _ _ α _ L
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank F (LinearMap.range L) ≤ Fintype.card α := by
      have h3 := Submodule.finrank_le (LinearMap.range L)
      rwa [Module.finrank_pi (R := F)] at h3
    omega
  have hrk_ge : d_r ≤ outSet.card + Module.finrank GenericField W := by
    have h1 := hrk_all (F := GenericField) (V := U) (α := outSet) projOut
    rw [hfin, Fintype.card_coe, hker_eq_W] at h1
    exact h1
  have hout_card : outSet.card = 427286700047 - ExpandedGateBox6970.ambCount B J T := by
    have hsub : inBoxSet ⊆ jetColumns := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, jetColumns_card_77]
    rfl
  have hW_ge : d_r - (427286700047 - boxCnt) ≤ Module.finrank GenericField W := by omega
  -- Now show `∃ P ∈ W, ¬ (toG f) ^ cur ∣ P` via `cofactor_rank_generic`!
  have hP_ex : ∃ P ∈ W, ¬ (toG f) ^ cur ∣ P := by
    by_contra hall; push_neg at hall
    have hfc_ne : (toG f) ^ cur ≠ 0 := pow_ne_zero cur (by
      intro h0; exact hf (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField)
        (h0.trans (map_zero _).symm)))
    have hdeg_toG : (toG f).totalDegree = (shape f).b := by
      simp only [toG, MvPolynomial.totalDegree,
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)]; rfl
    have hidx_toG : MvPolynomial.weightedTotalDegree oldWeight (toG f) = (shape f).j := by
      simp only [toG, MvPolynomial.weightedTotalDegree,
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)]
      change Finset.sup f.support (fun s => s.weight oldWeight) = indexDegree f
      unfold indexDegree
      refine Finset.sup_congr rfl fun s _ => ?_
      rw [Finsupp.weight_eq_sum, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [oldWeight, smul_eq_mul, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
      omega
    have htop_toG : (toG f).degreeOf 3 = (shape f).t := by
      simp only [toG, MvPolynomial.degreeOf_eq_sup,
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)]
      exact (MvPolynomial.degreeOf_eq_sup 3 f).symm
    have htoGf_ne : toG f ≠ 0 := fun h0 =>
      hf (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField) (h0.trans (map_zero _).symm))
    have hBpow_all : ∀ k : ℕ, ((toG f) ^ k).totalDegree = k * (shape f).b := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero k htoGf_ne) htoGf_ne, ih, hdeg_toG]; ring
    have hJpow_all : ∀ k : ℕ, MvPolynomial.weightedTotalDegree oldWeight ((toG f) ^ k) = k * (shape f).j := by
      intro k; induction k with
      | zero => simp [MvPolynomial.weightedTotalDegree, MvPolynomial.support_one]
      | succ k ih =>
        rw [pow_succ, MvPolynomial.weightedTotalDegree_mul _ _ _ (pow_ne_zero k htoGf_ne) htoGf_ne, ih, hidx_toG]; ring
    have hTpow_all : ∀ k : ℕ, ((toG f) ^ k).degreeOf 3 = k * (shape f).t := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have h1 := MvPolynomial.weightedTotalDegree_mul (Pi.single (3 : Fin 4) 1) ((toG f) ^ k) (toG f)
          (pow_ne_zero k htoGf_ne) htoGf_ne
        simp only [MvPolynomial.weightedTotalDegree_piSingle] at h1
        rw [pow_succ, h1, ih, htop_toG]; ring
    have hcr := cofactor_rank_generic ((toG f) ^ cur) hfc_ne (hBpow_all cur) (hJpow_all cur) (hTpow_all cur) W
      (fun q hq m hm => (MvPolynomial.mem_restrictSupport_iff GenericField).mp hq.2 hm) hall
    omega
  obtain ⟨P, hPW, hPndvd⟩ := hP_ex
  have hPne : P ≠ 0 := fun h0 => hPndvd (h0 ▸ dvd_zero _)
  obtain ⟨Q, hQne, hQsupp, ⟨c, hcne, hQcP⟩, hQord⟩ := hclear P hPW.1 hPne
  have hQ_in : Q.support ⊆ inBoxSet := hQsupp ▸ fun m hm =>
    (MvPolynomial.mem_restrictSupport_iff GenericField).mp hPW.2 hm
  have hQ_box : InBox (shape Q) ⟨B, J, T⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · change Q.totalDegree ≤ B
      rw [← MvPolynomial.weightedTotalDegree_one]
      exact Finset.sup_le fun m hm => (Finset.mem_filter.mp (hQ_in hm)).2.1
    · change indexDegree Q ≤ J
      unfold indexDegree
      refine Finset.sup_le fun m hm => ?_
      have h1 : m.weight oldWeight ≤ J := (Finset.mem_filter.mp (hQ_in hm)).2.2.1
      rw [Finsupp.weight_eq_sum] at h1
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [oldWeight, smul_eq_mul, Fin.sum_univ_four] at h1 ⊢; omega
    · change Q.degreeOf 3 ≤ T
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun m hm => (Finset.mem_filter.mp (hQ_in hm)).2.2.2
  have hQ_prim : InBox (shape Q) ExpandedPrimary6970.primaryBox := by
    have hQ_col : Q.support ⊆ jetColumns := hQ_in.trans (Finset.filter_subset _ _)
    refine ⟨?_, ?_, ?_⟩
    · change Q.totalDegree ≤ 4024
      rw [← MvPolynomial.weightedTotalDegree_one]
      exact Finset.sup_le fun m hm =>
        (ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp (hQ_col hm)).1
    · change indexDegree Q ≤ 1679
      unfold indexDegree
      refine Finset.sup_le fun m hm => ?_
      have h1 : m.weight oldWeight ≤ 1679 := (ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp (hQ_col hm)).2.1
      rw [Finsupp.weight_eq_sum] at h1
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [oldWeight, smul_eq_mul, Fin.sum_univ_four] at h1 ⊢; omega
    · change Q.degreeOf 3 ≤ 500
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun m hm =>
        (ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp (hQ_col hm)).2.2.1
  have hQ_ndvd : ¬ f ^ cur ∣ Q := by
    rintro ⟨q, hq⟩
    apply hPndvd
    have hcG : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ GenericField)).mpr hcne
    refine ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * toG q, ?_⟩
    have h1 := congrArg toG hq
    rw [map_mul, map_pow] at h1
    change toG Q = _ at h1
    rw [show toG Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P from hQcP] at h1
    calc P = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ *
              (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) := by
            rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hcG, map_one, one_mul]
      _ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * ((toG f) ^ cur * toG q) := by rw [h1]
      _ = (toG f) ^ cur * (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * toG q) := by ring
  exact ⟨Q, hQne, hQ_box, hQ_prim, hQ_ndvd, hQord⟩

end
end Subcase2cPool

end Koala6978.Jet4.Descent
