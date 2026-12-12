import ProximityPrize.SubmissionLower.Jet4_Subcase2bBoxUb
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bBoxUb

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape InBox extend OrderAt shape indexDegree)
open K1_13_2_2 (JetExp)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Descent (Messages6977 agreement6977 bankDegree6977 pr714LayerNeed77 pr714Width77 pr714Cutoff77)
open Koala6978.Jet4.Row4Bank8000 (primaryBox8000 maxOrder8000 symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (primaryBox24000 maxOrder24000 symCount24000 layerNeed24000
  jetColumns24000 sourceRank24000 cutoff24000 row4_24000_primary_rank_77)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq Box4Support Box4Submodule mem_box4Submodule_iff
  linWeight)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets toGen shape4_toGen toGen_injective)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor GenBankRow77 generic_basis_layers_77
  pr714_basis_layers_77 trueWeight_of_genBankRow)
open scoped BigOperators

variable (cut : ℕ)

def cutLoop (B J T b j t symCount M W_eff : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, acc => (acc, false)
  | fuel + 1, k, acc =>
    if cut < rReq M W_eff (k - 1) || B < k * b || J < k * j || T < k * t then (acc, true)
    else
      let mult := rReq M W_eff k - rReq M W_eff (k - 1)
      let c := min symCount (box4Ub (B - k * b) (J - k * j) (T - k * t))
      cutLoop B J T b j t symCount M W_eff fuel (k + 1) (acc + mult * c)

def cutCheck (B J T b j t symCount layerNeed M W_eff : ℕ) : Bool :=
  if M = 0 || W_eff = 0 then false
  else
    let res := cutLoop cut B J T b j t symCount M W_eff (box4MaxK B J T b j t) 1 0
    res.2 && decide ((W_eff - 1) * symCount + res.1 < layerNeed)

theorem cutLoop_sound {B J T b j t symCount M W_eff : ℕ}
    (g : ℕ → ℕ) (hm : 1 ≤ M) (hzcut : ∀ k, 1 ≤ k → cut < rReq M W_eff (k-1) → g k = 0)
    (hcap : ∀ k, 1 ≤ k →
      (B < k * b ∨ J < k * j ∨ T < k * t → g k = 0) ∧
      g k ≤ (rReq M W_eff k - rReq M W_eff (k - 1)) *
        min symCount (box4Ub (B - k * b) (J - k * j) (T - k * t)))
    (Kmax : ℕ) :
    ∀ fuel k0 acc, 1 ≤ k0 →
      (cutLoop cut B J T b j t symCount M W_eff fuel k0 acc).2 = true →
      acc + ∑ k ∈ Finset.Icc k0 Kmax, g k ≤
        (cutLoop cut B J T b j t symCount M W_eff fuel k0 acc).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [cutLoop] at h
  | succ m ih =>
    intro k0 acc hk0 hstop
    unfold cutLoop at hstop ⊢; dsimp only at hstop ⊢
    split_ifs at hstop ⊢ with hlt
    · have hor : cut < rReq M W_eff (k0-1) ∨ B < k0 * b ∨ J < k0 * j ∨ T < k0 * t := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt; omega
      have hz : ∑ k ∈ Finset.Icc k0 Kmax, g k = 0 := Finset.sum_eq_zero fun k hk => by
        have hkge : k0 ≤ k := (Finset.mem_Icc.mp hk).1
        rcases hor with hc | hor
        · exact hzcut k (by omega) (hc.trans_le (rReq_mono hm (by omega)))
        have hor' : B < k * b ∨ J < k * j ∨ T < k * t := by
          rcases hor with h1 | h2 | h3
          · exact Or.inl (h1.trans_le (Nat.mul_le_mul_right b hkge))
          · exact Or.inr (Or.inl (h2.trans_le (Nat.mul_le_mul_right j hkge)))
          · exact Or.inr (Or.inr (h3.trans_le (Nat.mul_le_mul_right t hkge)))
        exact (hcap k (by omega)).1 hor'
      rw [hz, add_zero]
    · have hrec := ih (k0 + 1)
        (acc + (rReq M W_eff k0 - rReq M W_eff (k0 - 1)) *
          min symCount (box4Ub (B - k0 * b) (J - k0 * j) (T - k0 * t)))
        (by omega) hstop
      by_cases hleM : k0 ≤ Kmax
      · have hsp : Finset.Icc k0 Kmax = insert k0 (Finset.Icc (k0 + 1) Kmax) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hgk := (hcap k0 hk0).2
        omega
      · have h1 := Finset.Icc_eq_empty (by omega : ¬ k0 ≤ Kmax)
        have h2 := Finset.Icc_eq_empty (by omega : ¬ k0 + 1 ≤ Kmax)
        rw [h1, Finset.sum_empty]; rw [h2, Finset.sum_empty, add_zero] at hrec; omega

/-- **Exact `M`-Weighted `W_eff` Cut Layer Existence (`cutAvoid`):**
    If `cutCheck B.box... M W_eff = true`, then there exists `r ∈ Icc 1 B.maxOrder`,
    `k : ℕ`, and `P ∈ B.U r` such that `rReq M W_eff k ≤ r` and `¬ (F ^ (k + 1) ∣ P)`.
    In particular, every `m ∈ [1..M]` satisfies `m * (r - m * k) ≥ W_eff`! -/
theorem cutAvoid {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) (F : GenJets) (hF0 : F ≠ 0)
    {b j t M W_eff : ℕ}
    (hb : b ≤ (shape4 F).b) (hj : j ≤ (shape4 F).j) (ht : t ≤ (shape4 F).t)
    (hzcut : ∀ r ∈ Icc 1 B.maxOrder, cut < r → B.d r = 0)
    (hchk : cutCheck cut B.box.b B.box.j B.box.t b j t B.symCount B.layerNeed M W_eff = true) :
    ∃ r ∈ Finset.Icc 1 B.maxOrder, ∃ k : ℕ, rReq M W_eff k ≤ r ∧ ∃ P ∈ B.U r, ¬ (F ^ (k + 1) ∣ P) := by
  by_contra hAll; push Not at hAll
  unfold cutCheck at hchk
  have hM0 : 1 ≤ M := by
    by_contra h0; push Not at h0
    have hM' : M = 0 := by omega
    simp [hM'] at hchk
  have hW0 : 1 ≤ W_eff := by
    by_contra h0; push Not at h0
    have hW' : W_eff = 0 := by omega
    simp [hW'] at hchk
  simp only [show M ≠ 0 by omega, show W_eff ≠ 0 by omega, decide_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  -- Define block sum `g k = ∑ r ∈ Icc (rReq (k-1)) (rReq k - 1), if r ≤ B.maxOrder then B.d r else 0`
  let g (k : ℕ) : ℕ :=
    ∑ r ∈ Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1),
      if r ≤ B.maxOrder then B.d r else 0
  have hcap (k : ℕ) (hk : 1 ≤ k) :
      (B.box.b < k * b ∨ B.box.j < k * j ∨ B.box.t < k * t → g k = 0) ∧
      g k ≤ (rReq M W_eff k - rReq M W_eff (k - 1)) *
        min B.symCount (box4Ub (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t)) := by
    have hpt (r : ℕ) (hr_in : r ∈ Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)) :
        (B.box.b < k * b ∨ B.box.j < k * j ∨ B.box.t < k * t → (if r ≤ B.maxOrder then B.d r else 0) = 0) ∧
        (if r ≤ B.maxOrder then B.d r else 0) ≤
          min B.symCount (box4Ub (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t)) := by
      by_cases hle : r ≤ B.maxOrder
      · simp only [hle, ↓reduceIte]
        have hr_lo : rReq M W_eff (k - 1) ≤ r := (Finset.mem_Icc.mp hr_in).1
        have h1le : 1 ≤ r := by
          have := rReq_ge_add (W_eff := W_eff) hM0 (k - 1); omega
        have hr1 : r ∈ Finset.Icc 1 B.maxOrder := Finset.mem_Icc.mpr ⟨h1le, hle⟩
        refine bank_layer_dim_le_of_dvd B F hF0 hb hj ht hr1 fun P hPU => ?_
        have h := hAll r hr1 (k - 1) hr_lo P hPU
        rwa [Nat.sub_add_cancel hk] at h
      · simp only [hle, ↓reduceIte]; exact ⟨fun _ => trivial, Nat.zero_le _⟩
    constructor
    · intro hor
      exact Finset.sum_eq_zero fun r hr => (hpt r hr).1 hor
    · calc g k ≤ ∑ _ ∈ Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1),
              min B.symCount (box4Ub (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t)) :=
            Finset.sum_le_sum fun r hr => (hpt r hr).2
        _ = (Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)).card * _ := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = (rReq M W_eff k - rReq M W_eff (k - 1)) * _ := by
            have hlt := rReq_strictMono (W_eff := W_eff) hM0 (k - 1)
            rw [Nat.sub_add_cancel hk] at hlt
            rw [Nat.card_Icc]; congr 1; omega
  have hsum_blocks :
      ∑ r ∈ Finset.Icc W_eff B.maxOrder, B.d r ≤ ∑ k ∈ Finset.Icc 1 (B.maxOrder + 1), g k := by
    have hcov : ∀ r ∈ Finset.Icc W_eff B.maxOrder,
        ∃ k ∈ Finset.Icc 1 (B.maxOrder + 1), r ∈ Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1) := by
      intro r hr
      have hr' := Finset.mem_Icc.mp hr
      have hex : ∃ k, r < rReq M W_eff k := ⟨r + 1, by have := rReq_ge_add (W_eff := W_eff) hM0 (r + 1); omega⟩
      classical
      let k := Nat.find hex
      have hk_spec : r < rReq M W_eff k := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, rReq_zero hM0] at hk_spec; omega
      have hk_prev : rReq M W_eff (k - 1) ≤ r := by
        by_contra hlt; push Not at hlt
        exact Nat.find_min hex (by omega : k - 1 < k) hlt
      have hk_le : k ≤ B.maxOrder + 1 := by
        have := rReq_ge_add (W_eff := W_eff) hM0 (k - 1); omega
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, Finset.mem_Icc.mpr ⟨hk_prev, by omega⟩⟩
    have hsub : Finset.Icc W_eff B.maxOrder ⊆
        (Finset.Icc 1 (B.maxOrder + 1)).biUnion (fun k => Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)) := by
      intro r hr; obtain ⟨k, hk, hrk⟩ := hcov r hr
      exact Finset.mem_biUnion.mpr ⟨k, hk, hrk⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (B.maxOrder + 1) : Set ℕ)
        (fun k => Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro r hr₁ hr₂
      have h1 := Finset.mem_Icc.mp hr₁; have h2 := Finset.mem_Icc.mp hr₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm := rReq_mono (W_eff := W_eff) hM0 (by omega : k₁ ≤ k₂ - 1)
        have hst := rReq_strictMono (W_eff := W_eff) hM0 (k₁ - 1)
        rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk₁).1] at hst; omega
      · have hm := rReq_mono (W_eff := W_eff) hM0 (by omega : k₂ ≤ k₁ - 1)
        have hst := rReq_strictMono (W_eff := W_eff) hM0 (k₂ - 1)
        rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk₂).1] at hst; omega
    calc ∑ r ∈ Finset.Icc W_eff B.maxOrder, B.d r
        = ∑ r ∈ Finset.Icc W_eff B.maxOrder, (if r ≤ B.maxOrder then B.d r else 0) :=
            Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_Icc.mp hr).2]
      _ ≤ ∑ r ∈ (Finset.Icc 1 (B.maxOrder + 1)).biUnion
              (fun k => Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)),
            (if r ≤ B.maxOrder then B.d r else 0) :=
            Finset.sum_le_sum_of_subset hsub
      _ = ∑ k ∈ Finset.Icc 1 (B.maxOrder + 1), g k := Finset.sum_biUnion hdisj
  have hsp : Finset.Icc 1 B.maxOrder =
      Finset.Icc 1 (min (W_eff - 1) B.maxOrder) ∪ Finset.Icc W_eff B.maxOrder := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj0 : Disjoint (Finset.Icc 1 (min (W_eff - 1) B.maxOrder)) (Finset.Icc W_eff B.maxOrder) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hhead : ∑ r ∈ Finset.Icc 1 (min (W_eff - 1) B.maxOrder), B.d r ≤ (W_eff - 1) * B.symCount := by
    calc _ ≤ ∑ _ ∈ Finset.Icc 1 (min (W_eff - 1) B.maxOrder), B.symCount :=
            Finset.sum_le_sum fun r _ => B.hd_le r
      _ = min (W_eff - 1) B.maxOrder * B.symCount := by simp
      _ ≤ (W_eff - 1) * B.symCount := Nat.mul_le_mul_right _ (min_le_left _ _)
  have hgcut : ∀ k, 1 ≤ k → cut < rReq M W_eff (k-1) → g k = 0 := by
    intro k hk hc
    apply Finset.sum_eq_zero
    intro r hr
    have h := (Finset.mem_Icc.mp hr).1
    split
    · exact hzcut r (Finset.mem_Icc.mpr ⟨by omega, by assumption⟩) (hc.trans_le h)
    · rfl
  have htail_le := cutLoop_sound cut g hM0 hgcut hcap (B.maxOrder + 1)
    (box4MaxK B.box.b B.box.j B.box.t b j t) 1 0 le_rfl hchk.1
  rw [zero_add] at htail_le
  have htot := B.hsum
  rw [hsp, Finset.sum_union hdisj0] at htot
  omega


end
end Koala6978.Jet4.Subcase2bBoxUb
