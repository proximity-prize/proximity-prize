import ProximityPrize.SubmissionLower.Band2429_ExactRank
import ProximityPrize.SubmissionLower.Band2429_Pencil
import ProximityPrize.SubmissionLower.Band2429_RescueSrc
import ProximityPrize.SubmissionLower.Band2429_Wide
import ProximityPrize.SubmissionLower.R6970Height2313Main

set_option Elab.async true
-- merged module: Band2429_WideShrink
section
set_option autoImplicit true
set_option Elab.async true
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Parametric 21-Stage Multi-Helper `Wide5` + `Band.middle` + `ExactRank` Engine (`Band2429_WideShrink`)

Parameterizes `Koala6978.Band2429.Wide` over ANY 5-helper shape profile `prof : Profile`
(combining raw `H_k`, shrunk `H_k`, neighbor-killed `H_k`, and pencil-killed `H_k`),
priced with `Band.middle` (`M.overhead ≤ 2733`) and `Koala6978.Band2429.ExactRank.bound`!
-/

namespace Koala6978.Band2429.WideShrink
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band2429.Helper5
  (helperBank helperReserve helperCutoff helper_nonzero helper_not_two helper_cutoff_fit
   helper_common_caps)
open Koala6978.Band2429.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6978.Band2429.Wide (TerminalPass SurfacePass terminal_failure)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6978.Band2429.ExactRank
open K1 (I K p)
open K1_14 (L Shape Jet Seeds FX jetAt seedHasse atX graphEval)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet jetMarkHom OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn Fits mass mass_mono sectionDegree
  sum_union_le ordinateIncl ODECaps CutCover weight dot emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points
  Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P0_10R_1 (seed_projection)
open HelperPrefix (timesShape)
open MainPrefixSource (hasse_at_mark)
open Far6969RescueGeometry (Model Family word OnMark OnSurface contact_at_mark zero_of_contact
  label_injective proper_cut)
open HighCore82258_3 (envelope_caps)
open DifferentialContact (Native)
open PrefixRows (Common Prepared)
open P1_7_4 (ODEGuard Mass massQ massQ_mono dotQ dotQ_mono_mass dotQ_mono_weight dotQ_scale_add
  pairedCap running weightedBill bill_bound bill_bound_with_final final_credit_nonneg
  degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B
  own_caps retained_mass Stripped initial_factors strip irreducible_cut terminal_piece)
open P1_7_4_3 (mix)
open Research6970.Height2313.Lower6960.Prefix6969Rates (curveMarks mem_curveMarks)
open scoped Classical BigOperators

/-- A 5-helper `Wide5` profile on `[2429, 2580]` (fixed 21 free banks from `WideData`,
variable 5 helper shapes, history table, rates, retained credits, and exact-rank bill). -/
structure Profile where
  helperShape : Fin 5 → Shape
  historyTable : List Mass
  degreeRates : List ℕ
  heightRates : List ℕ
  retainedCredit : Fin 4 → ℕ
  lossCap : ℕ
  prefixCap : ℕ
  degCap : ℕ
  widCap : ℕ

namespace Profile

def movingShape (prof : Profile) (i : Fin 21) : Shape :=
  timesShape (copies i) (prof.helperShape (helperIdx i))

def stage (prof : Profile) (i : Fin 21) : P1_7.Stage :=
  ⟨reserve i, bank i, ⟨prof.movingShape i, 0, 0⟩⟩

def cutShape (prof : Profile) (i : ℕ) : Shape :=
  if hi : i + 1 < 21 then HighCore82258_3.envelope (prof.stage ⟨i + 1, hi⟩) else terminalShape

theorem cutShape_fit (prof : Profile) (i : ℕ) : (prof.cutShape i).J ≤ (prof.cutShape i).B := by
  unfold cutShape
  split
  · exact Nat.le_add_left _ _
  · decide

def introAccount (prof : Profile) (k : Fin 4) : List (Fin 21) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℕ
  | [], cap, old =>
      P1_7_4.introJump cap old (prof.movingShape 0) k +
        K1_14_2_2_2.ordinaryBudget (cap 2) (cap 0) k
  | i :: rest, cap, old =>
      let s := freeShape i
      P1_7_4.introJump cap old s k + prof.introAccount k rest
        (fun j => min (cap j) (P1_7_4.degreeVector s j / (reserve i + 1)))
        (fun j => max (old j) (P1_7_4.introWeight s k j))

def initialCap (prof : Profile) (k : Fin 4) : ℕ :=
  prof.introAccount k introIndices (P1_7_4.degreeVector (freeShape 0)) (fun _ => 0)

def initialMass (prof : Profile) : Mass := fun k => (prof.initialCap k : ℚ)

def history (prof : Profile) (i : ℕ) : Mass :=
  prof.historyTable.getD i prof.initialMass

def cutWeight (prof : Profile) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => (K1_14_2_2.weight (prof.cutShape i) fee k : ℚ)

def seedLimit (prof : Profile) : ℚ :=
  weightedBill 21 (prof.cutWeight 0) prof.history

def pointLimit (prof : Profile) : ℚ :=
  weightedBill 21 (prof.cutWeight 2) (fun _ => prof.initialMass)

def initialSeedLimit (prof : Profile) : ℕ :=
  (K1.p + 1) * prof.initialCap 2 + prof.initialCap 3

def fixedLimit (prof : Profile) : ℕ :=
  ∑ i : Fin 21, (Band.middle.fixedFee (freeShape i).B (freeShape i).J +
    Band.middle.fixedFee (prof.movingShape i).B (prof.movingShape i).J)

def degreeRate (prof : Profile) (i : ℕ) : ℕ := prof.degreeRates.getD i 0
def heightRate (prof : Profile) (i : ℕ) : ℕ := prof.heightRates.getD i 0

def lossWeight (prof : Profile) (i : ℕ) : Mass :=
  fun k => (prof.degreeRate i : ℚ) * prof.cutWeight 0 i k +
    (prof.heightRate i : ℚ) * prof.cutWeight 1 i k

def chargedWeight (prof : Profile) (i : ℕ) (k : Fin 4) : ℚ :=
  if i + 1 = 21 then max (prof.lossWeight i k) (prof.retainedCredit k)
  else prof.lossWeight i k

def capsAfter (prof : Profile) (ordinate mixed i : ℕ) (k : Fin 4) : ℚ :=
  if k = 1 then min (prof.history i k) (prof.initialCap k - ordinate : ℕ)
  else if k = 2 then min (prof.history i k) (prof.initialCap k - mixed : ℕ)
  else prof.history i k

def cellLoss (prof : Profile) (j b : ℕ) : ℕ :=
  ((Band.middle.fixedFee (b + 2) (min (j + 1) (b + 2)) : ℚ) +
    weightedBill 21 prof.chargedWeight (prof.capsAfter j b) + prof.seedLimit).ceil.toNat

def Pointwise (prof : Profile) : Prop :=
  ∀ j b : ℕ, j ≤ prof.initialCap 1 → b ≤ prof.initialCap 2 → j ≤ b →
    prof.cellLoss j b ≤ prof.lossCap

def retainedCharge (prof : Profile) (S : Finset (Ideal Ambient)) : ℕ :=
  ∑ k : Fin 4, prof.retainedCredit k * mass S k

def totalFee (prof : Profile) : ℕ :=
  prof.lossCap + prof.pointLimit.ceil.toNat + prof.initialSeedLimit +
    prof.initialCap 0 + prof.fixedLimit + contentLimit

structure Valid (prof : Profile) : Prop where
  initial_small : ∀ k : Fin 4, prof.initialCap k < K1.p
  moving_ode_guard : ∀ i : Fin 21, ODEGuard (prof.movingShape i).B (prof.movingShape i).J
  moving_seed_small : ∀ i : Fin 21, (prof.movingShape i).U < K1.p
  history_zero : ∀ k : Fin 4, prof.history 0 k = prof.initialMass k
  history_step_le : ∀ (i : Fin 20) (k : Fin 4),
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (prof.history i.val k)
      (HighCore82258_3.pairedCap (freeShape j) (prof.movingShape j) (reserve j) true k) ≤
      prof.history (i.val + 1) k
  rank_guard : prof.initialCap 2 + 2 < K1.p
  seed_limit_small : prof.seedLimit < (K1.p : ℚ)
  rate_spec : ∀ i : Fin 21,
    Band.middle.RateOK (prof.degreeRate i.val) (prof.heightRate i.val) ∧
    min prof.seedLimit (dotQ (prof.cutWeight 0 i.val) (prof.history i.val)) ≤ prof.degreeRate i.val
  pointwise : prof.Pointwise
  fee_bound : prof.totalFee ≤ prof.prefixCap
  deg_bound : prof.history 20 0 < (prof.degCap + 1 : ℚ)
  wid_bound : prof.history 20 1 < (prof.widCap + 1 : ℚ)

end Profile

/-! ### Exact-Rank & Arithmetic Certification Helpers for `Profile.Valid` -/

def dot4 (a b : Mass) : ℚ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

theorem dotQ_eq_dot4 (a b : Mass) : dotQ a b = dot4 a b := by
  unfold dotQ dot4; simp [Fin.sum_univ_four]

def sumN (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem finset_sum_range_eq_sumN (n : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.range n, f i = sumN f n := by
  induction n with
  | zero => simp [sumN]
  | succ m ih => rw [Finset.sum_range_succ, ih, sumN]

def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumNat f n + f n

theorem finset_sum_range_eq_sumNat (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f i = sumNat f n := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => rw [Finset.sum_range_succ, ih, sumNat]

theorem fixedLimit_eq_sumNat (prof : Profile) :
    prof.fixedLimit = sumNat (fun i =>
      if hi : i < 21 then
        Band.middle.fixedFee (freeShape ⟨i, hi⟩).B (freeShape ⟨i, hi⟩).J +
        Band.middle.fixedFee (prof.movingShape ⟨i, hi⟩).B (prof.movingShape ⟨i, hi⟩).J
      else 0) 21 := by
  unfold Profile.fixedLimit
  let g : ℕ → ℕ := fun i =>
    if hi : i < 21 then
      Band.middle.fixedFee (freeShape ⟨i, hi⟩).B (freeShape ⟨i, hi⟩).J +
      Band.middle.fixedFee (prof.movingShape ⟨i, hi⟩).B (prof.movingShape ⟨i, hi⟩).J
    else 0
  have h1 : ∑ i : Fin 21, (Band.middle.fixedFee (freeShape i).B (freeShape i).J +
      Band.middle.fixedFee (prof.movingShape i).B (prof.movingShape i).J) =
      ∑ i : Fin 21, g i.val :=
    Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range g 21, finset_sum_range_eq_sumNat]

theorem weightedBill_eq_of_table (n : ℕ) (v hist tab : ℕ → Mass)
    (htab : ∀ i ≤ n, ∀ k : Fin 4, running v i k = tab i k) :
    weightedBill n v hist = sumN (fun i => dot4 (fun k => tab (i + 1) k - tab i k) (hist i)) n := by
  unfold weightedBill
  rw [← finset_sum_range_eq_sumN]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < n := Finset.mem_range.mp hi
  rw [dotQ_eq_dot4]
  unfold dot4
  simp only [htab (i + 1) hlt, htab i hlt.le]

theorem running_eq_table (n : ℕ) (v tab : ℕ → Mass)
    (h0 : ∀ k : Fin 4, tab 0 k = 0)
    (hstep : ∀ i : Fin n, ∀ k : Fin 4,
      (tab i.val k ≤ v i.val k ∧ v i.val k = tab (i.val + 1) k) ∨
      (v i.val k ≤ tab i.val k ∧ tab i.val k = tab (i.val + 1) k)) :
    ∀ i ≤ n, ∀ k : Fin 4, running v i k = tab i k := by
  intro i hi
  induction i with
  | zero => intro k; exact (h0 k).symm
  | succ m ih =>
    intro k
    change max (running v m k) (v m k) = tab (m + 1) k
    rw [ih (Nat.le_of_succ_le hi) k]
    rcases hstep ⟨m, hi⟩ k with ⟨hab, heq⟩ | ⟨hba, heq⟩
    · rw [← heq]; exact max_eq_right hab
    · rw [← heq]; exact max_eq_left hba

theorem min_le_of_disj {a b c : ℚ} (h : a ≤ c ∨ b ≤ c) : min a b ≤ c := by
  rcases h with ha | hb
  · exact (min_le_left a b).trans ha
  · exact (min_le_right a b).trans hb

private theorem foldl_min_le_init (f : ℕ → ℚ) (xs : List ℕ) (a : ℚ) :
    xs.foldl (fun acc r => min acc (f r)) a ≤ a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x rest ih => exact (ih (min a (f x))).trans (min_le_left _ _)

private theorem foldl_min_le_mem (f : ℕ → ℚ) (xs : List ℕ) (a : ℚ) {x : ℕ} (hx : x ∈ xs) :
    xs.foldl (fun acc r => min acc (f r)) a ≤ f x := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact (foldl_min_le_init f rest (min a (f x))).trans (min_le_right _ _)
    · exact ih (min a (f y)) hrest

theorem pairedCap_le_witness (s t : Shape) (r : ℕ) (sq : Bool) (k : Fin 4)
    (w : ℕ) (hw : w < r + 1) :
    HighCore82258_3.pairedCap s t r sq k ≤
      HighCore82258_3.cornerBound s t (w + 1) (r + 1) sq k :=
  foldl_min_le_mem (fun x => HighCore82258_3.cornerBound s t (x + 1) (r + 1) sq k)
    (List.range (r + 1)) _ (List.mem_range.mpr hw)

/-- Fast critical-point height-rate check for `Band.middle.curveUnit`. -/
theorem height_from_critical_near (a H g0 : ℕ)
    (h1 : (1 - (a : ℚ) * (g0 : ℚ) / ((p + 1 : ℕ) : ℚ)) * Band.middle.curveUnit g0 ≤ (H : ℚ))
    (h2 : (1 - (a : ℚ) * ((g0 + 1 : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ)) * Band.middle.curveUnit (g0 + 1) ≤ (H : ℚ))
    (hR : 0 ≤ (2 : ℚ) * ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.middle.lambda))) * g0 +
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.middle.lambda))) +
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (Band.middle.mu - (1 + 2 * Band.middle.lambda)) - 2 * (1 + 2 * Band.middle.lambda)))
    (hL : (2 : ℚ) * ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.middle.lambda))) * g0 -
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.middle.lambda))) +
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (Band.middle.mu - (1 + 2 * Band.middle.lambda)) - 2 * (1 + 2 * Band.middle.lambda)) ≤ 0) :
    ∀ g : ℕ, 0 < g → g ≤ 80 →
      max 0 (1 - (a : ℚ) * (g : ℚ) / ((p + 1 : ℕ) : ℚ)) * Band.middle.curveUnit g ≤ (H : ℚ) := by
  intro g hg _
  have hcu : ∀ n : ℕ, Band.middle.curveUnit n =
      2 * (1 + 2 * Band.middle.lambda) * (n : ℚ) + (Band.middle.mu - (1 + 2 * Band.middle.lambda)) := by
    intro n
    have h0 : Band.middle.curveUnit 0 = Band.middle.mu - (1 + 2 * Band.middle.lambda) := by decide +kernel
    have h1' : Band.middle.curveUnit 1 = Band.middle.mu + (1 + 2 * Band.middle.lambda) := by decide +kernel
    have hlin : Band.middle.curveUnit n =
        (n : ℚ) * (Band.middle.curveUnit 1 - Band.middle.curveUnit 0) + Band.middle.curveUnit 0 := by
      change _root_.Lower6960.Prefix6969MiddleRates.curveUnit n =
        (n : ℚ) * (_root_.Lower6960.Prefix6969MiddleRates.curveUnit 1 -
          _root_.Lower6960.Prefix6969MiddleRates.curveUnit 0) +
        _root_.Lower6960.Prefix6969MiddleRates.curveUnit 0
      unfold _root_.Lower6960.Prefix6969MiddleRates.curveUnit
      push_cast; ring
    rw [hlin, h0, h1']; ring
  by_cases hneg : 1 - (a : ℚ) * (g : ℚ) / ((p + 1 : ℕ) : ℚ) ≤ 0
  · rw [max_eq_left hneg, zero_mul]; exact Nat.cast_nonneg H
  · push Not at hneg
    rw [max_eq_right hneg.le]
    set α : ℚ := (a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.middle.lambda))
    set β : ℚ := (a : ℚ) / ((p + 1 : ℕ) : ℚ) * (Band.middle.mu - (1 + 2 * Band.middle.lambda)) -
      2 * (1 + 2 * Band.middle.lambda)
    set γ : ℚ := (H : ℚ) - (Band.middle.mu - (1 + 2 * Band.middle.lambda))
    have hα : 0 ≤ α := by
      have hU1 : (0 : ℚ) ≤ 2 * (1 + 2 * Band.middle.lambda) := by decide +kernel
      have hD : (0 : ℚ) ≤ ((p + 1 : ℕ) : ℚ) := by positivity
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg a) hD) hU1
    have hq : ∀ n : ℕ, (H : ℚ) - (1 - (a : ℚ) * (n : ℚ) / ((p + 1 : ℕ) : ℚ)) * Band.middle.curveUnit n =
        α * (n : ℚ) ^ 2 + β * (n : ℚ) + γ := by
      intro n; rw [hcu n]; dsimp only [α, β, γ]; ring
    have hq0 : 0 ≤ α * (g0 : ℚ) ^ 2 + β * (g0 : ℚ) + γ := by rw [← hq g0]; linarith
    have hq1 : 0 ≤ α * ((g0 + 1 : ℕ) : ℚ) ^ 2 + β * ((g0 + 1 : ℕ) : ℚ) + γ := by rw [← hq (g0 + 1)]; linarith
    suffices hgoal : 0 ≤ α * (g : ℚ) ^ 2 + β * (g : ℚ) + γ by rw [← hq g] at hgoal; linarith
    by_cases hle : g ≤ g0
    · by_cases heq : g = g0
      · subst heq; exact hq0
      · have hd : (1 : ℚ) ≤ (g0 : ℚ) - (g : ℚ) := by
          have : g + 1 ≤ g0 := by omega
          have : (g : ℚ) + 1 ≤ (g0 : ℚ) := by exact_mod_cast this
          linarith
        set d : ℚ := (g0 : ℚ) - (g : ℚ)
        have hdecomp : α * (g : ℚ) ^ 2 + β * (g : ℚ) + γ =
            (α * (g0 : ℚ) ^ 2 + β * (g0 : ℚ) + γ) + d * (α * (d - 1) - (2 * α * g0 - α + β)) := by
          dsimp only [d]; ring
        rw [hdecomp]
        have hterm : 0 ≤ α * (d - 1) - (2 * α * g0 - α + β) := by nlinarith
        nlinarith
    · have hd : (0 : ℚ) ≤ (g : ℚ) - ((g0 + 1 : ℕ) : ℚ) := by
        have : g0 + 1 ≤ g := by omega
        have : ((g0 + 1 : ℕ) : ℚ) ≤ (g : ℚ) := by exact_mod_cast this
        linarith
      set d : ℚ := (g : ℚ) - ((g0 + 1 : ℕ) : ℚ)
      have hcast : ((g0 + 1 : ℕ) : ℚ) = (g0 : ℚ) + 1 := by push_cast; ring
      have hdecomp : α * (g : ℚ) ^ 2 + β * (g : ℚ) + γ =
          (α * ((g0 + 1 : ℕ) : ℚ) ^ 2 + β * ((g0 + 1 : ℕ) : ℚ) + γ) +
          d * (2 * α * g0 + α + β + α) + α * d ^ 2 := by
        dsimp only [d]; rw [hcast]; ring
      rw [hdecomp]
      nlinarith

/-- Exact-rank certificate bridge for `Profile.Pointwise` using a precomputed running table `tab`. -/
def tableTerms (prof : Profile) (tab : ℕ → Mass) (k : Fin 4) : List Term :=
  (List.range 21).map fun i => (prof.history i k, tab (i + 1) k - tab i k)

def tableFrame (prof : Profile) (tab : ℕ → Mass) : Frame :=
  ⟨Band.middle.lambda, Band.middle.mu, prof.initialCap 1, prof.initialCap 2,
   tableTerms prof tab 1, tableTerms prof tab 2⟩

def tableCommonLoss (prof : Profile) (tab : ℕ → Mass) : ℚ :=
  sumN (fun i => (tab (i + 1) 0 - tab i 0) * prof.history i 0 +
    (tab (i + 1) 3 - tab i 3) * prof.history i 3) 21

private theorem fixed_le_rank_near (j b : ℕ) (h : j ≤ b) :
    (Band.middle.fixedFee (b + 2) (min (j + 1) (b + 2)) : ℚ) ≤
      Koala6978.Band2429.ExactRank.rank Band.middle.lambda Band.middle.mu j b := by
  let B := b + 2
  let J := j + 1
  have hJB : J ≤ B := by dsimp [J, B]; omega
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hJ : 1 ≤ 2 * J := by dsimp [J]; omega
  let top := Band.middle.mu + 2 * Band.middle.lambda * (B - 1 : ℕ)
  let edge := Band.middle.lambda * (2 * J - 1 : ℕ)
  let q := mix B J top (min top edge)
  have a := Band.middle.lambda_nonneg
  have z := Band.middle.mu_nonneg
  have qp : 0 ≤ q := by
    have ht : 0 ≤ top := by unfold top; positivity
    have he : 0 ≤ edge := by unfold edge; positivity
    unfold q mix
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_min ht he)) (mul_nonneg (Nat.cast_nonneg _) ht)
  have qn : 0 ≤ q.ceil := by exact_mod_cast (qp.trans (Rat.le_ceil : q ≤ (q.ceil : ℚ)))
  have qc : (q.ceil.toNat : ℚ) = (q.ceil : ℚ) := by exact_mod_cast Int.toNat_of_nonneg qn
  have upper : (q.ceil : ℚ) ≤ q + 1 := (Rat.ceil_lt (x := q)).le
  have mm : q ≤ mix B J top edge := by
    unfold q mix
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right top edge) (Nat.cast_nonneg _)) le_rfl
  have gain : 0 ≤ Band.middle.lambda * ((B : ℚ) + (J : ℚ)) := by positivity
  change (Band.middle.fixedFee B (min J B) : ℚ) ≤ _
  rw [min_eq_left hJB, Band.middle.fixedFee_eq]
  change ((q.ceil.toNat + B ^ 2 : ℕ) : ℚ) ≤ _
  rw [Nat.cast_add, qc, Nat.cast_pow]
  unfold Koala6978.Band2429.ExactRank.rank at *
  unfold mix top edge at mm
  simp only [Nat.cast_sub hJB, Nat.cast_sub hB, Nat.cast_sub hJ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at mm
  simp only [B, J, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at *
  nlinarith only [upper, mm, gain]

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem round_le_nat {q : ℚ} {n : ℕ} (h : q ≤ n) : q.ceil.toNat ≤ n := by
  have rounded : q.ceil ≤ (n : ℤ) := Rat.ceil_le_iff.mpr (by exact_mod_cast h)
  simpa only [Int.toNat_natCast] using Int.toNat_le_toNat rounded

theorem pointwise_of_checked (prof : Profile) (tab : ℕ → Mass)
    (htab : ∀ i ≤ 21, ∀ k : Fin 4, running prof.chargedWeight i k = tab i k)
    (f : Frame) (first : Vertex) (rest : List Vertex) (limit : ℚ)
    (fit : tableFrame prof tab = f)
    (cert : Koala6978.Band2429.ExactRank.checked f limit first rest)
    (payLimit : limit + tableCommonLoss prof tab + prof.seedLimit ≤ prof.lossCap) :
    prof.Pointwise := by
  have nonneg_terms (k : Fin 4) : ∀ t ∈ tableTerms prof tab k, 0 ≤ t.2 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hlt : i < 21 := List.mem_range.mp hi
    dsimp only
    rw [← htab (i + 1) hlt, ← htab i hlt.le, running]
    exact sub_nonneg.mpr (le_max_left _ _)
  intro j b hj hb jb
  rw [← fit] at cert
  have h := Koala6978.Band2429.ExactRank.bound (f := tableFrame prof tab) (x := (j : ℚ)) (y := (b : ℚ))
    Band.middle.lambda_nonneg (nonneg_terms 1) (nonneg_terms 2)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) (Nat.cast_nonneg _) (Nat.cast_le.mpr hb) cert
  have hrank := fixed_le_rank_near j b jb
  have hcuts : weightedBill 21 prof.chargedWeight (prof.capsAfter j b) =
      tableCommonLoss prof tab +
      pay (tableFrame prof tab).capX j (tableFrame prof tab).xs +
      pay (tableFrame prof tab).capY b (tableFrame prof tab).ys := by
    rw [weightedBill_eq_of_table 21 prof.chargedWeight (prof.capsAfter j b) tab htab]
    rw [← finset_sum_range_eq_sumN]
    unfold tableCommonLoss tableFrame pay tableTerms
    rw [← finset_sum_range_eq_sumN, List.map_map, List.map_map, list_range_sum, list_range_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold dot4 Profile.capsAfter
    simp only [Fin.reduceEq, ite_false, ite_true, Nat.cast_sub hj, Nat.cast_sub hb, Function.comp_apply]
    ring
  unfold Profile.cellLoss
  apply round_le_nat
  rw [hcuts]
  change Koala6978.Band2429.ExactRank.rank Band.middle.lambda Band.middle.mu (j : ℚ) (b : ℚ) +
    pay (tableFrame prof tab).capX (j : ℚ) (tableFrame prof tab).xs +
    pay (tableFrame prof tab).capY (b : ℚ) (tableFrame prof tab).ys ≤ limit at h
  linarith only [payLimit, h, hrank]

/-! ### Helper Slots & 4 Constructors (Raw, Shrunk, Pencil, Neighbor) -/

/-- One helper slot `k : Fin 5` providing a `Prepared` object on an `FX`-submodule `V`
whose elements all have shape `s` and vanish to order `r + 1` at every `γ ∈ Γ`. -/
structure HelperSlot {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (P : Fin 21 → Jet) (s : Shape) (r : ℕ) where
  V : Submodule FX Jet
  out : Prepared P freeShape copies V s
  contact : ∀ γ ∈ Γ, ∀ H ∈ V,
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r + 1) H

theorem native_mono {J : Ideal Ambient} {r₁ r₂ : ℕ} {P : Jet}
    (hle : r₁ ≤ r₂) (h : Native J r₂ P) : Native J r₁ P :=
  fun w hw => h w (hw.trans_le hle)

/-- Slot constructor 2: shrunk helper `bankAt k U` for a known common prime `G`,
retaining `out.exception = G`. -/
theorem HelperSlot.ofShrunk {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5) (U : ℕ) (hU : U ≤ (helperBank k).shape.U) {G : Jet}
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hshr : Common (evaluated Crt (word M) (Helper5.bankAt k U).shape
        (helperCutoff k M.overhead.toNat)) G ∧
      (∃ H ∈ evaluated Crt (word M) (Helper5.bankAt k U).shape
        (helperCutoff k M.overhead.toNat), H ≠ 0) ∧
      (∀ Q₁ Q₂,
        Common (evaluated Crt (word M) (Helper5.bankAt k U).shape
          (helperCutoff k M.overhead.toNat)) Q₁ →
        Common (evaluated Crt (word M) (Helper5.bankAt k U).shape
          (helperCutoff k M.overhead.toNat)) Q₂ →
        IsRelPrime Q₁ Q₂ → False)) :
    ∃ sl : HelperSlot F P (Helper5.bankAt k U).shape (helperReserve k),
      sl.out.exception = G := by
  let s := (Helper5.bankAt k U).shape
  let V := evaluated Crt (word M) s (helperCutoff k M.overhead.toNat)
  obtain ⟨out, hout⟩ := Prefix6969KnownHelper.prepare_known P freeShape copies V s
    hshr.1 nz pcaps hshr.2.1 (fun _ hH => evaluated_shape Crt (word M) hH) hshr.2.2
  have hm : s.m = (helperBank k).shape.m := by fin_cases k <;> rfl
  refine ⟨⟨V, out, ?_⟩, hout⟩
  intro γ hγ H hH
  have hfit : helperCutoff k M.overhead.toNat + 2 * M.overhead.toNat * helperReserve k <
      s.m * 179662 := by
    rw [hm]
    exact helper_cutoff_fit k lo (hi.trans (by decide))
  exact contact_at_mark F Crt noPole residues hH hfit γ hγ

/-- Slot constructor 3: universal pencil annihilator (`out.exception = 1`, ZERO points stripped!)
combining `H_k` with ANY avoiding `Q ∈ evaluated Crt (word M) sQ cutQ` (`¬ G ∣ Q`) whose
reserve is at least `helperReserve k`. -/
theorem HelperSlot.ofPencil {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5) {G Q : Jet} {sQ : Shape} {cutQ rQ : ℕ}
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (known : Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) G)
    (hQmem : Q ∈ evaluated Crt (word M) sQ cutQ)
    (hQavoid : ¬ G ∣ Q)
    (hrQ : helperReserve k ≤ rQ)
    (hQfit : cutQ + 2 * M.overhead.toNat * rQ < sQ.m * 179662) :
    ∃ sl : HelperSlot F P (Koala6978.Band2429.Pencil.maxShape (helperBank k).shape sQ) (helperReserve k),
      sl.out.exception = 1 := by
  have hiAll : M.overhead.toNat ≤ 33911 := hi.trans (by decide)
  let V := evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)
  obtain ⟨out, hout⟩ := Koala6978.Band2429.Pencil.prepare_pencil P freeShape copies V
    (helperBank k).shape sQ known
    (fun _ _ c₁ c₂ cop => helper_not_two k Crt (word M) lo hiAll c₁.1 c₂.1 cop
      c₁.2.1 c₂.2.1 c₁.2.2.1 c₂.2.2.1 c₁.2.2.2 c₂.2.2.2)
    hQavoid nz pcaps
    (helper_nonzero k Crt (word M) lo hiAll)
    (fun _ hH => evaluated_shape Crt (word M) hH)
    (evaluated_shape Crt (word M) hQmem)
  refine ⟨⟨V ⊔ Submodule.span FX {Q}, out, ?_⟩, hout⟩
  intro γ hγ
  apply Koala6978.Band2429.Pencil.native_of_mem_sup
  · intro H hH
    exact contact_at_mark F Crt noPole residues hH (helper_cutoff_fit k lo hiAll) γ hγ
  · exact native_mono (Nat.add_le_add_right hrQ 1)
      (contact_at_mark F Crt noPole residues hQmem hQfit γ hγ)

/-! ### Parametric Multi-Helper `Rows` Structure -/

structure Rows (prof : Profile) {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  valid : prof.Valid
  source : Fin 21 → Jet
  slot : ∀ k : Fin 5, HelperSlot F source (prof.helperShape k) (helperReserve k)
  contact : ∀ i γ, γ ∈ Γ → (∀ k : Fin 5, jetAt (slot k).out.exception (M.label γ) (F.scalar γ) ≠ 0) →
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) ((slot (helperIdx i)).out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) ((slot (helperIdx i)).out.helper ^ copies i)
  fixedFree : ∀ i, FixedPart ((slot (helperIdx i)).out.free i) (freeShape i)
  fixedMoving : ∀ i, FixedPart ((slot (helperIdx i)).out.helper ^ copies i) (prof.movingShape i)

/-- Assemble `Rows prof F Crt` directly from `Koala6978.Band2429.Wide.rows`'s free banks `P` and
5 `HelperSlot`s! -/
def Rows.ofSlots (prof : Profile) (valid : prof.Valid)
    {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet)
    (hPcontact : ∀ i γ, γ ∈ Γ →
      Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) (P i))
    (slot : ∀ k : Fin 5, HelperSlot F P (prof.helperShape k) (helperReserve k)) :
    Rows prof F Crt where
  valid := valid
  source := P
  slot := slot
  contact := by
    intro i γ mem regular
    let k := helperIdx i
    refine (slot k).out.contacts i _ (RingHom.ker_isPrime _) ?_
      (reserve i + 1) (helperReserve k + 1) (copies_fit i) (hPcontact i γ mem)
      ((slot k).contact γ mem)
    intro van
    apply regular k
    simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp van
  fixedFree := fun i =>
    Classical.choice (K1_14_2_2_1.proof _ _ ((slot (helperIdx i)).out.free_ne i)
      ((slot (helperIdx i)).out.free_caps i))
  fixedMoving := fun i =>
    Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ (slot (helperIdx i)).out.helper_ne)
      ((slot (helperIdx i)).out.moving_caps i))

/-- Free-bank contact directly from `WideData.free_rows`. -/
theorem free_rows_with_contact {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ P : Fin 21 → Jet,
      (∀ i, P i ≠ 0) ∧
      (∀ i, RowCaps (P i) (freeShape i)) ∧
      (∀ i γ, γ ∈ Γ →
        Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) (P i)) := by
  have hi2580 : M.overhead.toNat ≤ 2580 := hi.trans (by decide)
  choose P inside nz using Koala6978.Band2429.Wide.free_rows Crt (word M) lo hi2580
  refine ⟨P, nz, fun i => evaluated_shape Crt (word M) (inside i), fun i γ mem => ?_⟩
  exact contact_at_mark F Crt noPole residues (inside i) (cutoff_fit lo hi2580 i) γ mem


/-- Slot constructor 1a: raw helper `H_k` when it has NO common prime (`exception = 1`). -/
theorem HelperSlot.ofRawUnit {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hno : ∀ Q : Jet, ¬ Common (evaluated Crt (word M) (helperBank k).shape
        (helperCutoff k M.overhead.toNat)) Q) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = 1 := by
  have hiAll : M.overhead.toNat ≤ 33911 := hi.trans (by decide)
  let V := evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)
  have havoid : ∀ i H, Irreducible H → H ∣ P i → 0 < H.natDegree → K1_14_2.UsesSeed H →
      ∃ R ∈ V, ¬ H ∣ R := by
    intro _ H irr _ pos seed
    by_contra! all
    exact hno H ⟨irr, pos, seed, all⟩
  obtain ⟨H, hmem, hne, hnoMove⟩ := HelperPrefix.one_helper P copies V
    (helper_nonzero k Crt (word M) lo hiAll) nz havoid
  let out : Prepared P freeShape copies V (helperBank k).shape :=
    ⟨1, Or.inl rfl, P, H, hmem, hne, nz, fun i => ⟨0, by simp⟩, pcaps,
     fun i => PrefixRows.power_caps hne (evaluated_shape Crt (word M) hmem) (copies i),
     hnoMove, fun i J _ _ r a fit hp hc => ⟨hp, DifferentialContact.native_power (hc H hmem) fit⟩⟩
  refine ⟨⟨V, out, fun γ hγ _ hH => contact_at_mark F Crt noPole residues hH
    (helper_cutoff_fit k lo hiAll) γ hγ⟩, rfl⟩

/-- Slot constructor 1b: raw helper `H_k` with a known common prime `G` (`out.exception = G`). -/
theorem HelperSlot.ofRawKnown {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5) {G : Jet}
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (known : Common (evaluated Crt (word M) (helperBank k).shape
        (helperCutoff k M.overhead.toNat)) G) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = G := by
  have hiAll : M.overhead.toNat ≤ 33911 := hi.trans (by decide)
  let V := evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)
  obtain ⟨out, hout⟩ := Prefix6969KnownHelper.prepare_known P freeShape copies V
    (helperBank k).shape known nz pcaps
    (helper_nonzero k Crt (word M) lo hiAll)
    (fun _ hH => evaluated_shape Crt (word M) hH)
    (fun _ _ c₁ c₂ cop => helper_not_two k Crt (word M) lo hiAll c₁.1 c₂.1 cop
      c₁.2.1 c₂.2.1 c₁.2.2.1 c₂.2.2.1 c₁.2.2.2 c₂.2.2.2)
  exact ⟨⟨V, out, fun γ hγ _ hH => contact_at_mark F Crt noPole residues hH
    (helper_cutoff_fit k lo hiAll) γ hγ⟩, hout⟩


/-- Slot constructor 4: neighbor kill (`H_k ← H_{k'}` with `helperReserve k ≤ helperReserve k'`),
when `Common V_k G` and `¬ Common V_{k'} G` (so `∃ Q ∈ V_{k'}, ¬ G ∣ Q`), producing `out.exception = 1`
with shape `maxShape (helperBank k).shape (helperBank k').shape`! -/
theorem HelperSlot.ofNeighbor {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k k' : Fin 5) (hr : helperReserve k ≤ helperReserve k') {G : Jet}
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (known : Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) G)
    (havoid : ∃ Q ∈ evaluated Crt (word M) (helperBank k').shape (helperCutoff k' M.overhead.toNat),
      ¬ G ∣ Q) :
    ∃ sl : HelperSlot F P (Koala6978.Band2429.Pencil.maxShape (helperBank k).shape (helperBank k').shape)
        (helperReserve k), sl.out.exception = 1 := by
  obtain ⟨Q, hQmem, hQav⟩ := havoid
  exact HelperSlot.ofPencil P nz pcaps k lo hi noPole residues known hQmem hQav hr
    (helper_cutoff_fit k' lo (hi.trans (by decide)))


def Rows.marks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) : Finset K :=
  Γ.filter (fun γ => ∀ k : Fin 5, jetAt ((R.slot k).out).exception (M.label γ) (F.scalar γ) ≠ 0)

def Rows.family {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) : Family M R.marks :=
  ⟨F.scalar, fun γ hγ => F.mark γ (mem_filter.mp hγ).1, F.distinct.mono (filter_subset _ _)⟩

theorem Rows.main_contact {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 21) (γ : K) (mem : γ ∈ R.marks) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i + 1) (((R.slot (helperIdx i)).out).free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i + 1) (((R.slot (helperIdx i)).out).helper ^ copies i) :=
  R.contact i γ (mem_filter.mp mem).1 (mem_filter.mp mem).2

theorem Rows.intro_tests {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 21) (j : Fin 2) (a : ℕ) (ha : a ≤ reserve i) (γ : K) (mem : γ ∈ R.marks) :
    jetAt (seedHasse j a (((R.slot (helperIdx i)).out).free i)) (M.label γ) (R.family.scalar γ) = 0 :=
  hasse_at_mark (R.main_contact i γ mem).1 j a ha (ha.trans_lt (reserve_small i))

def Rows.Passes {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 21) (J : Ideal Ambient) : Prop :=
  orderOn J (((R.slot (helperIdx i)).out).free i) (reserve i + 1) ∧
  orderOn J (((R.slot (helperIdx i)).out).helper ^ copies i) (reserve i + 1) ∧
  chainCompatible (((R.slot (helperIdx i)).out).free i) (((R.slot (helperIdx i)).out).helper ^ copies i) J

theorem Rows.failed_cut {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 21) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬ R.Passes i J) :
    ∃ C : Jet, (RowCaps C (freeShape i) ∨ RowCaps C (prof.movingShape i)) ∧ toJet C ∉ J ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  rcases PrefixStage.order_or_cut active dualJ (reserve_small i) (((R.slot (helperIdx i)).out).free_caps i)
    (((R.slot (helperIdx i)).out).moving_caps i) (pow_ne_zero _ ((R.slot (helperIdx i)).out).helper_ne)
    (R.valid.moving_ode_guard i).jpos with passes | ⟨C, cap, proper, zero⟩
  · exact (fail passes).elim
  · refine ⟨C, cap, proper, ?_⟩
    intro γ hγ on
    obtain ⟨free, moving⟩ := R.main_contact i γ hγ
    exact zero _ _ on free moving


private theorem intro_components (prof : Profile)
    (hmov0 : ODEGuard (prof.movingShape 0).B (prof.movingShape 0).J)
    {P Q : Jet} (hQ : Q ≠ 0) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q (prof.movingShape 0)) (later : Fin 21 → Jet)
    (rows : ∀ i, later i ≠ 0 ∧ RowCaps (later i) (freeShape i)) :
    ∀ (is : List (Fin 21)),
    ∀ (D : Finset Jet) (cap : Fin 3 → ℕ), IntroFactors P D → (∀ j, factorMass D j ≤ cap j) →
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      (∀ k old, mass S k ≤ prof.introAccount k is cap old + weightedDegree old D) ∧
      ∀ z R, (∀ i ∈ is, ∀ j a, a ≤ reserve i →
        jetAt (seedHasse j a (later i)) z R = 0) →
        jetAt Q z R = 0 → (∃ f ∈ D, jetAt f z R = 0) → ∃ I ∈ S, OnJet I z R := by
  classical
  intro is
  induction is with
  | nil =>
    intro D cap hD hcap
    let t := prof.movingShape 0
    have gt := hmov0
    obtain ⟨S, hG, hS, hC⟩ := collect D
      (fun f k => factorTariff t k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k)
      (fun f z R => jetAt f z R = 0 ∧ jetAt Q z R = 0)
      (terminal_piece hD hnc hQc gt.jb gt.small hQ)
    refine ⟨S, hG, ?_, ?_⟩
    · intro k old
      have hstep := tariff_step (Finset.empty_subset D) cap old t k hcap
      simp only [Finset.sdiff_empty, weightedDegree, factorMass, Finset.sum_empty,
        mul_zero, Finset.sum_const_zero, Nat.add_zero] at hstep
      have hsum := Nat.add_le_add hstep (ordinary_charge D cap hcap k)
      calc
        _ ≤ ∑ f ∈ D, (factorTariff t k f +
            ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) := hS k
        _ ≤ (weightedDegree old D + introJump cap old t k) +
            ordinaryBudget (cap 2) (cap 0) k := by
          rw [Finset.sum_add_distrib]
          exact hsum
        _ = _ := by
          simp only [Profile.introAccount]
          ac_rfl
    · intro z R _ hq ⟨f, hf, hz⟩
      exact hC f hf z R ⟨hz, hq⟩
  | cons i is ih =>
    intro D cap hD hcap
    let s := freeShape i
    let r := reserve i
    let T := D.filter fun f => ∀ j a, a ≤ r → f ∣ seedHasse j a (later i)
    have hT : T ⊆ D := Finset.filter_subset _ _
    have gt := free_ode_guard i
    obtain ⟨hrow, hc⟩ := rows i
    have hTcap (j : Fin 3) :
        factorMass T j ≤ min (cap j) (degreeVector s j / (r+1)) :=
      le_min ((factorMass_mono hT j).trans (hcap j))
        (retained_mass (hD.mono hT) hrow hc (free_seed_small i) r
          (fun f hf => (Finset.mem_filter.mp hf).2) j)
    obtain ⟨laterCover, hLaterGeom, hLaterCap, hLater⟩ :=
      ih T _ (hD.mono hT) hTcap
    obtain ⟨discard, hDiscardGeom, hDiscardCap, hDiscard⟩ :=
      collect (D \ T) (fun f k => factorTariff s k f)
        (fun f z R => jetAt f z R = 0 ∧
          ∀ j a, a ≤ r → jetAt (seedHasse j a (later i)) z R = 0) (by
        intro f hf
        obtain ⟨hfD, hfT⟩ := Finset.mem_sdiff.mp hf
        have hn : ¬ ∀ j a, a ≤ r → f ∣ seedHasse j a (later i) :=
          fun hall => hfT (Finset.mem_filter.mpr ⟨hfD, hall⟩)
        push Not at hn
        obtain ⟨j, a, ha, hd⟩ := hn
        have hirr := (hD.factors f hfD).1
        obtain ⟨S, hG, hF, hC⟩ := proper_cover (irreducible_cut hirr hd)
          (own_J_le_B hirr.ne_zero) gt.jb (own_caps f) (P1_7_4_1_2.proof s (later i) hc j a)
        exact ⟨S, hG, fun k => (hF k).trans_eq (residual_tariff f s gt.jb k),
          fun z R hr => hC z R hr.1 (hr.2 j a ha)⟩)
    refine ⟨discard ∪ laterCover, ?_, ?_, ?_⟩
    · intro I hI
      exact (Finset.mem_union.mp hI).elim (hDiscardGeom I) (hLaterGeom I)
    · intro k old
      let w := fun j => max (old j) (introWeight s k j)
      let newCap := fun j => min (cap j) (degreeVector s j / (r+1))
      have hstep := tariff_step hT cap old s k hcap
      calc
        _ ≤ mass discard k + mass laterCover k := sum_union_le (fun I => sectionDegree I k) _ _
        _ ≤ (∑ f ∈ D \ T, factorTariff s k f) +
            (prof.introAccount k is newCap w + weightedDegree w T) :=
          Nat.add_le_add (hDiscardCap k) (hLaterCap k w)
        _ = prof.introAccount k is newCap w +
            ((∑ f ∈ D \ T, factorTariff s k f) + weightedDegree w T) := by ac_rfl
        _ ≤ prof.introAccount k is newCap w + (weightedDegree old D + introJump cap old s k) :=
          Nat.add_le_add_left hstep _
        _ = _ := by
          change _ = (introJump cap old s k + prof.introAccount k is newCap w) + weightedDegree old D
          ac_rfl
    · intro z R hder hq ⟨f, hf, hz⟩
      by_cases h : f ∈ T
      · obtain ⟨I, hI, hMark⟩ := hLater z R
          (fun l hl => hder l (List.mem_cons_of_mem _ hl)) hq ⟨f, h, hz⟩
        exact ⟨I, Finset.mem_union_right _ hI, hMark⟩
      · obtain ⟨I, hI, hMark⟩ := hDiscard f (Finset.mem_sdiff.mpr ⟨hf, h⟩) z R
          ⟨hz, hder i (List.mem_cons_self ..)⟩
        exact ⟨I, Finset.mem_union_left _ hI, hMark⟩

def Rows.fixedMarksOf {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) (G : ODE) : Finset K :=
  R.marks.filter (fun γ=>fixedAt G (R.family.scalar γ)=0)

def Rows.fixedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) : Finset K :=
  (univ : Finset (Fin 21)).biUnion (fun i=>
    R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation)

theorem Rows.mem_fixed_free {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 21)
    (root : fixedAt (R.fixedFree i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mark,root⟩)⟩

theorem Rows.mem_fixed_moving {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 21)
    (root : fixedAt (R.fixedMoving i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨mark,root⟩)⟩

def Rows.Clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) (J : Ideal Ambient) : Prop :=
  ∀ i, ¬ fixedOn (R.fixedFree i).equation J ∧ ¬ fixedOn (R.fixedMoving i).equation J

private theorem Rows.fixed_of_not_clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {J : Ideal Ambient} {γ : K} (mark : γ∈R.marks) (on : OnMark R.family J γ)
    (bad : ¬R.Clean J) : γ∈R.fixedMarks := by
  by_contra absent
  apply bad
  intro i
  constructor
  · intro h
    apply absent (R.mem_fixed_free mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)
  · intro h
    apply absent (R.mem_fixed_moving mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)

private theorem Rows.sections {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) :
    ∃ S : Finset (Ideal Ambient),SectionGeometry S ∧ Fits S prof.initialCap ∧
      ∃ content : Seeds, content≠0 ∧ content.totalDegree≤(freeShape 0).U ∧
      ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨ ∃ J∈S,OnMark R.family J γ := by
  obtain ⟨a⟩ := strip (((R.slot (helperIdx 0)).out).free_ne 0) (((R.slot (helperIdx 0)).out).free_caps 0) (R.fixedFree 0)
  obtain ⟨A,hA,hcap,hroot⟩ := initial_factors a
  obtain ⟨S,geom,fit,cover⟩ := intro_components prof (R.valid.moving_ode_guard 0) (pow_ne_zero _ ((R.slot (helperIdx 0)).out).helper_ne)
    (((R.slot (helperIdx 0)).out).no_moving 0) (((R.slot (helperIdx 0)).out).moving_caps 0) (fun i => ((R.slot (helperIdx i)).out).free i)
    (fun i=>⟨((R.slot (helperIdx i)).out).free_ne i,((R.slot (helperIdx i)).out).free_caps i⟩) introIndices A _ hA hcap
  refine ⟨S,geom,?_,a.content,a.content_ne,a.content_le,?_⟩
  · intro k
    simpa only [Profile.initialCap,weightedDegree,zero_mul,Finset.sum_const_zero,Nat.add_zero] using fit k (fun _=>0)
  · intro γ hγ
    obtain ⟨p,q⟩ := R.main_contact 0 γ hγ
    rcases a.covers _ _ (zero_of_contact p) with hs | hf | hp
    · exact Or.inr (Or.inl hs)
    · exact Or.inl (R.mem_fixed_free hγ 0 hf)
    · exact Or.inr (Or.inr (cover _ _ (fun i _ j r hr=>R.intro_tests i j r hr γ hγ)
        (zero_of_contact q) (hroot _ _ hp)))

structure Initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) where
  seed : SeedCover
  seed_cap : seed.curve.totalDegree ≤ prof.initialCap 2
  seed_points : seed.points.card ≤ prof.initialCap 3
  ordinates : Finset FX
  ordinate_cap : ordinates.card ≤ prof.initialCap 0
  content : Seeds
  content_ne : content≠0
  content_cap : content.totalDegree≤(freeShape 0).U
  rankExit : Finset (Ideal Ambient)
  parents : Finset (Ideal Ambient)
  fits : Fits (rankExit∪parents) prof.initialCap
  disjoint : Disjoint rankExit parents
  rank_geom : ∀ J∈rankExit,Active J ∧ ¬dual J
  parent_geom : ∀ J∈parents,Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J
  covers : ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨
    seed.Covers (M.label γ) ∨ atX (R.family.scalar γ)∈ordinates ∨
      (∃ J∈rankExit,OnMark R.family J γ) ∨ ∃ J∈parents,OnMark R.family J γ

/-- Form the initial affine section cover, remove fixed-factor marks, and
split the remaining active parents at the actual rank-exit index zero. -/
theorem Rows.initial_cover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) :
    Nonempty (Initial R) := by
  obtain ⟨S,geom,fit,content,cn,cc,cover⟩ := R.sections
  let noSeeds := S.filter (fun J=>sectionDegree J 0=0)
  let constY := S.filter (fun J=>0<sectionDegree J 0 ∧
    ¬Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let active := S.filter (fun J=>0<sectionDegree J 0 ∧
    Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let rank := active.filter (fun J=>R.Clean J ∧ ¬dual J)
  let parents := active.filter (fun J=>R.Clean J ∧ dual J)
  have geomActive (J : Ideal Ambient) (mem : J∈active) : Active J ∧ J.height=2 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,height,finite⟩ := geom J hin
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt (R.valid.initial_small k))
    exact ⟨⟨prime,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
      ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
  have seed_exists (J : Ideal Ambient) (mem : J∈noSeeds) :
      ∃ C : SeedCover,C.curve.totalDegree≤sectionDegree J 2 ∧ C.points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → C.Covers z := by
    obtain ⟨hin,zero⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,_,finite⟩ := geom J hin
    exact seed_projection J prime dim finite zero
  let seedImage (J : Ideal Ambient) : SeedCover :=
    if mem : J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
  have seed_spec (J : Ideal Ambient) (mem : J∈noSeeds) :
      (seedImage J).curve.totalDegree≤sectionDegree J 2 ∧
        (seedImage J).points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → (seedImage J).Covers z := by
    simpa only [seedImage,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
  let onY (J : Ideal Ambient) :=
    (R.marks.filter (OnMark R.family J)).image fun γ=>atX (R.family.scalar γ)
  have ordinate_bound (J : Ideal Ambient) (mem : J∈constY) : (onY J).card≤sectionDegree J 0 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    apply le_trans (b:=1) _ seedPos
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hz
    exact ordinate_eq (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
  refine ⟨⟨joinCovers noSeeds seedImage,?_,?_,constY.biUnion onY,?_,content,cn,cc,
    rank,parents,?_,?_,?_,?_,?_⟩⟩
  · exact (joinCovers_degree _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 2).trans (fit 2)))
  · exact (joinCovers_points _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 3).trans (fit 3)))
  · exact card_biUnion_le.trans ((sum_le_sum ordinate_bound).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 0).trans (fit 0)))
  · apply K1_14_2_2.fits_mono _ fit
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2.2 (mem_filter.mp b).2.2
  · intro J mem
    exact ⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2.2⟩
  · intro J mem
    obtain ⟨hin,c,d⟩ := mem_filter.mp mem
    obtain ⟨act,ht⟩ := geomActive J hin
    exact ⟨act,d,ht,c⟩
  · intro γ hγ
    rcases cover γ hγ with fixed | seed | ⟨J,hin,on⟩
    · exact Or.inl fixed
    · exact Or.inr (Or.inl seed)
    · by_cases z : sectionDegree J 0=0
      · have mem : J∈noSeeds := mem_filter.mpr ⟨hin,z⟩
        exact Or.inr (Or.inr (Or.inl (joinCovers_covers mem ((seed_spec J mem).2.2 _ _ on))))
      · by_cases ord : Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
        · have mem : J∈active := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          by_cases clean : R.Clean J
          · by_cases d : dual J
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
          · exact Or.inl (R.fixed_of_not_clean hγ on clean)
        · have mem : J∈constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
            mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))))

theorem Initial.rank_ode {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    ∃ E : ODE, ODECaps E (mass ini.rankExit 2) (mass ini.rankExit 1) ∧
      ∀ γ∈R.marks,(∃ J∈ini.rankExit,OnMark R.family J γ) → fixedAt E (R.family.scalar γ)=0 := by
  obtain ⟨E,caps,roots⟩ := P1_7_4.rank_equation ini.rankExit ini.rank_geom le_rfl le_rfl
  refine ⟨E,caps,?_⟩
  rintro γ _ ⟨J,hJ,on⟩
  simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on (roots J hJ))


def Initial.kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) :=
  ini.parents.filter (fun J=>∀ i : Fin 21,0 < i.val → i.val≤n → R.Passes i J)

theorem Initial.kept_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    ini.kept 0=ini.parents := by
  ext J
  constructor
  · exact fun h=>(mem_filter.mp h).1
  · intro h
    apply mem_filter.mpr
    refine ⟨h,fun i pos zero=>?_⟩
    omega

theorem Initial.kept_anti {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    Antitone ini.kept := by
  intro m n le J mem
  obtain ⟨p,pass⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨p,fun i hi hm=>pass i hi (hm.trans le)⟩

theorem Initial.kept_geom {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {n : ℕ} {J : Ideal Ambient} (mem : J∈ini.kept n) :
    Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp mem).1

def Initial.final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    Finset (Ideal Ambient) :=
  (ini.kept 20).filter (TerminalPass Crt (word M))

def Initial.live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := if n<21 then ini.kept n else ini.final

def Initial.lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := ini.live n \ ini.live (n+1)

theorem Initial.live_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    ini.live 0=ini.parents := by
  rw [Initial.live,ite_eq_left (by decide : 0<21),ini.kept_zero]

theorem Initial.next_sub {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) : ini.live (i+1)⊆ini.live i := by
  by_cases hn : i+1<21
  · simp only [Initial.live,ite_eq_left hi,ite_eq_left hn]
    exact ini.kept_anti (Nat.le_succ _)
  · have eq : i=20 := by omega
    subst i
    exact filter_subset _ _

theorem Initial.stage_mass {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (i : Fin 21) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4) :
    massQ (ini.kept n) k≤pairedCap (freeShape i) (prof.movingShape i) (reserve i) true k := by
  have s := free_ode_guard i
  have t := R.valid.moving_ode_guard i
  apply P1_7_4_2.proof (freeShape i) (prof.movingShape i) (reserve i) true (((R.slot (helperIdx i)).out).free i)
    (((R.slot (helperIdx i)).out).helper^copies i) (reserve_pos hi) (reserve_small i) s.small t.small
    (free_seed_small i) (R.valid.moving_seed_small i) s.jb t.jb (((R.slot (helperIdx i)).out).free_ne i)
    (pow_ne_zero _ ((R.slot (helperIdx i)).out).helper_ne) (((R.slot (helperIdx i)).out).free_caps i) (((R.slot (helperIdx i)).out).moving_caps i)
    (((R.slot (helperIdx i)).out).no_moving i) (R.fixedFree i) (R.fixedMoving i)
  · intro _ J mem
    exact (ini.kept_geom mem).2.1
  · intro J mem
    have geom := ini.kept_geom mem
    have pass := (mem_filter.mp mem).2 i hi step
    have clean := geom.2.2.2 i
    exact ⟨geom.1,pass.2.2,clean.1,clean.2,pass.1,pass.2.1⟩

/-- Every failing parent has a marked cutter with the exact prof.stage envelope.
The terminal failure uses a row of the common full bank. -/
theorem Initial.marked_cutter {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i<21) (mem : J∈ini.lost i) :
    ∃ C : Jet,RowCaps C (prof.cutShape i) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  obtain ⟨prev,lost⟩ := mem_sdiff.mp mem
  rw [Initial.live,ite_eq_left hi] at prev
  by_cases hn : i+1<21
  · let j : Fin 21 := ⟨i+1,hn⟩
    have hf : ¬R.Passes j J := by
      intro p
      apply lost
      rw [Initial.live,ite_eq_left hn]
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp prev).1,?_⟩
      intro z hz ht
      by_cases same : z.val=i+1
      · exact (Fin.ext same : z=j) ▸ p
      · exact (mem_filter.mp prev).2 z hz (by omega)
    have geom := ini.kept_geom prev
    obtain ⟨C,cap,proper,zero⟩ := R.failed_cut j geom.1 geom.2.1 hf
    refine ⟨C,?_,proper,zero⟩
    rw [Profile.cutShape,dite_eq_left hn]
    exact envelope_caps (s:=prof.stage j) (free_ode_guard j).jb (R.valid.moving_ode_guard j).jb cap
  · have eq : i=20 := by omega
    subst i
    have hf : ¬ TerminalPass Crt (word M) J := fun p =>
      lost (mem_filter.mpr ⟨prev,p⟩)
    obtain ⟨s,C,sm,inside,cap,proper⟩ := terminal_failure Crt (word M) hf
    refine ⟨C,cap,proper,?_⟩
    intro γ hγ _
    apply zero_of_contact (r:=0)
    exact contact_at_mark R.family Crt noPole
      (fun δ hd=>residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<179662)) (by decide : 0<1)) γ hγ

theorem Initial.cutCover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} (hi : i<21) :
    ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (prof.cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
  have oneCut (J : Ideal Ambient) (mem : J∈ini.lost i) :
      ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (prof.cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    obtain ⟨P,cap,proper,zero⟩ := ini.marked_cutter noPole residues hi mem
    have prev := (mem_sdiff.mp mem).1
    rw [Initial.live,ite_eq_left hi] at prev
    let sub := R.marks.filter (OnMark R.family J)
    let G : Family M sub :=
      ⟨R.family.scalar,fun γ hγ=>R.family.mark γ (mem_filter.mp hγ).1,
        R.family.distinct.mono (filter_subset _ _)⟩
    obtain ⟨C,cost,cover⟩ := proper_cut G (prof.cutShape i) (prof.cutShape_fit i)
      (ini.kept_geom prev).1 cap proper
      (fun γ hγ=>zero γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
    exact ⟨C,cost,fun γ hγ on=>cover γ (mem_filter.mpr ⟨hγ,on⟩) on⟩
  let C (J : Ideal Ambient) : CutCover :=
    if mem : J∈ini.lost i then Classical.choose (oneCut J mem) else emptyCut
  have spec (J : Ideal Ambient) (mem : J∈ini.lost i) :
      (∀ fee,(C J).cost fee≤dot (weight (prof.cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈(C J).direct ∨ ∃ Q∈(C J).curves,OnMark R.family Q γ := by
    simpa only [C,dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
  refine ⟨joinCuts (ini.lost i) C,?_,?_⟩
  · intro fee
    exact (joinCuts_cost _ _ _).trans ((sum_le_sum fun J mem => (spec J mem).1 fee).trans_eq (sum_dot _ _))
  · rintro γ hγ ⟨J,mem,on⟩
    rcases (spec J mem).2 γ hγ on with point | ⟨Q,hQ,hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J,mem,point⟩)
    · exact Or.inr ⟨Q,mem_biUnion.mpr ⟨J,mem,hQ⟩,hmark⟩

theorem Initial.retained_or_lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {J : Ideal Ambient} (mem : J∈ini.parents) :
    J∈ini.final ∨ ∃ i<21,J∈ini.lost i := by
  by_cases h : ∃ i<21,J∈ini.lost i
  · exact Or.inr h
  · have alive : ∀ n≤21,J∈ini.live n := by
      intro n hn
      induction n with
      | zero => exact ini.live_zero.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
    exact Or.inl (by simpa [Initial.live] using alive 21 le_rfl)

theorem Initial.terminal_surfaces_with_origins {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S,∃ J∈ini.final,q.asIdeal=J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  let geom (J : ini.final) := ini.kept_geom (mem_filter.mp J.property).1
  let surface (J : ini.final) := surfaceOf J.val (geom J).1.prime
  let S := ini.final.attach.image surface
  refine ⟨S,?_,?_,?_⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩ := mem_image.mp hq
    have hJ := geom J
    exact ⟨parent_of_dual hJ.1 hJ.2.2.1 hJ.2.1,(mem_filter.mp J.property).2⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩:=mem_image.mp hq
    exact ⟨J.val,J.property,rfl⟩
  · rintro γ _ ⟨J,hJ,on⟩
    let q : ini.final := ⟨J,hJ⟩
    refine ⟨surface q,mem_image.mpr ⟨q,mem_attach _ _,rfl⟩,?_⟩
    intro P mem
    rw [←K1_14_2.eval_toJet]
    exact RingHom.mem_ker.mp (on mem)

theorem Initial.terminal_surfaces {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  obtain ⟨S,geom,_,marks⟩:=ini.terminal_surfaces_with_origins
  exact ⟨S,geom,marks⟩


theorem Initial.cap_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (n : ℕ) (k : Fin 4) : massQ (ini.kept n) k ≤ prof.initialMass k := by
  exact (Nat.cast_le (α:=ℚ)).mpr ((mass_mono
    ((filter_subset _ _).trans subset_union_right) k).trans (ini.fits k))

theorem Initial.cap_kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) (k : Fin 4) : massQ (ini.kept i) k≤prof.history i k := by
  induction i with
  | zero => rw [R.valid.history_zero]; exact ini.cap_initial _ _
  | succ i ih =>
    have hl : i<20 := by omega
    have hstep := R.valid.history_step_le ⟨i,hl⟩ k
    dsimp only at hstep
    exact (le_min ((massQ_mono (ini.kept_anti (Nat.le_succ i)) k).trans (ih (by omega)))
      (ini.stage_mass ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k)).trans hstep

theorem Initial.cap_live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) (k : Fin 4) : massQ (ini.live i) k≤prof.history i k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_kept hi k

theorem Initial.live_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) (k : Fin 4) : massQ (ini.live i) k ≤ prof.initialMass k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_initial _ k








theorem Initial.ordinary_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)).card ≤ prof.initialCap 0 := by
  apply (card_le_card_of_injOn (fun γ=>atX (R.family.scalar γ))
    (fun _ hγ=>(mem_filter.mp hγ).2) ?_).trans ini.ordinate_cap
  intro γ hγ δ hδ eq
  exact R.family.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1
    (K1_14_3.scalar_atX_injective eq)

theorem Initial.seed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))).card ≤ prof.initialSeedLimit := by
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))) (label_injective M).injOn ini.seed
    (ini.seed_cap.trans_lt (R.valid.initial_small 2)) (fun _ hγ=>(mem_filter.mp hγ).2)
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.seed_cap) ini.seed_points)

theorem Initial.content_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤contentLimit := by
  let C : K1_14_3.SeedCover := ⟨ini.content,ini.content_ne,∅⟩
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)) (label_injective M).injOn C
    (ini.content_cap.trans_lt (free_seed_small 0)) (fun _ hγ=>Or.inl (mem_filter.mp hγ).2)
  exact (by simpa only [C,card_empty,Nat.add_zero] using bound :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤(K1.p+1)*ini.content.totalDegree)
    |>.trans (Nat.mul_le_mul_left _ ini.content_cap)

theorem Rows.fixed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ Band.middle.last) :
    R.fixedMarks.card≤prof.fixedLimit := by
  calc
    _ ≤ ∑ i : Fin 21, (R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation).card :=
      card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
      (Band.middle.fixed_count R.family hi (free_ode_guard i) _ (R.fixedFree i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2))
      (Band.middle.fixed_count R.family hi (R.valid.moving_ode_guard i) _ (R.fixedMoving i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2)))

structure CutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) where
  cover : ℕ→CutCover
  cost : ∀ i<21,∀ fee,(cover i).cost fee ≤ dot (weight (prof.cutShape i) fee) (mass (ini.lost i))
  covers : ∀ i<21,∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) →
    γ∈(cover i).direct ∨ ∃ Q∈(cover i).curves,OnMark R.family Q γ

theorem Initial.cutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutBooks ini) := by
  have pick (i : ℕ) : ∃ C : CutCover,i<21 →
      (∀ fee,C.cost fee ≤ dot (weight (prof.cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    by_cases hi : i<21
    · obtain ⟨C,cap,cover⟩ := ini.cutCover noPole residues hi
      exact ⟨C,fun _=>⟨cap,cover⟩⟩
    · exact ⟨emptyCut,fun h=>(hi h).elim⟩
  choose C hC using pick
  exact ⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩

theorem CutBooks.costQ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) {i : ℕ} (hi : i<21) (fee : Fin 3) :
    ((C.cover i).cost fee : ℚ)≤dotQ (prof.cutWeight fee i) (massQ (ini.lost i)) := by
  have bound := (Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
  simpa only [Profile.cutWeight,dotQ,dot,massQ,Nat.cast_sum,Nat.cast_mul] using bound

theorem CutBooks.seed_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : (∑ i∈range 21,((C.cover i).cost 0 : ℚ))≤prof.seedLimit :=
  (sum_le_sum fun _ h=>C.costQ (mem_range.mp h) 0).trans
    (bill_bound 21 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.cap_live hi))

def CutBooks.pointMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K := (range 21).biUnion fun i=>(C.cover i).direct

theorem CutBooks.point_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : (C.pointMarks.card : ℚ) ≤ prof.pointLimit := by
  calc
    _ ≤ ∑ i∈range 21,((C.cover i).cost 2 : ℚ) := by
      exact_mod_cast (show C.pointMarks.card ≤ ∑ i∈range 21,(C.cover i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range 21,dotQ (prof.cutWeight 2 i) (massQ (ini.lost i)) :=
      sum_le_sum fun i h=>C.costQ (mem_range.mp h) 2
    _ ≤ _ := bill_bound 21 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.live_initial hi)



/-! ### Exact-Rank Pointwise Payment & Packet Assembly (`Band.middle`) -/

private theorem rank_mass_fit {prof : Profile} {u deleted} {M : Model u deleted} {Γ}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {R : Rows prof F Crt} (ini : Initial R) (k : Fin 4) :
    mass ini.rankExit k + mass ini.parents k ≤ prof.initialCap k := by
  have h : mass (ini.rankExit ∪ ini.parents) k = mass ini.rankExit k + mass ini.parents k :=
    Finset.sum_union ini.disjoint
  rw [← h]
  exact ini.fits k

def Initial.rankMarks {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    Finset K :=
  R.marks.filter (fun γ => ∃ J ∈ ini.rankExit, OnMark R.family J γ)

private theorem rank_fee_exact {prof : Profile} {u deleted} {M : Model u deleted} {Γ}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {R : Rows prof F Crt} (ini : Initial R) (hi : M.overhead.toNat ≤ Band.middle.last) :
    ini.rankMarks.card ≤
      Band.middle.fixedFee (mass ini.rankExit 2 + 2)
        (min (mass ini.rankExit 1 + 1) (mass ini.rankExit 2 + 2)) := by
  let b := mass ini.rankExit 2
  let j := mass ini.rankExit 1
  let B := b + 2
  let J := min (j + 1) B
  obtain ⟨E, caps, roots⟩ := ini.rank_ode
  have hble : b ≤ prof.initialCap 2 :=
    (mass_mono (subset_union_left : ini.rankExit ⊆ ini.rankExit ∪ ini.parents) 2).trans (ini.fits 2)
  have limit : ∀ jj ii, (E.coeff jj).coeff ii ≠ 0 → ii + jj ≤ B :=
    fun jj ii h => (caps.2.2 jj ii h).trans (by dsimp [B, b]; omega)
  have degree : E.natDegree ≤ B := by
    have head : E.coeff E.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
    have hn : (E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr head
    exact (Nat.le_add_left _ _).trans (limit _ _ hn)
  have ocaps : ODECaps E B J :=
    ⟨caps.1, le_min (caps.2.1.trans (by dsimp [j]; omega)) degree, limit⟩
  have guard : ODEGuard B J :=
    ⟨by dsimp [B]; omega, by dsimp [J, B]; omega, min_le_right _ _,
      (Nat.add_le_add_right hble 2).trans_lt R.valid.rank_guard⟩
  exact Band.middle.fixed_count R.family hi guard E ocaps (filter_subset _ _)
    (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)

private theorem cap_after_rank {prof : Profile} {u deleted} {M : Model u deleted} {Γ}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {R : Rows prof F Crt} (ini : Initial R) {i : ℕ} (hi : i < 21) (k : Fin 4) :
    massQ (ini.live i) k ≤ prof.capsAfter (mass ini.rankExit 1) (mass ini.rankExit 2) i k := by
  have subset : ini.live i ⊆ ini.parents := by
    rw [Initial.live, ite_eq_left hi]
    exact filter_subset _ _
  have main := ini.cap_live hi k
  have massCap : massQ (ini.live i) k ≤ (prof.initialCap k - mass ini.rankExit k : ℕ) := by
    have q := rank_mass_fit ini k
    have m := mass_mono subset k
    change (mass (ini.live i) k : ℚ) ≤ _
    exact_mod_cast (show mass (ini.live i) k ≤ prof.initialCap k - mass ini.rankExit k by omega)
  unfold Profile.capsAfter
  split
  · rename_i hk; subst k; exact le_min main massCap
  · split
    · rename_i hk; subst k; exact le_min main massCap
    · exact main

private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ) ≤ q) : a ≤ q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)

theorem CutBooks.curve_bin_count {prof : Profile} {u deleted} {M : Model u deleted} {Γ}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) (hiM : M.overhead.toNat ≤ Band.middle.last) {i : ℕ} (hi : i < 21) :
    ((curveMarks R.family (C.cover i)).card : ℚ) ≤
      dotQ (prof.lossWeight i) (massQ (ini.lost i)) + ((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ) ≤ prof.seedLimit :=
    (single_le_sum (fun j _ => Nat.cast_nonneg (α := ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ) ≤ dotQ (prof.cutWeight 0 i) (prof.history i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _ => Nat.cast_nonneg _)
      (fun k => (massQ_mono sdiff_subset k).trans (ini.cap_live hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt R.valid.seed_limit_small
  obtain ⟨ok, degree⟩ := R.valid.rate_spec ⟨i, hi⟩
  have count := Band.middle.curve_count R.family hiM ok (C.cover i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  calc
    _ ≤ (prof.degreeRate i : ℚ) * ((C.cover i).cost 0 : ℚ) +
          (prof.heightRate i : ℚ) * ((C.cover i).cost 1 : ℚ) + ((C.cover i).cost 0 : ℚ) := count
    _ ≤ (prof.degreeRate i : ℚ) * dotQ (prof.cutWeight 0 i) (massQ (ini.lost i)) +
          (prof.heightRate i : ℚ) * dotQ (prof.cutWeight 1 i) (massQ (ini.lost i)) +
          ((C.cover i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl

def CutBooks.lossMarks {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  ini.rankMarks ∪ (range 21).biUnion (fun i => curveMarks R.family (C.cover i))

private theorem retained_running (prof : Profile) (k : Fin 4) :
    (prof.retainedCredit k : ℚ) ≤ running prof.chargedWeight 21 k := by
  calc
    (prof.retainedCredit k : ℚ) ≤ prof.chargedWeight 20 k := by
      unfold Profile.chargedWeight
      rw [ite_eq_left (by decide : 20 + 1 = 21)]
      exact le_max_right _ _
    _ ≤ running prof.chargedWeight 21 k := by
      rw [show (21 : ℕ) = 20 + 1 by decide, running]
      exact le_max_right _ _

theorem CutBooks.loss_count {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.overhead.toNat ≤ Band.middle.last) :
    C.lossMarks.card + prof.retainedCharge ini.final ≤ prof.lossCap := by
  have size (k : Fin 4) : mass ini.rankExit k ≤ prof.initialCap k :=
    (mass_mono (subset_union_left : ini.rankExit ⊆ ini.rankExit ∪ ini.parents) k).trans (ini.fits k)
  have mix : mass ini.rankExit 1 ≤ mass ini.rankExit 2 :=
    _root_.Research6969.MixedSectionCredit.mass_le _ (fun I mem => (ini.rank_geom I mem).1)
  have hcell := R.valid.pointwise (mass ini.rankExit 1) (mass ini.rankExit 2) (size 1) (size 2) mix
  have rank := rank_fee_exact ini hi
  have cum : (C.lossMarks.card : ℚ) ≤ (ini.rankMarks.card : ℚ) +
      ∑ i ∈ range 21, ((curveMarks R.family (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ ini.rankMarks.card +
      ∑ i ∈ range 21, (curveMarks R.family (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have cuts : ∑ i ∈ range 21, ((curveMarks R.family (C.cover i)).card : ℚ) ≤
      ∑ i ∈ range 21, (dotQ (prof.chargedWeight i) (massQ (ini.lost i)) + ((C.cover i).cost 0 : ℚ)) :=
    sum_le_sum (fun i mem => by
      have raw := C.curve_bin_count hi (mem_range.mp mem)
      have mono : dotQ (prof.lossWeight i) (massQ (ini.lost i)) ≤
          dotQ (prof.chargedWeight i) (massQ (ini.lost i)) := by
        apply dotQ_mono_weight (P1_7_4.massQ_nonneg _)
        intro k
        unfold Profile.chargedWeight
        split
        · exact le_max_left _ _
        · exact le_rfl
      linarith only [raw, mono])
  rw [sum_add_distrib] at cuts
  have bill := bill_bound_with_final 21 prof.chargedWeight
    (prof.capsAfter (mass ini.rankExit 1) (mass ini.rankExit 2))
    ini.live ini.lost (fun _ hi' => ini.next_sub hi') (fun _ _ => subset_rfl)
    (fun _ hi' => cap_after_rank ini hi')
  have hfin : ini.live 21 = ini.final := by simp [Initial.live]
  rw [hfin] at bill
  have hret : (prof.retainedCharge ini.final : ℚ) ≤
      dotQ (running prof.chargedWeight 21) (massQ ini.final) := by
    unfold Profile.retainedCharge dotQ massQ
    push_cast
    exact Finset.sum_le_sum (fun k _ =>
      mul_le_mul_of_nonneg_right (retained_running prof k) (Nat.cast_nonneg _))
  have hseed := C.seed_bill
  have hrankQ : (ini.rankMarks.card : ℚ) ≤
      (Band.middle.fixedFee (mass ini.rankExit 2 + 2)
        (min (mass ini.rankExit 1 + 1) (mass ini.rankExit 2 + 2)) : ℚ) := by
    exact_mod_cast rank
  have hcard : C.lossMarks.card + prof.retainedCharge ini.final ≤
      prof.cellLoss (mass ini.rankExit 1) (mass ini.rankExit 2) := by
    apply card_round
    push_cast
    linarith only [cum, cuts, bill, hret, hseed, hrankQ]
  exact hcard.trans hcell

def Initial.seedMarks {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    Finset K :=
  R.marks.filter (fun γ => ini.seed.Covers (M.label γ))

def Initial.ordinateMarks {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    Finset K :=
  R.marks.filter (fun γ => atX (R.family.scalar γ) ∈ ini.ordinates)

def Initial.contentMarks {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    Finset K :=
  R.marks.filter (fun γ => graphEval (M.label γ) ini.content = 0)

def CutBooks.paid {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  (C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks) ∪
    (R.fixedMarks ∪ ini.contentMarks)

theorem CutBooks.paid_count {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.overhead.toNat ≤ Band.middle.last) :
    C.paid.card + prof.retainedCharge ini.final ≤ prof.prefixCap := by
  have combined := card_union_le
    ((C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks))
    (R.fixedMarks ∪ ini.contentMarks)
  have left := card_union_le (C.lossMarks ∪ C.pointMarks) (ini.seedMarks ∪ ini.ordinateMarks)
  have cuts := card_union_le C.lossMarks C.pointMarks
  have low := card_union_le ini.seedMarks ini.ordinateMarks
  have fixed := card_union_le R.fixedMarks ini.contentMarks
  have loss := C.loss_count hi
  have points := card_round C.point_bill
  have seeds : ini.seedMarks.card ≤ prof.initialSeedLimit := ini.seed_count
  have ordinates : ini.ordinateMarks.card ≤ prof.initialCap 0 := ini.ordinary_count
  have content : ini.contentMarks.card ≤ contentLimit := ini.content_count
  have fixedCard := R.fixed_count hi
  have hfee := R.valid.fee_bound
  unfold Profile.totalFee CutBooks.paid at *
  omega

theorem Rows.main_prefix {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (hi : M.overhead.toNat ≤ Band.middle.last) (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      C.paid.card + prof.retainedCharge ini.final ≤ prof.prefixCap ∧
      (∀ k, massQ ini.final k ≤ prof.history 20 k) ∧
      (∀ q ∈ S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q ∈ S, ∃ J ∈ ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ ∈ R.marks, γ ∈ C.paid ∨ ∃ q ∈ S, OnSurface F q γ := by
  obtain ⟨ini⟩ := R.initial_cover
  obtain ⟨C⟩ := ini.cutBooks noPole residues
  obtain ⟨S, geom, origin, surface⟩ := ini.terminal_surfaces_with_origins
  refine ⟨ini, C, S, C.paid_count hi, ?_, geom, origin, ?_⟩
  · intro k
    exact (massQ_mono (filter_subset _ _) k).trans (ini.cap_kept (by decide) k)
  · intro γ hγ
    rcases ini.covers γ hγ with fixed | content | seed | ord | rank | ⟨J, mem, on⟩
    · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
    · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ, content⟩)))
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ, seed⟩))))
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ, ord⟩))))
    · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨hγ, rank⟩)))))
    · rcases ini.retained_or_lost mem with final | ⟨i, hi', lost⟩
      · exact Or.inr (surface γ hγ ⟨J, final, on⟩)
      · rcases C.covers i hi' γ hγ ⟨J, lost, on⟩ with point | ⟨Q, hQ, hmark⟩
        · have mark : γ ∈ C.pointMarks := mem_biUnion.mpr ⟨i, mem_range.mpr hi', point⟩
          exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ mark)))
        · have mark : γ ∈ (range 21).biUnion (fun i => curveMarks R.family (C.cover i)) :=
            mem_biUnion.mpr ⟨i, mem_range.mpr hi', mem_curveMarks (F := R.family) hγ hQ hmark⟩
          exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))

/-- Combine `R.main_prefix` with ANY cardinality bound `zeroCap` on the union of the 5 helper
zero-loci `Γ \ R.marks` directly into a `Prefix6969Early.Packet`. -/
theorem packet_of_profile {prof : Profile} {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ Band.middle.last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (zeroCap : ℕ)
    (hZero : (Γ.filter (fun γ => ∃ k : Fin 5,
      jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)).card ≤ zeroCap) :
    Nonempty (Prefix6969Early.Packet F Crt (prof.prefixCap + zeroCap)
      (prof.retainedCredit 0) (prof.retainedCredit 1 + prof.retainedCredit 2)
      prof.degCap prof.widCap) := by
  obtain ⟨J, C, A, count, ms, mg, mo, covered⟩ := R.main_prefix hi noPole residues
  let T := Γ.filter (fun γ => ∃ k : Fin 5,
    jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)
  have ma (P) (mem : P ∈ J.final) : Active P := (J.kept_geom (mem_filter.mp mem).1).1
  obtain ⟨f, project⟩ := JointProjection.exists_product A (fun q h => (mg q h).1)
  have measures := JointProjection.measures project J.final ma mo
  have credit := JointProjection.credit project J.final ma mo prof.retainedCredit
    (e := f.natDegree) (v := K1_14_4.seedDegree f) le_rfl le_rfl
  change prof.retainedCredit 0 * f.natDegree +
    (prof.retainedCredit 1 + prof.retainedCredit 2) * K1_14_4.seedDegree f ≤
      prof.retainedCharge J.final at credit
  have md : mass J.final 0 ≤ prof.degCap := by
    have hq : (mass J.final 0 : ℚ) < ((prof.degCap + 1 : ℕ) : ℚ) := by
      have := (ms 0).trans_lt R.valid.deg_bound
      push_cast; exact this
    have hn : mass J.final 0 < prof.degCap + 1 := by exact_mod_cast hq
    omega
  have mv : mass J.final 1 ≤ prof.widCap := by
    have hq : (mass J.final 1 : ℚ) < ((prof.widCap + 1 : ℕ) : ℚ) := by
      have := (ms 1).trans_lt R.valid.wid_bound
      push_cast; exact this
    have hn : mass J.final 1 < prof.widCap + 1 := by exact_mod_cast hq
    omega
  refine ⟨⟨C.paid ∪ T, A, f, project, fun q h => (mg q h).1, fun q h => (mg q h).2,
    measures.1.trans md, measures.2.trans mv, ?_, ?_⟩⟩
  · have union := card_union_le C.paid T
    have hT : T.card ≤ zeroCap := hZero
    change (C.paid ∪ T).card + prof.retainedCredit 0 * f.natDegree +
      (prof.retainedCredit 1 + prof.retainedCredit 2) * K1_14_4.seedDegree f ≤
        prof.prefixCap + zeroCap
    omega
  · intro γ mem
    by_cases hall : ∀ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) ≠ 0
    · rcases covered γ (mem_filter.mpr ⟨mem, hall⟩) with paid | surface
      · exact Or.inl (mem_union_left _ paid)
      · exact Or.inr surface
    · push Not at hall
      exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem, hall⟩))

/-- General packet repricing (supports both increasing AND decreasing credit rates safely!). -/
theorem reprice_packet {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {fee ord seed e v fee' ord' seed' e' v' : ℕ}
    (P : Prefix6969Early.Packet F Crt fee ord seed e v)
    (he : e ≤ e') (hv : v ≤ v')
    (hbill : fee + (ord' - ord) * e + (seed' - seed) * v ≤ fee') :
    Nonempty (Prefix6969Early.Packet F Crt fee' ord' seed' e' v') := by
  have h1 : ord' * P.projected.natDegree ≤ ord * P.projected.natDegree + (ord' - ord) * e := by
    have hm := Nat.mul_le_mul_left (ord' - ord) P.degree_cap
    by_cases h : ord ≤ ord'
    · have h3 : ord' * P.projected.natDegree =
          ord * P.projected.natDegree + (ord' - ord) * P.projected.natDegree := by
        rw [← Nat.add_mul, Nat.add_sub_of_le h]
      omega
    · have h0 : ord' - ord = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      have hm2 := Nat.mul_le_mul_right P.projected.natDegree (le_of_not_ge h)
      omega
  have h2 : seed' * K1_14_4.seedDegree P.projected ≤
      seed * K1_14_4.seedDegree P.projected + (seed' - seed) * v := by
    have hm := Nat.mul_le_mul_left (seed' - seed) P.seed_cap
    by_cases h : seed ≤ seed'
    · have h4 : seed' * K1_14_4.seedDegree P.projected =
          seed * K1_14_4.seedDegree P.projected + (seed' - seed) * K1_14_4.seedDegree P.projected := by
        rw [← Nat.add_mul, Nat.add_sub_of_le h]
      omega
    · have h0 : seed' - seed = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      have hm2 := Nat.mul_le_mul_right (K1_14_4.seedDegree P.projected) (le_of_not_ge h)
      omega
  exact ⟨⟨P.paid, P.parents, P.projected, P.project, P.geo, P.terminal,
    P.degree_cap.trans he, P.seed_cap.trans hv, by have := P.bill; omega, P.cover⟩⟩


end
end Koala6978.Band2429.WideShrink

end

-- merged module: Band2429_WideProfile
section
set_option autoImplicit true
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6978.Band2429.WideProfile
noncomputable section

open _root_.Lower6960 _root_.Research6969
open Koala6978.Band2429.WideShrink
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open P1_7_4 (Mass)

section Prof_p0_raw
def p0_raw : Profile where
  helperShape := ![⟨310, 430, 95, 5523⟩, ⟨365, 506, 113, 6721⟩, ⟨483, 670, 149, 8918⟩, ⟨901, 1250, 280, 16868⟩, ⟨2100, 2928, 662, 40650⟩]
  historyTable := [
    ![13260, 147784, 690075, 3502776],
    ![8382, 105562, 516096, 2580864],
    ![4007, 51191, 516096, 2580864],
    ![3277, 41306, 330345, 1785582],
    ![2261, 28359, 209088, 1084095],
    ![1307, 16588, 145546, 792989],
    ![1307, 16588, 145546, 792989],
    ![1240, 16588, 142100, 792989],
    ![728, 10311, 100421, 585838],
    ![435, 9190, 92193, 585838],
    ![435, 7033, 65803, 307392],
    ![435, 7033, 65803, 307392],
    ![435, 6236, 54392, 261465],
    ![351, 6236, 54392, 261465],
    ![260, 6236, 54392, 261465],
    ![260, 4816, 45066, 203089],
    ![260, 4816, 45066, 203089],
    ![260, 4816, 45066, 203089],
    ![260, 4541, 41753, 203089],
    ![260, 4541, 41753, 203089],
    ![260, 4541, (152371611 / 3721 : ℚ), (709322175 / 4096 : ℚ)]
  ]
  degreeRates := [225178047, 156140136, 139303241, 99966117, 66092749, 83969056, 83969056, 76794680, 50399454, 42065920, 65168860, 65168860, 57232520, 71753562, 60707280, 86702720, 102631496, 102631496, 122887740, 145498176, 189780037]
  heightRates := [1657349, 2472354, 2793763, 3968222, 6097278, 4760862, 4760862, 5223239, 8057345, 9692378, 6185922, 6185922, 7074418, 5603885, 6657937, 4598040, 3855384, 3855384, 3192548, 2657524, 1999865]
  retainedCredit := ![100739039240340, 1684805980808, 288959377536, 5363480640]
  lossCap := 134516695288118526
  prefixCap := 136036767324552597
  degCap := 260
  widCap := 4541

private def p0_raw_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6721, 393, 113, 0],
  ![6721, 393, 113, 0],
  ![8918, 521, 149, 0],
  ![8918, 521, 149, 0],
  ![8918, 521, 149, 0],
  ![17836, 1042, 298, 0],
  ![17836, 1042, 298, 0],
  ![17836, 1042, 298, 0],
  ![17836, 1042, 298, 0],
  ![17836, 1042, 298, 0],
  ![33736, 1940, 560, 0],
  ![33736, 1940, 560, 0],
  ![33736, 1940, 560, 0],
  ![61582, 2266, 662, 0],
  ![61582, 2266, 662, 0],
  ![67472, 3880, 1120, 0],
  ![81300, 4532, 1324, 0],
  ![81300, 4532, 1324, 0],
  ![101208, 5820, 1680, 0],
  ![121950, 6798, 1986, 0],
  ![530820, 6798, 1986, 0]
]
private def p0_raw_seedTab (i : ℕ) : Mass := p0_raw_seedTabList.getD i (fun _ => 0)
private theorem p0_raw_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 0) i k = p0_raw_seedTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 0) p0_raw_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_seedLimit_eq : p0_raw.seedLimit = 549604264 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 0) p0_raw.history p0_raw_seedTab p0_raw_seedRun]
  decide +kernel

private def p0_raw_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6721, 506],
  ![0, 0, 6721, 506],
  ![0, 0, 8918, 670],
  ![0, 0, 8918, 670],
  ![0, 0, 8918, 670],
  ![0, 0, 17836, 1340],
  ![0, 0, 17836, 1340],
  ![0, 0, 17836, 1340],
  ![0, 0, 17836, 1340],
  ![0, 0, 17836, 1340],
  ![0, 0, 33736, 2500],
  ![0, 0, 33736, 2500],
  ![0, 0, 33736, 2500],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 2928],
  ![0, 0, 67472, 5000],
  ![0, 0, 81300, 5856],
  ![0, 0, 81300, 5856],
  ![0, 0, 101208, 7500],
  ![0, 0, 121950, 8784],
  ![0, 0, 530820, 8784]
]
private def p0_raw_pointTab (i : ℕ) : Mass := p0_raw_pointTabList.getD i (fun _ => 0)
private theorem p0_raw_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 2) i k = p0_raw_pointTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 2) p0_raw_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_pointLimit_eq : p0_raw.pointLimit = 397073995884 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 2) (fun _ => p0_raw.initialMass) p0_raw_pointTab p0_raw_pointRun]
  decide +kernel

private def p0_raw_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1513421653887, 99634015100, 25445119311, 187280437],
  ![1513421653887, 99634015100, 25445119311, 279376002],
  ![1513421653887, 99634015100, 25445119311, 416270687],
  ![1513421653887, 99634015100, 25445119311, 591265078],
  ![1513421653887, 99634015100, 25445119311, 908494422],
  ![1513421653887, 172410490984, 25445119311, 1418736876],
  ![1513421653887, 172410490984, 25445119311, 1418736876],
  ![1513421653887, 172410490984, 25445119311, 1462506920],
  ![1513421653887, 184798765840, 25445119311, 2256056600],
  ![1513421653887, 204294974504, 25445119311, 2713865840],
  ![2198536660960, 335115852992, 36494561600, 3464116320],
  ![2198536660960, 335115852992, 36494561600, 3464116320],
  ![2198536660960, 349693654448, 36494561600, 3961674080],
  ![4418727855084, 507692017562, 47500858044, 3961674080],
  ![4418727855084, 507692017562, 47500858044, 4407554294],
  ![5850005923840, 646645508480, 97107046400, 5149804800],
  ![8343940624800, 778568659072, 135884100704, 5149804800],
  ![8343940624800, 778568659072, 135884100704, 5149804800],
  ![12437222389920, 1038318044784, 206451403200, 5363480640],
  ![17743502563200, 1313181652248, 288959377536, 5363480640],
  ![100739039240340, 1684805980808, 288959377536, 5363480640]
]
private def p0_raw_chTab (i : ℕ) : Mass := p0_raw_chTabList.getD i (fun _ => 0)
private theorem p0_raw_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p0_raw.chargedWeight i k = p0_raw_chTab i k :=
  running_eq_table 21 p0_raw.chargedWeight p0_raw_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p0_raw_frame : Koala6978.Band2429.ExactRank.Frame :=
  ⟨Band.middle.lambda, Band.middle.mu, 147784, 690075, [(147784, 99634015100), (105562, 0), (51191, 0), (41306, 0), (28359, 0), (16588, 72776475884), (16588, 0), (16588, 0), (10311, 12388274856), (9190, 19496208664), (7033, 130820878488), (7033, 0), (6236, 14577801456), (6236, 157998363114), (6236, 0), (4816, 138953490918), (4816, 131923150592), (4816, 0), (4541, 259749385712), (4541, 274863607464), (4541, 371624328560)], [(690075, 25445119311), (516096, 0), (516096, 0), (330345, 0), (209088, 0), (145546, 0), (145546, 0), (142100, 0), (100421, 0), (92193, 0), (65803, 11049442289), (65803, 0), (54392, 0), (54392, 11006296444), (54392, 0), (45066, 49606188356), (45066, 38777054304), (45066, 0), (41753, 70567302496), (41753, 82507974336), ((152371611 / 3721 : ℚ), 0)]⟩
private def p0_raw_v0 : Koala6978.Band2429.ExactRank.Vertex := ⟨0, 0, (536172370037026 / 686578333 : ℚ)⟩
private def p0_raw_rest : List Koala6978.Band2429.ExactRank.Vertex := [
  ⟨173979, (12438189321766241035 / 268085224275968 : ℚ), 99634015100⟩,
  ⟨359730, 137473, (119168171556177676578 / 686578333 : ℚ)⟩,
  ⟨480987, 140751, (182425024905886533922 / 686578333 : ℚ)⟩,
  ⟨544529, 140751, (216494367547773651234 / 686578333 : ℚ)⟩,
  ⟨547975, 140751, (31191715844783374670 / 98082619 : ℚ)⟩,
  ⟨589654, 141548, (240261731191183870242 / 686578333 : ℚ)⟩,
  ⟨597882, 141548, (244673341641869199650 / 686578333 : ℚ)⟩,
  ⟨624272, 141548, (258822879779154790690 / 686578333 : ℚ)⟩,
  ⟨635683, 141548, (264941120767580932386 / 686578333 : ℚ)⟩,
  ⟨645009, 141548, (269941446370776287522 / 686578333 : ℚ)⟩,
  ⟨648322, 141548, (271717779066828851490 / 686578333 : ℚ)⟩,
  ⟨(2415397464 / 3721 : ℚ), 141548, (1012665703642764459654962 / 2554757977093 : ℚ)⟩,
  ⟨690075, 141548, (294104503805217835298 / 686578333 : ℚ)⟩
]
private theorem p0_raw_pointwise : p0_raw.Pointwise :=
  pointwise_of_checked p0_raw p0_raw_chTab p0_raw_chRun p0_raw_frame p0_raw_v0 p0_raw_rest 84577374980634018
    (by decide +kernel) (by decide +kernel) (by rw [p0_raw_seedLimit_eq]; decide +kernel)

private theorem p0_raw_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p0_raw.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p0_raw.movingShape j) (WideData.reserve j) true k) ≤
      p0_raw.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 42 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 61 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

private theorem p0_raw_rate_spec (i : Fin 21) :
    Band.middle.RateOK (p0_raw.degreeRate i.val) (p0_raw.heightRate i.val) ∧
    min p0_raw.seedLimit (P1_7_4.dotQ (p0_raw.cutWeight 0 i.val) (p0_raw.history i.val)) ≤ p0_raw.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p0_raw.degreeRate i.val : ℚ) ∧
      min p0_raw.seedLimit (P1_7_4.dotQ (p0_raw.cutWeight 0 i.val) (p0_raw.history i.val)) ≤ (p0_raw.degreeRate i.val : ℚ) := by
    rw [p0_raw_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p0_raw.degreeRate 0) (p0_raw.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 1) (p0_raw.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 2) (p0_raw.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 3) (p0_raw.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 4) (p0_raw.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 5) (p0_raw.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 6) (p0_raw.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 7) (p0_raw.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 8) (p0_raw.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 9) (p0_raw.heightRate 9) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 10) (p0_raw.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 11) (p0_raw.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 12) (p0_raw.heightRate 12) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 13) (p0_raw.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 14) (p0_raw.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 15) (p0_raw.heightRate 15) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 16) (p0_raw.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 17) (p0_raw.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 18) (p0_raw.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 19) (p0_raw.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 20) (p0_raw.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p0_raw_valid : p0_raw.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p0_raw_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p0_raw_seedLimit_eq]; decide +kernel
  rate_spec := p0_raw_rate_spec
  pointwise := p0_raw_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p0_raw_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p0_raw

section Prof_p1_t234
def p1_t234 : Profile where
  helperShape := ![⟨310, 430, 95, 5523⟩, ⟨365, 506, 113, 6721⟩, ⟨483, 670, 149, 7928⟩, ⟨901, 1250, 280, 14953⟩, ⟨2100, 2928, 662, 35866⟩]
  historyTable := [
    ![13260, 147784, 690075, 3502776],
    ![8382, 105562, 516096, 2580864],
    ![4007, 51191, 516096, 2580864],
    ![3277, 38584, 308565, 1587362],
    ![2261, 26497, 209088, 963748],
    ![1307, 15497, 136003, 704958],
    ![1307, 15497, 136003, 704958],
    ![1240, 15497, 133345, 704958],
    ![728, 9681, 96884, 572252],
    ![435, 8817, 92193, 572252],
    ![435, 6568, 61142, 296085],
    ![435, 6568, 61142, 296085],
    ![435, 5818, 51945, 248632],
    ![351, 5818, 51945, 248632],
    ![260, 5818, 51945, 248632],
    ![260, 4454, 41660, 188036],
    ![260, 4454, 41660, 188036],
    ![260, 4454, 41660, 188036],
    ![260, 4259, 40135, 188036],
    ![260, 4259, 40135, 188036],
    ![260, (126581982 / 29929 : ℚ), (154579304 / 3969 : ℚ), (2503375068 / 15625 : ℚ)]
  ]
  degreeRates := [225178047, 156140136, 135336311, 92058505, 62884257, 77400560, 77400560, 70910410, 47403874, 40871085, 59990550, 59990550, 54962540, 69186460, 56896338, 79491840, 93993688, 93993688, 115540860, 136636272, 186954576]
  heightRates := [1657349, 2472354, 2881004, 4324757, 6420809, 5181267, 5181267, 5671102, 8580343, 9982737, 6740689, 6740689, 7372244, 5816059, 7117731, 5036393, 4226872, 4226872, 3398554, 2852415, 2034041]
  retainedCredit := ![99239228032320, 1693668471204, 271359636192, 5709570720]
  lossCap := 132670994370136532
  prefixCap := 134191066406570603
  degCap := 260
  widCap := 4229

private def p1_t234_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6721, 393, 113, 0],
  ![6721, 393, 113, 0],
  ![7928, 521, 149, 0],
  ![7928, 521, 149, 0],
  ![7928, 521, 149, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![29906, 1940, 560, 0],
  ![29906, 1940, 560, 0],
  ![33532, 1940, 560, 0],
  ![61582, 2266, 662, 0],
  ![61582, 2266, 662, 0],
  ![61582, 3880, 1120, 0],
  ![71732, 4532, 1324, 0],
  ![71732, 4532, 1324, 0],
  ![89718, 5820, 1680, 0],
  ![107598, 6798, 1986, 0],
  ![530820, 6798, 1986, 0]
]
private def p1_t234_seedTab (i : ℕ) : Mass := p1_t234_seedTabList.getD i (fun _ => 0)
private theorem p1_t234_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p1_t234.cutWeight 0) i k = p1_t234_seedTab i k :=
  running_eq_table 21 (p1_t234.cutWeight 0) p1_t234_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p1_t234_seedLimit_eq : p1_t234.seedLimit = 536387444 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p1_t234.cutWeight 0) p1_t234.history p1_t234_seedTab p1_t234_seedRun]
  decide +kernel

private def p1_t234_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6721, 506],
  ![0, 0, 6721, 506],
  ![0, 0, 7928, 670],
  ![0, 0, 7928, 670],
  ![0, 0, 7928, 670],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 29906, 2500],
  ![0, 0, 29906, 2500],
  ![0, 0, 33532, 2500],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 5000],
  ![0, 0, 71732, 5856],
  ![0, 0, 71732, 5856],
  ![0, 0, 89718, 7500],
  ![0, 0, 107598, 8784],
  ![0, 0, 530820, 8784]
]
private def p1_t234_pointTab (i : ℕ) : Mass := p1_t234_pointTabList.getD i (fun _ => 0)
private theorem p1_t234_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p1_t234.cutWeight 2) i k = p1_t234_pointTab i k :=
  running_eq_table 21 (p1_t234.cutWeight 2) p1_t234_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p1_t234_pointLimit_eq : p1_t234.pointLimit = 397073995884 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p1_t234.cutWeight 2) (fun _ => p1_t234.initialMass) p1_t234_pointTab p1_t234_pointRun]
  decide +kernel

private def p1_t234_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1513421653887, 99634015100, 25445119311, 187280437],
  ![1513421653887, 99634015100, 25445119311, 279376002],
  ![1513421653887, 99634015100, 25445119311, 429269596],
  ![1513421653887, 99634015100, 25445119311, 644388793],
  ![1513421653887, 99634015100, 25445119311, 956700541],
  ![1513421653887, 162805553072, 25445119311, 1544017566],
  ![1513421653887, 162805553072, 25445119311, 1544017566],
  ![1513421653887, 162805553072, 25445119311, 1587908560],
  ![1513421653887, 174283626659, 25445119311, 2402496040],
  ![1513421653887, 188916818811, 25445119311, 2795166360],
  ![1794077388300, 317968712234, 33594708000, 3774785840],
  ![1794077388300, 317968712234, 33594708000, 3774785840],
  ![1843003891280, 353833413408, 33594708000, 4128456640],
  ![4260640579720, 514941063698, 45801436520, 4128456640],
  ![4260640579720, 514941063698, 45801436520, 4711937922],
  ![4754565934080, 609665077316, 89030860800, 5640760160],
  ![6742355227616, 729181376320, 124447642912, 5640760160],
  ![6742355227616, 729181376320, 124447642912, 5640760160],
  ![10366094877480, 977359272972, 194108644800, 5709570720],
  ![14701789594656, 1235767526226, 271359636192, 5709570720],
  ![99239228032320, 1693668471204, 271359636192, 5709570720]
]
private def p1_t234_chTab (i : ℕ) : Mass := p1_t234_chTabList.getD i (fun _ => 0)
private theorem p1_t234_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p1_t234.chargedWeight i k = p1_t234_chTab i k :=
  running_eq_table 21 p1_t234.chargedWeight p1_t234_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p1_t234_frame : Koala6978.Band2429.ExactRank.Frame :=
  ⟨Band.middle.lambda, Band.middle.mu, 147784, 690075, [(147784, 99634015100), (105562, 0), (51191, 0), (38584, 0), (26497, 0), (15497, 63171537972), (15497, 0), (15497, 0), (9681, 11478073587), (8817, 14633192152), (6568, 129051893423), (6568, 0), (5818, 35864701174), (5818, 161107650290), (5818, 0), (4454, 94724013618), (4454, 119516299004), (4454, 0), (4259, 248177896652), (4259, 258408253254), ((126581982 / 29929 : ℚ), 457900944978)], [(690075, 25445119311), (516096, 0), (516096, 0), (308565, 0), (209088, 0), (136003, 0), (136003, 0), (133345, 0), (96884, 0), (92193, 0), (61142, 8149588689), (61142, 0), (51945, 0), (51945, 12206728520), (51945, 0), (41660, 43229424280), (41660, 35416782112), (41660, 0), (40135, 69661001888), (40135, 77250991392), ((154579304 / 3969 : ℚ), 0)]⟩
private def p1_t234_v0 : Koala6978.Band2429.ExactRank.Vertex := ⟨0, 0, (536172370037026 / 686578333 : ℚ)⟩
private def p1_t234_rest : List Koala6978.Band2429.ExactRank.Vertex := [
  ⟨173979, (12438189321766241035 / 268085224275968 : ℚ), 99634015100⟩,
  ⟨381510, (74848729464499718323 / 536170448551936 : ℚ), 188916818811⟩,
  ⟨480987, 141216, (182175705647309883682 / 686578333 : ℚ)⟩,
  ⟨554072, 141966, (220959595043314174242 / 686578333 : ℚ)⟩,
  ⟨556730, 141966, (222384736095565220130 / 686578333 : ℚ)⟩,
  ⟨593191, 141966, (241934046820217358626 / 686578333 : ℚ)⟩,
  ⟨597882, 141966, (34921317484910641486 / 98082619 : ℚ)⟩,
  ⟨628933, 141966, (261097850992360655138 / 686578333 : ℚ)⟩,
  ⟨638130, 141966, (266029010607692810530 / 686578333 : ℚ)⟩,
  ⟨648415, 141966, (38791931953007067470 / 98082619 : ℚ)⟩,
  ⟨649940, 141966, (272361183605091174690 / 686578333 : ℚ)⟩,
  ⟨(2584328371 / 3969 : ℚ), 141966, (1083530391547077012559906 / 2725029403677 : ℚ)⟩,
  ⟨690075, 141966, (293880384557723126050 / 686578333 : ℚ)⟩
]
private theorem p1_t234_pointwise : p1_t234.Pointwise :=
  pointwise_of_checked p1_t234 p1_t234_chTab p1_t234_chRun p1_t234_frame p1_t234_v0 p1_t234_rest 83143585034894818
    (by decide +kernel) (by decide +kernel) (by rw [p1_t234_seedLimit_eq]; decide +kernel)

private theorem p1_t234_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p1_t234.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p1_t234.movingShape j) (WideData.reserve j) true k) ≤
      p1_t234.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 58 (by decide)).trans (by decide +kernel))

private theorem p1_t234_rate_spec (i : Fin 21) :
    Band.middle.RateOK (p1_t234.degreeRate i.val) (p1_t234.heightRate i.val) ∧
    min p1_t234.seedLimit (P1_7_4.dotQ (p1_t234.cutWeight 0 i.val) (p1_t234.history i.val)) ≤ p1_t234.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p1_t234.degreeRate i.val : ℚ) ∧
      min p1_t234.seedLimit (P1_7_4.dotQ (p1_t234.cutWeight 0 i.val) (p1_t234.history i.val)) ≤ (p1_t234.degreeRate i.val : ℚ) := by
    rw [p1_t234_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p1_t234.degreeRate 0) (p1_t234.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 1) (p1_t234.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 2) (p1_t234.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 3) (p1_t234.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 4) (p1_t234.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 5) (p1_t234.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 6) (p1_t234.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 7) (p1_t234.heightRate 7) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 8) (p1_t234.heightRate 8) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 9) (p1_t234.heightRate 9) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 10) (p1_t234.heightRate 10) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 11) (p1_t234.heightRate 11) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 12) (p1_t234.heightRate 12) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 13) (p1_t234.heightRate 13) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 14) (p1_t234.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 15) (p1_t234.heightRate 15) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 16) (p1_t234.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 17) (p1_t234.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 18) (p1_t234.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 19) (p1_t234.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 20) (p1_t234.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p1_t234_valid : p1_t234.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p1_t234_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p1_t234_seedLimit_eq]; decide +kernel
  rate_spec := p1_t234_rate_spec
  pointwise := p1_t234_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p1_t234_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p1_t234

section Prof_p2_tAll
def p2_tAll : Profile where
  helperShape := ![⟨310, 430, 95, 4932⟩, ⟨365, 506, 113, 5968⟩, ⟨483, 670, 149, 7928⟩, ⟨901, 1250, 280, 14953⟩, ⟨2100, 2928, 662, 35866⟩]
  historyTable := [
    ![13260, 145420, 677664, 3352071],
    ![8382, 98596, 516096, 2359296],
    ![4007, 47844, 483357, 2359296],
    ![3277, 38584, 308565, 1587362],
    ![2261, 26497, 209088, 963748],
    ![1307, 15497, 136003, 704958],
    ![1307, 15497, 136003, 704958],
    ![1240, 15497, 133345, 704958],
    ![728, 9681, 96884, 572252],
    ![435, 8817, 92193, 572252],
    ![435, 6568, 61142, 296085],
    ![435, 6568, 61142, 296085],
    ![435, 5818, 51945, 248632],
    ![351, 5818, 51945, 248632],
    ![260, 5818, 51945, 248632],
    ![260, 4454, 41660, 188036],
    ![260, 4454, 41660, 188036],
    ![260, 4454, 41660, 188036],
    ![260, 4259, 40135, 188036],
    ![260, 4259, 40135, 188036],
    ![260, (126581982 / 29929 : ℚ), (154579304 / 3969 : ℚ), (2503375068 / 15625 : ℚ)]
  ]
  degreeRates := [212861772, 147090852, 128714413, 92058505, 62884257, 77400560, 77400560, 70910410, 47403874, 40871085, 59990550, 59990550, 54962540, 69186460, 56896338, 79491840, 93993688, 93993688, 115540860, 136636272, 186954576]
  heightRates := [1758922, 2623272, 3029169, 4324757, 6420809, 5181267, 5181267, 5671102, 8580343, 9982737, 6740689, 6740689, 7372244, 5816059, 7117731, 5036393, 4226872, 4226872, 3398554, 2852415, 2034041]
  retainedCredit := ![99239228032320, 1693668471204, 271359636192, 5709570720]
  lossCap := 127209966722423071
  prefixCap := 128703586649354323
  degCap := 260
  widCap := 4229

private def p2_tAll_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5968, 393, 113, 0],
  ![5968, 393, 113, 0],
  ![7928, 521, 149, 0],
  ![7928, 521, 149, 0],
  ![7928, 521, 149, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![29906, 1940, 560, 0],
  ![29906, 1940, 560, 0],
  ![33532, 1940, 560, 0],
  ![61582, 2266, 662, 0],
  ![61582, 2266, 662, 0],
  ![61582, 3880, 1120, 0],
  ![71732, 4532, 1324, 0],
  ![71732, 4532, 1324, 0],
  ![89718, 5820, 1680, 0],
  ![107598, 6798, 1986, 0],
  ![530820, 6798, 1986, 0]
]
private def p2_tAll_seedTab (i : ℕ) : Mass := p2_tAll_seedTabList.getD i (fun _ => 0)
private theorem p2_tAll_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p2_tAll.cutWeight 0) i k = p2_tAll_seedTab i k :=
  running_eq_table 21 (p2_tAll.cutWeight 0) p2_tAll_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p2_tAll_seedLimit_eq : p2_tAll.seedLimit = 525481420 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p2_tAll.cutWeight 0) p2_tAll.history p2_tAll_seedTab p2_tAll_seedRun]
  decide +kernel

private def p2_tAll_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5968, 506],
  ![0, 0, 5968, 506],
  ![0, 0, 7928, 670],
  ![0, 0, 7928, 670],
  ![0, 0, 7928, 670],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 29906, 2500],
  ![0, 0, 29906, 2500],
  ![0, 0, 33532, 2500],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 5000],
  ![0, 0, 71732, 5856],
  ![0, 0, 71732, 5856],
  ![0, 0, 89718, 7500],
  ![0, 0, 107598, 8784],
  ![0, 0, 530820, 8784]
]
private def p2_tAll_pointTab (i : ℕ) : Mass := p2_tAll_pointTabList.getD i (fun _ => 0)
private theorem p2_tAll_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p2_tAll.cutWeight 2) i k = p2_tAll_pointTab i k :=
  running_eq_table 21 (p2_tAll.cutWeight 2) p2_tAll_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p2_tAll_pointLimit_eq : p2_tAll.pointLimit = 389162196144 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p2_tAll.cutWeight 2) (fun _ => p2_tAll.initialMass) p2_tAll_pointTab p2_tAll_pointRun]
  decide +kernel

private def p2_tAll_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1270359055296, 94151922892, 24053380236, 198758186],
  ![1270359055296, 94151922892, 24053380236, 296429736],
  ![1270359055296, 94151922892, 24053380236, 451346181],
  ![1270359055296, 94151922892, 24053380236, 644388793],
  ![1270359055296, 94151922892, 24053380236, 956700541],
  ![1270359055296, 162805553072, 24053380236, 1544017566],
  ![1270359055296, 162805553072, 24053380236, 1544017566],
  ![1270359055296, 162805553072, 24053380236, 1587908560],
  ![1270359055296, 174283626659, 24053380236, 2402496040],
  ![1270359055296, 188916818811, 24053380236, 2795166360],
  ![1794077388300, 317968712234, 33594708000, 3774785840],
  ![1794077388300, 317968712234, 33594708000, 3774785840],
  ![1843003891280, 353833413408, 33594708000, 4128456640],
  ![4260640579720, 514941063698, 45801436520, 4128456640],
  ![4260640579720, 514941063698, 45801436520, 4711937922],
  ![4754565934080, 609665077316, 89030860800, 5640760160],
  ![6742355227616, 729181376320, 124447642912, 5640760160],
  ![6742355227616, 729181376320, 124447642912, 5640760160],
  ![10366094877480, 977359272972, 194108644800, 5709570720],
  ![14701789594656, 1235767526226, 271359636192, 5709570720],
  ![99239228032320, 1693668471204, 271359636192, 5709570720]
]
private def p2_tAll_chTab (i : ℕ) : Mass := p2_tAll_chTabList.getD i (fun _ => 0)
private theorem p2_tAll_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p2_tAll.chargedWeight i k = p2_tAll_chTab i k :=
  running_eq_table 21 p2_tAll.chargedWeight p2_tAll_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p2_tAll_frame : Koala6978.Band2429.ExactRank.Frame :=
  ⟨Band.middle.lambda, Band.middle.mu, 145420, 677664, [(145420, 94151922892), (98596, 0), (47844, 0), (38584, 0), (26497, 0), (15497, 68653630180), (15497, 0), (15497, 0), (9681, 11478073587), (8817, 14633192152), (6568, 129051893423), (6568, 0), (5818, 35864701174), (5818, 161107650290), (5818, 0), (4454, 94724013618), (4454, 119516299004), (4454, 0), (4259, 248177896652), (4259, 258408253254), ((126581982 / 29929 : ℚ), 457900944978)], [(677664, 24053380236), (516096, 0), (483357, 0), (308565, 0), (209088, 0), (136003, 0), (136003, 0), (133345, 0), (96884, 0), (92193, 0), (61142, 9541327764), (61142, 0), (51945, 0), (51945, 12206728520), (51945, 0), (41660, 43229424280), (41660, 35416782112), (41660, 0), (40135, 69661001888), (40135, 77250991392), ((154579304 / 3969 : ℚ), 0)]⟩
private def p2_tAll_v0 : Koala6978.Band2429.ExactRank.Vertex := ⟨0, 0, (536172370037026 / 686578333 : ℚ)⟩
private def p2_tAll_rest : List Koala6978.Band2429.ExactRank.Vertex := [
  ⟨161568, (10992926468037666819 / 268085224275968 : ℚ), 94151922892⟩,
  ⟨194307, (19769768625608583171 / 268085224275968 : ℚ), 94151922892⟩,
  ⟨369099, 136603, (124658020778900949282 / 686578333 : ℚ)⟩,
  ⟨468576, 138852, (176788801150708582690 / 686578333 : ℚ)⟩,
  ⟨541661, 138852, (215974818383126825250 / 686578333 : ℚ)⟩,
  ⟨544319, 138852, (31057137062196838734 / 98082619 : ℚ)⟩,
  ⟨580780, 139602, (236547142323616057634 / 686578333 : ℚ)⟩,
  ⟨585471, 139602, (239062317897773189410 / 686578333 : ℚ)⟩,
  ⟨616522, 139602, (255710946495759354146 / 686578333 : ℚ)⟩,
  ⟨625719, 139602, (260642106111091509538 / 686578333 : ℚ)⟩,
  ⟨636004, 139602, (266156619174448171298 / 686578333 : ℚ)⟩,
  ⟨637529, 139602, (266974279108489873698 / 686578333 : ℚ)⟩,
  ⟨(2535069112 / 3969 : ℚ), 139602, (1062149767600066448922658 / 2725029403677 : ℚ)⟩,
  ⟨677664, 139602, (288493480061121825058 / 686578333 : ℚ)⟩
]
private theorem p2_tAll_pointwise : p2_tAll.Pointwise :=
  pointwise_of_checked p2_tAll p2_tAll_chTab p2_tAll_chRun p2_tAll_frame p2_tAll_v0 p2_tAll_rest 80853367368317811
    (by decide +kernel) (by decide +kernel) (by rw [p2_tAll_seedLimit_eq]; decide +kernel)

private theorem p2_tAll_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p2_tAll.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p2_tAll.movingShape j) (WideData.reserve j) true k) ≤
      p2_tAll.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 58 (by decide)).trans (by decide +kernel))

private theorem p2_tAll_rate_spec (i : Fin 21) :
    Band.middle.RateOK (p2_tAll.degreeRate i.val) (p2_tAll.heightRate i.val) ∧
    min p2_tAll.seedLimit (P1_7_4.dotQ (p2_tAll.cutWeight 0 i.val) (p2_tAll.history i.val)) ≤ p2_tAll.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p2_tAll.degreeRate i.val : ℚ) ∧
      min p2_tAll.seedLimit (P1_7_4.dotQ (p2_tAll.cutWeight 0 i.val) (p2_tAll.history i.val)) ≤ (p2_tAll.degreeRate i.val : ℚ) := by
    rw [p2_tAll_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p2_tAll.degreeRate 0) (p2_tAll.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 1) (p2_tAll.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 2) (p2_tAll.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 3) (p2_tAll.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 4) (p2_tAll.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 5) (p2_tAll.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 6) (p2_tAll.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 7) (p2_tAll.heightRate 7) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 8) (p2_tAll.heightRate 8) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 9) (p2_tAll.heightRate 9) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 10) (p2_tAll.heightRate 10) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 11) (p2_tAll.heightRate 11) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 12) (p2_tAll.heightRate 12) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 13) (p2_tAll.heightRate 13) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 14) (p2_tAll.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 15) (p2_tAll.heightRate 15) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 16) (p2_tAll.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 17) (p2_tAll.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 18) (p2_tAll.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 19) (p2_tAll.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 20) (p2_tAll.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p2_tAll_valid : p2_tAll.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p2_tAll_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p2_tAll_seedLimit_eq]; decide +kernel
  rate_spec := p2_tAll_rate_spec
  pointwise := p2_tAll_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p2_tAll_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p2_tAll

end
end Koala6978.Band2429.WideProfile

end
