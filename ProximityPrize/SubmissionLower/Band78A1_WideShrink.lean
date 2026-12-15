import ProximityPrize.SubmissionLower.Axis82
import ProximityPrize.SubmissionLower.Band78A1_Wide
import ProximityPrize.SubmissionLower.Band78_Pencil
import ProximityPrize.SubmissionLower.Band78_PacketS2
import ProximityPrize.SubmissionLower.Band2429_ExactRank
import ProximityPrize.SubmissionLower.R6970Height2313Main

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideShrink
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Helper5
  (helperBank helperReserve helperCutoff helper_rect_nonzero helper_rect_not_two helper_cutoff_fit
   helper_rect_common_caps)
open Koala6978.Band78A1.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6978.Band78A1.Wide (TerminalPass SurfacePass terminal_failure)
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
open Far6969RescueGeometry594 (Model Family word OnMark OnSurface contact_at_mark zero_of_contact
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
open Koala6978.ShaveS2Core (squareBox axisRowMap AxisQuotient axisLength)
open Koala6978.ShaveS2Weighted (axisRowMap_deg0_of_rect axisRowMap_deg0_dvd axisRowMap_deg0_pow_half paired_stage_axis)

/-- A 5-helper `Wide5` profile on `[2291, 2645]` (fixed 25 free banks from `WideData`,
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

def movingShape (prof : Profile) (i : Fin 25) : Shape :=
  timesShape (copies i) (prof.helperShape (helperIdx i))

def stage (prof : Profile) (i : Fin 25) : P1_7.Stage :=
  ⟨reserve i, bank i, ⟨prof.movingShape i, 0, 0⟩⟩

def cutShape (prof : Profile) (i : ℕ) : Shape :=
  if hi : i + 1 < 25 then HighCore82258_3.envelope (prof.stage ⟨i + 1, hi⟩) else terminalShape

theorem cutShape_fit (prof : Profile) (i : ℕ) : (prof.cutShape i).J ≤ (prof.cutShape i).B := by
  unfold cutShape
  split
  · exact Nat.le_add_left _ _
  · decide

def introAccount (prof : Profile) (k : Fin 4) : List (Fin 25) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℕ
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
  weightedBill 25 (prof.cutWeight 0) prof.history

def pointLimit (prof : Profile) : ℚ :=
  weightedBill 25 (prof.cutWeight 2) (fun _ => prof.initialMass)

def initialSeedLimit (prof : Profile) : ℕ :=
  (K1.p + 1) * prof.initialCap 2 + prof.initialCap 3

def fixedLimit (prof : Profile) : ℕ :=
  ∑ i : Fin 25, (Band.near.fixedFee (freeShape i).B (freeShape i).J +
    Band.near.fixedFee (prof.movingShape i).B (prof.movingShape i).J)

def degreeRate (prof : Profile) (i : ℕ) : ℕ := prof.degreeRates.getD i 0
def heightRate (prof : Profile) (i : ℕ) : ℕ := prof.heightRates.getD i 0

def lossWeight (prof : Profile) (i : ℕ) : Mass :=
  fun k => (prof.degreeRate i : ℚ) * prof.cutWeight 0 i k +
    (prof.heightRate i : ℚ) * prof.cutWeight 1 i k

def chargedWeight (prof : Profile) (i : ℕ) (k : Fin 4) : ℚ :=
  if i + 1 = 25 then max (prof.lossWeight i k) (prof.retainedCredit k)
  else prof.lossWeight i k

def capsAfter (prof : Profile) (ordinate mixed i : ℕ) (k : Fin 4) : ℚ :=
  if k = 1 then min (prof.history i k) (prof.initialCap k - ordinate : ℕ)
  else if k = 2 then min (prof.history i k) (prof.initialCap k - mixed : ℕ)
  else prof.history i k

def cellLoss (prof : Profile) (j b : ℕ) : ℕ :=
  ((Band.near.fixedFee (b + 2) (min (j + 1) (b + 2)) : ℚ) +
    weightedBill 25 prof.chargedWeight (prof.capsAfter j b) + prof.seedLimit).ceil.toNat

def Pointwise (prof : Profile) : Prop :=
  ∀ j b : ℕ, j ≤ prof.initialCap 1 → b ≤ prof.initialCap 2 → j ≤ b →
    prof.cellLoss j b ≤ prof.lossCap

def retainedCharge (prof : Profile) (S : Finset (Ideal Ambient)) : ℕ :=
  ∑ k : Fin 4, prof.retainedCredit k * mass S k

def totalFee (prof : Profile) : ℕ :=
  prof.lossCap + prof.pointLimit.ceil.toNat + prof.initialSeedLimit +
    prof.initialCap 0 + prof.fixedLimit + contentLimit


def Step82 (prof : Profile) (i : ℕ) (hi : i+1<25) (k : Fin 4) : Prop :=
  let j : Fin 25 := ⟨i+1,hi⟩
  min (prof.history i k)
    (HighCore82258_3.pairedCap (freeShape j) (prof.movingShape j) (reserve j) true k) ≤ prof.history (i+1) k ∨
  (∃ u v D : ℕ, Weighted82.validRate (reserve j+1) k u v D ∧
    Weighted82.bound (freeShape j) (prof.movingShape j) k ((u:ℚ)/D) ((v:ℚ)/D) ≤ prof.history (i+1) k)

structure Valid (prof : Profile) : Prop where
  initial_small : ∀ k : Fin 4, prof.initialCap k < K1.p
  moving_ode_guard : ∀ i : Fin 25, ODEGuard (prof.movingShape i).B (prof.movingShape i).J
  moving_seed_small : ∀ i : Fin 25, (prof.movingShape i).U < K1.p
  history_zero : ∀ k : Fin 4, prof.history 0 k = prof.initialMass k
  history_step_le : ∀ (i : Fin 24) (k : Fin 4),
    prof.Step82 i.val (by have := i.isLt;omega) k
  rank_guard : prof.initialCap 2 + 2 < K1.p
  seed_limit_small : prof.seedLimit < (K1.p : ℚ)
  deg_bound : prof.history 24 0 < (prof.degCap + 1 : ℚ)
  wid_bound : prof.history 24 1 < (prof.widCap + 1 : ℚ)
  wid_drop : prof.history 24 1 < prof.history 0 1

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
      if hi : i < 25 then
        Band.near.fixedFee (freeShape ⟨i, hi⟩).B (freeShape ⟨i, hi⟩).J +
        Band.near.fixedFee (prof.movingShape ⟨i, hi⟩).B (prof.movingShape ⟨i, hi⟩).J
      else 0) 25 := by
  unfold Profile.fixedLimit
  let g : ℕ → ℕ := fun i =>
    if hi : i < 25 then
      Band.near.fixedFee (freeShape ⟨i, hi⟩).B (freeShape ⟨i, hi⟩).J +
      Band.near.fixedFee (prof.movingShape ⟨i, hi⟩).B (prof.movingShape ⟨i, hi⟩).J
    else 0
  have h1 : ∑ i : Fin 25, (Band.near.fixedFee (freeShape i).B (freeShape i).J +
      Band.near.fixedFee (prof.movingShape i).B (prof.movingShape i).J) =
      ∑ i : Fin 25, g i.val :=
    Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range g 25, finset_sum_range_eq_sumNat]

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

/-- Fast critical-point height-rate check for `Band.near.curveUnit`. -/
theorem height_from_critical_near (a H g0 : ℕ)
    (h1 : (1 - (a : ℚ) * (g0 : ℚ) / ((p + 1 : ℕ) : ℚ)) * Band.near.curveUnit g0 ≤ (H : ℚ))
    (h2 : (1 - (a : ℚ) * ((g0 + 1 : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ)) * Band.near.curveUnit (g0 + 1) ≤ (H : ℚ))
    (hR : 0 ≤ (2 : ℚ) * ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.near.lambda))) * g0 +
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.near.lambda))) +
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (Band.near.mu - (1 + 2 * Band.near.lambda)) - 2 * (1 + 2 * Band.near.lambda)))
    (hL : (2 : ℚ) * ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.near.lambda))) * g0 -
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.near.lambda))) +
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (Band.near.mu - (1 + 2 * Band.near.lambda)) - 2 * (1 + 2 * Band.near.lambda)) ≤ 0) :
    ∀ g : ℕ, 0 < g → g ≤ 80 →
      max 0 (1 - (a : ℚ) * (g : ℚ) / ((p + 1 : ℕ) : ℚ)) * Band.near.curveUnit g ≤ (H : ℚ) := by
  intro g hg _
  have hcu : ∀ n : ℕ, Band.near.curveUnit n =
      2 * (1 + 2 * Band.near.lambda) * (n : ℚ) + (Band.near.mu - (1 + 2 * Band.near.lambda)) := by
    intro n
    have h0 : Band.near.curveUnit 0 = Band.near.mu - (1 + 2 * Band.near.lambda) := by decide +kernel
    have h1' : Band.near.curveUnit 1 = Band.near.mu + (1 + 2 * Band.near.lambda) := by decide +kernel
    have hlin : Band.near.curveUnit n =
        (n : ℚ) * (Band.near.curveUnit 1 - Band.near.curveUnit 0) + Band.near.curveUnit 0 := by
      change Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit n =
        (n : ℚ) * (Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 1 -
          Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 0) +
        Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 0
      unfold Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit
      push_cast; ring
    rw [hlin, h0, h1']; ring
  by_cases hneg : 1 - (a : ℚ) * (g : ℚ) / ((p + 1 : ℕ) : ℚ) ≤ 0
  · rw [max_eq_left hneg, zero_mul]; exact Nat.cast_nonneg H
  · push Not at hneg
    rw [max_eq_right hneg.le]
    set α : ℚ := (a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.near.lambda))
    set β : ℚ := (a : ℚ) / ((p + 1 : ℕ) : ℚ) * (Band.near.mu - (1 + 2 * Band.near.lambda)) -
      2 * (1 + 2 * Band.near.lambda)
    set γ : ℚ := (H : ℚ) - (Band.near.mu - (1 + 2 * Band.near.lambda))
    have hα : 0 ≤ α := by
      have hU1 : (0 : ℚ) ≤ 2 * (1 + 2 * Band.near.lambda) := by decide +kernel
      have hD : (0 : ℚ) ≤ ((p + 1 : ℕ) : ℚ) := by positivity
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg a) hD) hU1
    have hq : ∀ n : ℕ, (H : ℚ) - (1 - (a : ℚ) * (n : ℚ) / ((p + 1 : ℕ) : ℚ)) * Band.near.curveUnit n =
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
  (List.range 25).map fun i => (prof.history i k, tab (i + 1) k - tab i k)

def tableFrame (prof : Profile) (tab : ℕ → Mass) : Frame :=
  ⟨Band.near.lambda, Band.near.mu, prof.initialCap 1, prof.initialCap 2,
   tableTerms prof tab 1, tableTerms prof tab 2⟩

def tableCommonLoss (prof : Profile) (tab : ℕ → Mass) : ℚ :=
  sumN (fun i => (tab (i + 1) 0 - tab i 0) * prof.history i 0 +
    (tab (i + 1) 3 - tab i 3) * prof.history i 3) 25

/-! ### Helper Slots and Rectangular Shave-S2 Constructors -/

structure HelperSlot {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (P : Fin 25 → Jet) (s : Shape) (r : ℕ) where
  V : Submodule FX Jet
  out : Prepared P freeShape copies V s
  contact : ∀ γ ∈ Γ, ∀ H ∈ V,
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r + 1) H
  free_ax : ∀ i (ax : Fin 2), (axisRowMap ax (out.free i)).degreeOf 0 ≤ (freeShape i).U / 2
  helper_ax : ∀ (ax : Fin 2), (axisRowMap ax out.helper).degreeOf 0 ≤ s.U / 2

theorem native_mono {J : Ideal Ambient} {r₁ r₂ : ℕ} {P : Jet}
    (hle : r₁ ≤ r₂) (h : Native J r₂ P) : Native J r₁ P :=
  fun w hw => h w (hw.trans_le hle)

private theorem free_ax_of_prepared {P : Fin 25 → Jet} {V : Submodule FX Jet} {s : Shape}
    (out : Prepared P freeShape copies V s) (nz : ∀ i, P i ≠ 0)
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ (freeShape i).U / 2) :
    ∀ i (ax : Fin 2), (axisRowMap ax (out.free i)).degreeOf 0 ≤ (freeShape i).U / 2 := by
  intro i ax
  obtain ⟨k, hk⟩ := out.stripped i
  have hdvd : out.free i ∣ P i := ⟨out.exception ^ k, by rw [hk, mul_comm]⟩
  exact axisRowMap_deg0_dvd hdvd (nz i) (pax i ax)

theorem HelperSlot.ofShrunk {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 25 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ (freeShape i).U / 2)
    (k : Fin 5) (U : ℕ) (hU : U ≤ (helperBank k).shape.U) {G : Jet}
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hshr : Common (KoalaRect.rectEvaluated Crt (word M) (Helper5.bankAt k U).shape
        (helperCutoff k M.overhead.toNat) (squareBox U)) G ∧
      (∃ H ∈ KoalaRect.rectEvaluated Crt (word M) (Helper5.bankAt k U).shape
        (helperCutoff k M.overhead.toNat) (squareBox U), H ≠ 0) ∧
      (∀ Q₁ Q₂,
        Common (KoalaRect.rectEvaluated Crt (word M) (Helper5.bankAt k U).shape
          (helperCutoff k M.overhead.toNat) (squareBox U)) Q₁ →
        Common (KoalaRect.rectEvaluated Crt (word M) (Helper5.bankAt k U).shape
          (helperCutoff k M.overhead.toNat) (squareBox U)) Q₂ →
        IsRelPrime Q₁ Q₂ → False)) :
    ∃ sl : HelperSlot F P (Helper5.bankAt k U).shape (helperReserve k),
      sl.out.exception = G := by
  let s := (Helper5.bankAt k U).shape
  let V := KoalaRect.rectEvaluated Crt (word M) s (helperCutoff k M.overhead.toNat) (squareBox U)
  have hle : V ≤ evaluated Crt (word M) s (helperCutoff k M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _
  obtain ⟨out, hout⟩ := Prefix6969KnownHelper594.prepare_known P freeShape copies V s
    hshr.1 nz pcaps hshr.2.1 (fun _ hH => evaluated_shape Crt (word M) (hle hH)) hshr.2.2
  have hm : s.m = (helperBank k).shape.m := by fin_cases k <;> rfl
  have hUeq : s.U = U := by fin_cases k <;> rfl
  refine ⟨⟨V, out, ?_, free_ax_of_prepared out nz pax, fun ax => by
    rw [hUeq]; exact axisRowMap_deg0_of_rect Crt (word M) out.helper_mem ax⟩, hout⟩
  intro γ hγ H hH
  have hfit : helperCutoff k M.overhead.toNat + 2 * M.overhead.toNat * helperReserve k < s.m * 179594 := by
    rw [hm]; exact helper_cutoff_fit k (le_trans (by decide : 2399 ≤ 2400) lo) (hi.trans (by decide))
  exact contact_at_mark F Crt noPole residues (hle hH) hfit γ hγ

theorem HelperSlot.ofShrunkBank {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 25 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ (freeShape i).U / 2)
    (k : Fin 5) (s : Shape) (rBank cut : ℕ) {G : Jet}
    (hr : helperReserve k ≤ rBank)
    (hfit : cut + 2 * M.overhead.toNat * rBank < s.m * 179594)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hshr : Common (KoalaRect.rectEvaluated Crt (word M) s cut (squareBox s.U)) G ∧
      (∃ H ∈ KoalaRect.rectEvaluated Crt (word M) s cut (squareBox s.U), H ≠ 0) ∧
      (∀ Q₁ Q₂,
        Common (KoalaRect.rectEvaluated Crt (word M) s cut (squareBox s.U)) Q₁ →
        Common (KoalaRect.rectEvaluated Crt (word M) s cut (squareBox s.U)) Q₂ →
        IsRelPrime Q₁ Q₂ → False)) :
    ∃ sl : HelperSlot F P s (helperReserve k), sl.out.exception = G := by
  let V := KoalaRect.rectEvaluated Crt (word M) s cut (squareBox s.U)
  have hle : V ≤ evaluated Crt (word M) s cut := KoalaRect.rectEvaluated_le Crt (word M) _ _ _
  obtain ⟨out, hout⟩ := Prefix6969KnownHelper594.prepare_known P freeShape copies V s
    hshr.1 nz pcaps hshr.2.1 (fun _ hH => evaluated_shape Crt (word M) (hle hH)) hshr.2.2
  refine ⟨⟨V, out, ?_, free_ax_of_prepared out nz pax, fun ax =>
    axisRowMap_deg0_of_rect Crt (word M) out.helper_mem ax⟩, hout⟩
  intro γ hγ H hH
  exact native_mono (Nat.add_le_add_right hr 1) (contact_at_mark F Crt noPole residues (hle hH) hfit γ hγ)

theorem HelperSlot.ofPencil {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 25 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ (freeShape i).U / 2)
    (k : Fin 5) {G Q : Jet} {sQ : Shape} {cutQ rQ : ℕ}
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (known : Common (Helper5.helperSub Crt (word M) k) G)
    (hQmem : Q ∈ KoalaRect.rectEvaluated Crt (word M) sQ cutQ (squareBox sQ.U))
    (hQavoid : ¬ G ∣ Q) (hrQ : helperReserve k ≤ rQ)
    (hQfit : cutQ + 2 * M.overhead.toNat * rQ < sQ.m * 179594) :
    ∃ sl : HelperSlot F P (Koala6978.Band78.Pencil.maxShape (helperBank k).shape sQ) (helperReserve k),
      sl.out.exception = 1 := by
  have hiAll : M.overhead.toNat ≤ 34007 := hi.trans (by decide)
  let V := Helper5.helperSub Crt (word M) k
  have hleV : V ≤ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _
  have hQev : Q ∈ evaluated Crt (word M) sQ cutQ := KoalaRect.rectEvaluated_le Crt (word M) _ _ _ hQmem
  obtain ⟨out, hout⟩ := Koala6978.Band78.Pencil.prepare_pencil P freeShape copies V
    (helperBank k).shape sQ known
    (fun _ _ c₁ c₂ cop => helper_rect_not_two k Crt (word M) (le_trans (by decide : 2399 ≤ 2400) lo) hiAll c₁.1 c₂.1 cop
      c₁.2.1 c₂.2.1 c₁.2.2.1 c₂.2.2.1 c₁.2.2.2 c₂.2.2.2)
    hQavoid nz pcaps (helper_rect_nonzero k Crt (word M) (le_trans (by decide : 2399 ≤ 2400) lo) hiAll)
    (fun _ hH => evaluated_shape Crt (word M) (hleV hH)) (evaluated_shape Crt (word M) hQev)
  refine ⟨⟨V ⊔ Submodule.span FX {Q}, out, ?_, free_ax_of_prepared out nz pax, fun ax =>
    Koala6978.Band78.Pencil.axisRowMap_deg0_mem_sup ax
      (fun _ hH => axisRowMap_deg0_of_rect Crt (word M) hH ax)
      (axisRowMap_deg0_of_rect Crt (word M) hQmem ax) _ out.helper_mem⟩, hout⟩
  intro γ hγ
  apply Koala6978.Band78.Pencil.native_of_mem_sup
  · intro H hH; exact contact_at_mark F Crt noPole residues (hleV hH) (helper_cutoff_fit k (le_trans (by decide : 2399 ≤ 2400) lo) hiAll) γ hγ
  · exact native_mono (Nat.add_le_add_right hrQ 1) (contact_at_mark F Crt noPole residues hQev hQfit γ hγ)

structure Rows (prof : Profile) {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  valid : prof.Valid
  source : Fin 25 → Jet
  slot : ∀ k : Fin 5, HelperSlot F source (prof.helperShape k) (helperReserve k)
  contact : ∀ i γ, γ ∈ Γ → (∀ k : Fin 5, jetAt (slot k).out.exception (M.label γ) (F.scalar γ) ≠ 0) →
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) ((slot (helperIdx i)).out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) ((slot (helperIdx i)).out.helper ^ copies i)
  fixedFree : ∀ i, FixedPart ((slot (helperIdx i)).out.free i) (freeShape i)
  fixedMoving : ∀ i, FixedPart ((slot (helperIdx i)).out.helper ^ copies i) (prof.movingShape i)

/-- Assemble `Rows prof F Crt` directly from `Koala6978.Band78A1.Wide.rows`'s free banks `P` and
5 `HelperSlot`s! -/
def Rows.ofSlots (prof : Profile) (valid : prof.Valid)
    {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 25 → Jet)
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
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ P : Fin 25 → Jet,
      (∀ i, P i ≠ 0) ∧
      (∀ i, RowCaps (P i) (freeShape i)) ∧
      (∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ (freeShape i).U / 2) ∧
      (∀ i γ, γ ∈ Γ →
        Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) (P i)) := by
  choose P inside nz using Koala6978.Band78A1.Wide.free_rect_rows Crt (word M) (le_trans (by decide : 2399 ≤ 2400) lo) hi
  have hEv : ∀ i, P i ∈ evaluated Crt (word M) (freeShape i) (cutoff M.overhead.toNat i) :=
    fun i => KoalaRect.rectEvaluated_le Crt (word M) _ _ _ (inside i)
  refine ⟨P, nz, fun i => evaluated_shape Crt (word M) (hEv i),
    fun i ax => axisRowMap_deg0_of_rect Crt (word M) (inside i) ax, fun i γ mem => ?_⟩
  exact contact_at_mark F Crt noPole residues (hEv i) (cutoff_fit i (le_trans (by decide : 2399 ≤ 2400) lo) hi) γ mem

theorem HelperSlot.ofRawUnit {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 25 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ (freeShape i).U / 2)
    (k : Fin 5)
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hno : ∀ Q : Jet, ¬ Common (Helper5.helperSub Crt (word M) k) Q) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = 1 := by
  have hiAll : M.overhead.toNat ≤ 34007 := hi.trans (by decide)
  let V := Helper5.helperSub Crt (word M) k
  have hle : V ≤ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _
  have havoid : ∀ i H, Irreducible H → H ∣ P i → 0 < H.natDegree → K1_14_2.UsesSeed H →
      ∃ R ∈ V, ¬ H ∣ R := by
    intro _ H irr _ pos seed; by_contra! all; exact hno H ⟨irr, pos, seed, all⟩
  obtain ⟨H, hmem, hne, hnoMove⟩ := HelperPrefix.one_helper P copies V
    (helper_rect_nonzero k Crt (word M) (le_trans (by decide : 2399 ≤ 2400) lo) hiAll) nz havoid
  let out : Prepared P freeShape copies V (helperBank k).shape :=
    ⟨1, Or.inl rfl, P, H, hmem, hne, nz, fun i => ⟨0, by simp⟩, pcaps,
     fun i => PrefixRows.power_caps hne (evaluated_shape Crt (word M) (hle hmem)) (copies i),
     hnoMove, fun i J _ _ r a fit hp hc => ⟨hp, DifferentialContact.native_power (hc H hmem) fit⟩⟩
  refine ⟨⟨V, out, fun γ hγ _ hH => contact_at_mark F Crt noPole residues (hle hH)
    (helper_cutoff_fit k (le_trans (by decide : 2399 ≤ 2400) lo) hiAll) γ hγ, free_ax_of_prepared out nz pax,
    fun ax => axisRowMap_deg0_of_rect Crt (word M) hmem ax⟩, rfl⟩

theorem HelperSlot.ofRawKnown {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 25 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ (freeShape i).U / 2)
    (k : Fin 5) {G : Jet}
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (known : Common (Helper5.helperSub Crt (word M) k) G) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = G := by
  have hiAll : M.overhead.toNat ≤ 34007 := hi.trans (by decide)
  let V := Helper5.helperSub Crt (word M) k
  have hle : V ≤ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _
  obtain ⟨out, hout⟩ := Prefix6969KnownHelper594.prepare_known P freeShape copies V
    (helperBank k).shape known nz pcaps (helper_rect_nonzero k Crt (word M) (le_trans (by decide : 2399 ≤ 2400) lo) hiAll)
    (fun _ hH => evaluated_shape Crt (word M) (hle hH))
    (fun _ _ c₁ c₂ cop => helper_rect_not_two k Crt (word M) (le_trans (by decide : 2399 ≤ 2400) lo) hiAll c₁.1 c₂.1 cop
      c₁.2.1 c₂.2.1 c₁.2.2.1 c₂.2.2.1 c₁.2.2.2 c₂.2.2.2)
  exact ⟨⟨V, out, fun γ hγ _ hH => contact_at_mark F Crt noPole residues (hle hH)
    (helper_cutoff_fit k (le_trans (by decide : 2399 ≤ 2400) lo) hiAll) γ hγ, free_ax_of_prepared out nz pax,
    fun ax => axisRowMap_deg0_of_rect Crt (word M) out.helper_mem ax⟩, hout⟩

theorem HelperSlot.ofNeighbor {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 25 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ (freeShape i).U / 2)
    (k k' : Fin 5) (hr : helperReserve k ≤ helperReserve k') {G : Jet}
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (known : Common (Helper5.helperSub Crt (word M) k) G)
    (havoid : ∃ Q ∈ Helper5.helperSub Crt (word M) k', ¬ G ∣ Q) :
    ∃ sl : HelperSlot F P (Koala6978.Band78.Pencil.maxShape (helperBank k).shape (helperBank k').shape)
        (helperReserve k), sl.out.exception = 1 := by
  obtain ⟨Q, hQmem, hQav⟩ := havoid
  exact HelperSlot.ofPencil P nz pcaps pax k lo hi noPole residues known hQmem hQav hr
    (helper_cutoff_fit k' (le_trans (by decide : 2399 ≤ 2400) lo) (hi.trans (by decide)))

def Rows.marks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) : Finset K :=
  Γ.filter (fun γ => ∀ k : Fin 5, jetAt ((R.slot k).out).exception (M.label γ) (F.scalar γ) ≠ 0)

def Rows.family {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) : Family M R.marks :=
  ⟨F.scalar, fun γ hγ => F.mark γ (mem_filter.mp hγ).1, F.distinct.mono (filter_subset _ _)⟩

theorem Rows.main_contact {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 25) (γ : K) (mem : γ ∈ R.marks) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i + 1) (((R.slot (helperIdx i)).out).free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i + 1) (((R.slot (helperIdx i)).out).helper ^ copies i) :=
  R.contact i γ (mem_filter.mp mem).1 (mem_filter.mp mem).2

theorem Rows.intro_tests {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 25) (j : Fin 2) (a : ℕ) (ha : a ≤ reserve i) (γ : K) (mem : γ ∈ R.marks) :
    jetAt (seedHasse j a (((R.slot (helperIdx i)).out).free i)) (M.label γ) (R.family.scalar γ) = 0 :=
  hasse_at_mark (R.main_contact i γ mem).1 j a ha (ha.trans_lt (Nat.lt_of_succ_lt (reserve_small i)))

def Rows.Passes {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 25) (J : Ideal Ambient) : Prop :=
  orderOn J (((R.slot (helperIdx i)).out).free i) (reserve i + 1) ∧
  orderOn J (((R.slot (helperIdx i)).out).helper ^ copies i) (reserve i + 1) ∧
  chainCompatible (((R.slot (helperIdx i)).out).free i) (((R.slot (helperIdx i)).out).helper ^ copies i) J

theorem Rows.failed_cut {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 25) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬ R.Passes i J) :
    ∃ C : Jet, (RowCaps C (freeShape i) ∨ RowCaps C (prof.movingShape i)) ∧ toJet C ∉ J ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  rcases PrefixStage.order_or_cut active dualJ (Nat.lt_of_succ_lt (reserve_small i)) (((R.slot (helperIdx i)).out).free_caps i)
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
    (hQc : RowCaps Q (prof.movingShape 0)) (later : Fin 25 → Jet)
    (rows : ∀ i, later i ≠ 0 ∧ RowCaps (later i) (freeShape i)) :
    ∀ (is : List (Fin 25)),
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
  (univ : Finset (Fin 25)).biUnion (fun i=>
    R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation)

theorem Rows.mem_fixed_free {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 25)
    (root : fixedAt (R.fixedFree i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mark,root⟩)⟩

theorem Rows.mem_fixed_moving {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 25)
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
  ini.parents.filter (fun J=>∀ i : Fin 25,0 < i.val → i.val≤n → R.Passes i J)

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
  (ini.kept 24).filter (TerminalPass Crt (word M))

def Initial.live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := if n<25 then ini.kept n else ini.final

def Initial.lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := ini.live n \ ini.live (n+1)

theorem Initial.live_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    ini.live 0=ini.parents := by
  rw [Initial.live,ite_eq_left (by decide : 0<25),ini.kept_zero]

theorem Initial.next_sub {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<25) : ini.live (i+1)⊆ini.live i := by
  by_cases hn : i+1<25
  · simp only [Initial.live,ite_eq_left hi,ite_eq_left hn]
    exact ini.kept_anti (Nat.le_succ _)
  · have eq : i=24 := by omega
    subst i
    exact filter_subset _ _

theorem Initial.stage_mass {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (i : Fin 25) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4) :
    massQ (ini.kept n) k≤pairedCap (freeShape i) (prof.movingShape i) (reserve i) true k := by
  have s := free_ode_guard i
  have t := R.valid.moving_ode_guard i
  apply P1_7_4_2.proof (freeShape i) (prof.movingShape i) (reserve i) true (((R.slot (helperIdx i)).out).free i)
    (((R.slot (helperIdx i)).out).helper^copies i) (reserve_pos hi) (Nat.lt_of_succ_lt (reserve_small i)) s.small t.small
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

theorem Initial.new_stage {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (i : Fin 25) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4)
    (u' v D' : ℕ) (ok : Weighted82.validRate (reserve i+1) k u' v D') :
    massQ (ini.kept n) k ≤ Weighted82.bound (freeShape i) (prof.movingShape i) k ((u':ℚ)/D') ((v:ℚ)/D') := by
  have s := free_ode_guard i
  have t := R.valid.moving_ode_guard i
  apply Weighted82.stageBound (freeShape i) (prof.movingShape i) (reserve i+1) k u' v D' ok s.jb t.jb (((R.slot (helperIdx i)).out).free i)
    (((R.slot (helperIdx i)).out).helper^copies i) s.small
    (free_seed_small i) (((R.slot (helperIdx i)).out).free_ne i)
    (pow_ne_zero _ ((R.slot (helperIdx i)).out).helper_ne) (((R.slot (helperIdx i)).out).free_caps i) (((R.slot (helperIdx i)).out).moving_caps i)
    (((R.slot (helperIdx i)).out).no_moving i) (R.fixedFree i) (R.fixedMoving i)
  · intro J mem
    exact (ini.kept_geom mem).2.1
  · intro J mem
    have geom := ini.kept_geom mem
    have pass := (mem_filter.mp mem).2 i hi step
    have clean := geom.2.2.2 i
    exact ⟨geom.1,pass.2.2,clean.1,clean.2,pass.1,pass.2.1⟩

theorem Initial.stage_axis {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (ax : Fin 2) (i : Fin 25) (hi : 0 < i.val) :
    (∀ J ∈ ini.final, Module.Finite K1_14_2.SeedField (AxisQuotient ax J)) ∧
    2 * ((∑ J ∈ ini.final, axisLength ax J : ℕ) : ℚ) ≤
      pairedCap (freeShape i) (prof.movingShape i) (reserve i) true 1 := by
  have s := free_ode_guard i
  have t := R.valid.moving_ode_guard i
  apply paired_stage_axis ax (freeShape i) (prof.movingShape i) (reserve i)
    (((R.slot (helperIdx i)).out).free i) (((R.slot (helperIdx i)).out).helper ^ copies i)
    s.small (free_seed_small i) s.jb t.jb
    (((R.slot (helperIdx i)).out).free_ne i) (pow_ne_zero _ ((R.slot (helperIdx i)).out).helper_ne)
    (((R.slot (helperIdx i)).out).free_caps i) (((R.slot (helperIdx i)).out).moving_caps i)
    ((R.slot (helperIdx i)).free_ax i ax)
    (axisRowMap_deg0_pow_half ((R.slot (helperIdx i)).helper_ax ax) (copies i))
    (((R.slot (helperIdx i)).out).no_moving i) (R.fixedFree i) (R.fixedMoving i) ini.final
  · intro J mem; exact (ini.kept_geom (mem_filter.mp mem).1).2.1
  · intro J mem
    have h24 := (mem_filter.mp mem).1
    have geom := ini.kept_geom h24
    have pass := (mem_filter.mp h24).2 i hi (by omega)
    have clean := geom.2.2.2 i
    exact ⟨geom.1, pass.2.2, clean.1, clean.2, pass.1, pass.2.1⟩

theorem Initial.newAxis {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (ax : Fin 2) (i : Fin 25) (hi : 0 < i.val)
    (u' v D' : ℕ) (ok : Weighted82.validRate (reserve i+1) 1 u' v D') :
    2 * ((∑ J ∈ ini.final, axisLength ax J : ℕ) : ℚ) ≤
      Weighted82.bound (freeShape i) (prof.movingShape i) 1 ((u':ℚ)/D') ((v:ℚ)/D') := by
  have s := free_ode_guard i
  have t := R.valid.moving_ode_guard i
  refine Axis82.axisBound ax (freeShape i) (prof.movingShape i) (reserve i)
    (((R.slot (helperIdx i)).out).free i) (((R.slot (helperIdx i)).out).helper ^ copies i)
    s.small (free_seed_small i) s.jb t.jb
    (((R.slot (helperIdx i)).out).free_ne i) (pow_ne_zero _ ((R.slot (helperIdx i)).out).helper_ne)
    (((R.slot (helperIdx i)).out).free_caps i) (((R.slot (helperIdx i)).out).moving_caps i)
    ((R.slot (helperIdx i)).free_ax i ax)
    (axisRowMap_deg0_pow_half ((R.slot (helperIdx i)).helper_ax ax) (copies i))
    (((R.slot (helperIdx i)).out).no_moving i) (R.fixedFree i) (R.fixedMoving i) ini.final ?_ ?_ u' v D' ok
  · intro J mem; exact (ini.kept_geom (mem_filter.mp mem).1).2.1
  · intro J mem
    have h24 := (mem_filter.mp mem).1
    have geom := ini.kept_geom h24
    have pass := (mem_filter.mp h24).2 i hi (by omega)
    have clean := geom.2.2.2 i
    exact ⟨geom.1, pass.2.2, clean.1, clean.2, pass.1, pass.2.1⟩

theorem Initial.final_axis_bound {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (ax : Fin 2) :
    (∀ J ∈ ini.final, Module.Finite K1_14_2.SeedField (AxisQuotient ax J)) ∧
    ∑ J ∈ ini.final, axisLength ax J ≤ prof.widCap / 2 := by
  have h1 := ini.stage_axis ax ⟨1, by decide⟩ (by decide)
  refine ⟨h1.1, ?_⟩
  have hle : 2 * ((∑ J ∈ ini.final, axisLength ax J : ℕ) : ℚ) ≤ prof.history 24 1 :=
    by
      let z : ℚ := 2 * ((∑ J ∈ ini.final, axisLength ax J : ℕ) : ℚ)
      have he (i : ℕ) (hi : i ≤ 24) :
          min (prof.history 0 1) z ≤ prof.history i 1 := by
        induction i with
        | zero => exact min_le_left _ _
        | succ i ih =>
          have lt : i < 24 := by omega
          rcases R.valid.history_step_le ⟨i,lt⟩ 1 with h | ⟨u',v,D',ok,h⟩
          · exact (le_min (ih (by omega)) ((min_le_right _ _).trans
              (ini.stage_axis ax ⟨i+1,by omega⟩ (Nat.succ_pos i)).2)).trans h
          · exact (min_le_right _ _).trans
              ((ini.newAxis ax ⟨i+1,by omega⟩ (Nat.succ_pos i) u' v D' ok).trans h)
      exact (min_le_iff.mp (he 24 le_rfl)).resolve_left (not_le_of_gt R.valid.wid_drop)
  have hltQ : ((2 * ∑ J ∈ ini.final, axisLength ax J : ℕ) : ℚ) < ((prof.widCap + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    exact hle.trans_lt R.valid.wid_bound
  have hltN : 2 * ∑ J ∈ ini.final, axisLength ax J < prof.widCap + 1 := by exact_mod_cast hltQ
  omega

/-- Every failing parent has a marked cutter with the exact prof.stage envelope.
The terminal failure uses a row of the common full bank. -/
theorem Initial.marked_cutter {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i<25) (mem : J∈ini.lost i) :
    ∃ C : Jet,RowCaps C (prof.cutShape i) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  obtain ⟨prev,lost⟩ := mem_sdiff.mp mem
  rw [Initial.live,ite_eq_left hi] at prev
  by_cases hn : i+1<25
  · let j : Fin 25 := ⟨i+1,hn⟩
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
  · have eq : i=24 := by omega
    subst i
    have hf : ¬ TerminalPass Crt (word M) J := fun p =>
      lost (mem_filter.mpr ⟨prev,p⟩)
    obtain ⟨s,C,sm,inside,cap,proper⟩ := terminal_failure Crt (word M) hf
    refine ⟨C,cap,proper,?_⟩
    intro γ hγ _
    apply zero_of_contact (r:=0)
    exact contact_at_mark R.family Crt noPole
      (fun δ hd=>residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<179594)) (by decide : 0<1)) γ hγ

theorem Initial.cutCover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} (hi : i<25) :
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
    J∈ini.final ∨ ∃ i<25,J∈ini.lost i := by
  by_cases h : ∃ i<25,J∈ini.lost i
  · exact Or.inr h
  · have alive : ∀ n≤25,J∈ini.live n := by
      intro n hn
      induction n with
      | zero => exact ini.live_zero.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
    exact Or.inl (by simpa [Initial.live] using alive 25 le_rfl)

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
    {i : ℕ} (hi : i<25) (k : Fin 4) : massQ (ini.kept i) k≤prof.history i k := by
  induction i with
  | zero => rw [R.valid.history_zero]; exact ini.cap_initial _ _
  | succ i ih =>
    have hl : i<24 := by omega

    rcases R.valid.history_step_le ⟨i,hl⟩ k with hstep|⟨u',v,D',ok,bnd⟩
    · exact (le_min ((massQ_mono (ini.kept_anti (Nat.le_succ i)) k).trans (ih (by omega)))
        (ini.stage_mass ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k)).trans hstep
    · exact (ini.new_stage ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k u' v D' ok).trans bnd

theorem Initial.cap_live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<25) (k : Fin 4) : massQ (ini.live i) k≤prof.history i k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_kept hi k

theorem Initial.live_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<25) (k : Fin 4) : massQ (ini.live i) k ≤ prof.initialMass k := by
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ Band.near.last) :
    R.fixedMarks.card≤prof.fixedLimit := by
  calc
    _ ≤ ∑ i : Fin 25, (R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation).card :=
      card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
      (Band.near.fixed_count R.family hi (free_ode_guard i) _ (R.fixedFree i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2))
      (Band.near.fixed_count R.family hi (R.valid.moving_ode_guard i) _ (R.fixedMoving i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2)))

structure CutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) where
  cover : ℕ→CutCover
  cost : ∀ i<25,∀ fee,(cover i).cost fee ≤ dot (weight (prof.cutShape i) fee) (mass (ini.lost i))
  covers : ∀ i<25,∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) →
    γ∈(cover i).direct ∨ ∃ Q∈(cover i).curves,OnMark R.family Q γ

theorem Initial.cutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutBooks ini) := by
  have pick (i : ℕ) : ∃ C : CutCover,i<25 →
      (∀ fee,C.cost fee ≤ dot (weight (prof.cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    by_cases hi : i<25
    · obtain ⟨C,cap,cover⟩ := ini.cutCover noPole residues hi
      exact ⟨C,fun _=>⟨cap,cover⟩⟩
    · exact ⟨emptyCut,fun h=>(hi h).elim⟩
  choose C hC using pick
  exact ⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩

theorem CutBooks.costQ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) {i : ℕ} (hi : i<25) (fee : Fin 3) :
    ((C.cover i).cost fee : ℚ)≤dotQ (prof.cutWeight fee i) (massQ (ini.lost i)) := by
  have bound := (Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
  simpa only [Profile.cutWeight,dotQ,dot,massQ,Nat.cast_sum,Nat.cast_mul] using bound

theorem CutBooks.seed_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : (∑ i∈range 25,((C.cover i).cost 0 : ℚ))≤prof.seedLimit :=
  (sum_le_sum fun _ h=>C.costQ (mem_range.mp h) 0).trans
    (bill_bound 25 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.cap_live hi))

def CutBooks.pointMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K := (range 25).biUnion fun i=>(C.cover i).direct

theorem CutBooks.point_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : (C.pointMarks.card : ℚ) ≤ prof.pointLimit := by
  calc
    _ ≤ ∑ i∈range 25,((C.cover i).cost 2 : ℚ) := by
      exact_mod_cast (show C.pointMarks.card ≤ ∑ i∈range 25,(C.cover i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range 25,dotQ (prof.cutWeight 2 i) (massQ (ini.lost i)) :=
      sum_le_sum fun i h=>C.costQ (mem_range.mp h) 2
    _ ≤ _ := bill_bound 25 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.live_initial hi)



/-! ### Exact-Rank Pointwise Payment & Packet Assembly (`Band.near`) -/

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
    {R : Rows prof F Crt} (ini : Initial R) (hi : M.overhead.toNat ≤ Band.near.last) :
    ini.rankMarks.card ≤
      Band.near.fixedFee (mass ini.rankExit 2 + 2)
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
  exact Band.near.fixed_count R.family hi guard E ocaps (filter_subset _ _)
    (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)

private theorem cap_after_rank {prof : Profile} {u deleted} {M : Model u deleted} {Γ}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {R : Rows prof F Crt} (ini : Initial R) {i : ℕ} (hi : i < 25) (k : Fin 4) :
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

def CutBooks.lossMarks {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  ini.rankMarks ∪ (range 25).biUnion (fun i => curveMarks R.family (C.cover i))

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


end

section FastCertHelpers
open _root_.Lower6960 _root_.Research6969 Research6966
open P1_7_4 (Mass dotQ)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)


private def checkCurveRangeNear (a h : ℕ) : ℕ → Bool
  | 0 => true
  | g + 1 =>
    let g1 := Nat.add g 1
    (Nat.ble 2130706434 (Nat.mul a g1) ||
      Nat.ble (Nat.mul (Nat.sub 2130706434 (Nat.mul a g1))
        (Nat.sub (Nat.mul 6445967761057932 g1) 3222960789589604))
        (Nat.mul (Nat.mul h 8265454662) 2130706434)) &&
    checkCurveRangeNear a h g

-- Adapted from RKursatV PR #811 (2e8a9191), using this proof's rate constants.
private def curveQ (a h g1 : ℕ) : Bool :=
  Nat.ble 2130706434 (Nat.mul a g1) ||
    Nat.ble (Nat.mul (Nat.sub 2130706434 (Nat.mul a g1))
      (Nat.sub (Nat.mul 6445967761057932 g1) 3222960789589604))
      (Nat.mul (Nat.mul h 8265454662) 2130706434)

private def curveVtx (a : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul 2130706434 6445967761057932) (Nat.mul a 3222960789589604))
    (Nat.mul (Nat.mul 2 a) 6445967761057932)

private def checkCurveFast (a h : ℕ) : Bool :=
  curveQ a h (max 1 (min (curveVtx a) 80)) && curveQ a h (max 1 (min (curveVtx a + 1) 80))

private def curveX (a : ℕ) (c : ℤ) : ℤ :=
  (2130706434 - (a : ℤ) * c) * (6445967761057932 * c - 3222960789589604)

private theorem curveQ_of_vertex (a h : ℕ) (ha : 0 < a)
    (h0 : curveQ a h (max 1 (min (curveVtx a) 80)) = true)
    (h1 : curveQ a h (max 1 (min (curveVtx a + 1) 80)) = true) :
    ∀ g : ℕ, 1 ≤ g → g ≤ 80 → curveQ a h g = true := by
  intro g hg1 hg80
  -- floor facts for the vertex
  set M : ℕ := 2130706434 * 6445967761057932 + a * 3222960789589604 with hMdef
  set N : ℕ := 2 * a * 6445967761057932 with hNdef
  have hN : 0 < N := by positivity
  have hv : curveVtx a = M / N := rfl
  obtain ⟨q, hq⟩ : ∃ q, curveVtx a = q := ⟨_, rfl⟩
  rw [hq] at h0 h1
  have hdm := Nat.div_add_mod M N
  have hmod := Nat.mod_lt M hN
  rw [← hv, hq] at hdm
  have hfl1 : N * q ≤ M := Nat.le.intro hdm
  have hfl2 : M < N * (q + 1) := by rw [mul_add, mul_one]; omega
  -- the integer quadratic
  let QX : ℤ → ℤ := curveX a
  have key : ∀ c d : ℤ, QX c - QX d = (c - d) *
      (2130706434 * 6445967761057932 + (a : ℤ) * 3222960789589604 - (a : ℤ) * 6445967761057932 * (c + d)) := by
    intro c d; simp only [QX, curveX]; ring
  have hM' : ((M : ℕ) : ℤ) = 2130706434 * 6445967761057932 + (a : ℤ) * 3222960789589604 := by
    simp [hMdef]
  have hN' : ((N : ℕ) : ℤ) = 2 * (a : ℤ) * 6445967761057932 := by simp [hNdef]
  have hfl1' : 2 * (a : ℤ) * 6445967761057932 * (q : ℤ) ≤
      2130706434 * 6445967761057932 + (a : ℤ) * 3222960789589604 := by
    rw [← hM', ← hN']; exact_mod_cast hfl1
  have hfl2' : 2130706434 * 6445967761057932 + (a : ℤ) * 3222960789589604 <
      2 * (a : ℤ) * 6445967761057932 * ((q : ℤ) + 1) := by
    rw [← hM', ← hN']; exact_mod_cast hfl2
  -- unpack curveQ at a point with a * c < C into the integer inequality
  have unpack : ∀ c : ℕ, 1 ≤ c → curveQ a h c = true →
      ¬ (2130706434 ≤ a * c) → QX c ≤ (h : ℤ) * 8265454662 * 2130706434 := by
    intro c hc hQ hlt
    simp only [curveQ, Bool.or_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq] at hQ
    rcases hQ with hQ | hQ
    · exact absurd hQ hlt
    · have hc1 : 3222960789589604 ≤ 6445967761057932 * c := by omega
      have hc2 : a * c ≤ 2130706434 := by omega
      have := (Int.ofNat_le.mpr hQ)
      push_cast [Nat.cast_sub hc1, Nat.cast_sub hc2] at this
      simpa [QX, curveX] using this
  have Xpos : ∀ c : ℕ, 1 ≤ c → ¬ (2130706434 ≤ a * c) → 0 < QX c := by
    intro c hc hlt
    have e1 : (0 : ℤ) < 2130706434 - (a : ℤ) * c := by
      have : a * c < 2130706434 := by omega
      have : ((a * c : ℕ) : ℤ) < 2130706434 := by exact_mod_cast this
      push_cast at this; linarith
    have e2 : (0 : ℤ) < 6445967761057932 * (c : ℤ) - 3222960789589604 := by
      have : (1 : ℤ) ≤ c := by exact_mod_cast hc
      linarith
    exact mul_pos e1 e2
  have Xnonpos : ∀ c : ℕ, 1 ≤ c → 2130706434 ≤ a * c → QX c ≤ 0 := by
    intro c hc hge
    have e1 : 2130706434 - (a : ℤ) * c ≤ 0 := by
      have : ((2130706434 : ℕ) : ℤ) ≤ ((a * c : ℕ) : ℤ) := by exact_mod_cast hge
      push_cast at this; linarith
    have e2 : (0 : ℤ) ≤ 6445967761057932 * (c : ℤ) - 3222960789589604 := by
      have : (1 : ℤ) ≤ c := by exact_mod_cast hc
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg e1 e2
  -- main
  by_cases hge : 2130706434 ≤ a * g
  · simp [curveQ, Nat.ble_eq, Nat.mul_eq, hge]
  have hXg := Xpos g hg1 hge
  -- the comparison point
  have hcmp : ∃ c : ℕ, 1 ≤ c ∧ curveQ a h c = true ∧ QX g ≤ QX c := by
    by_cases hle : g ≤ q
    · refine ⟨max 1 (min q 80), by omega, h0, ?_⟩
      have hc : max 1 (min q 80) = min q 80 := by omega
      rw [hc]
      have hk := key ((min q 80 : ℕ) : ℤ) (g : ℤ)
      have hgc : (g : ℤ) ≤ ((min q 80 : ℕ) : ℤ) := by exact_mod_cast (by omega : g ≤ min q 80)
      have hcq : ((min q 80 : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast (Nat.min_le_left q 80)
      have hgq : (g : ℤ) ≤ (q : ℤ) := by exact_mod_cast hle
      have ha' : (0 : ℤ) ≤ (a : ℤ) := by positivity
      have hf : 0 ≤ 2130706434 * 6445967761057932 + (a : ℤ) * 3222960789589604 -
          (a : ℤ) * 6445967761057932 * (((min q 80 : ℕ) : ℤ) + g) := by
        have : (a : ℤ) * 6445967761057932 * (((min q 80 : ℕ) : ℤ) + g) ≤
            (a : ℤ) * 6445967761057932 * (2 * (q : ℤ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        nlinarith
      have := mul_nonneg (sub_nonneg.mpr hgc) hf
      linarith
    · have hc : max 1 (min (q + 1) 80) = q + 1 := by omega
      refine ⟨q + 1, by omega, hc ▸ h1, ?_⟩
      have hk := key (((q + 1 : ℕ)) : ℤ) (g : ℤ)
      have hgc : (((q + 1 : ℕ)) : ℤ) ≤ (g : ℤ) := by exact_mod_cast (by omega : q + 1 ≤ g)
      have hf : 2130706434 * 6445967761057932 + (a : ℤ) * 3222960789589604 -
          (a : ℤ) * 6445967761057932 * ((((q + 1 : ℕ)) : ℤ) + g) < 0 := by
        have : (a : ℤ) * 6445967761057932 * (2 * ((q : ℤ) + 1)) ≤
            (a : ℤ) * 6445967761057932 * ((((q + 1 : ℕ)) : ℤ) + g) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); push_cast at hgc ⊢; linarith
        nlinarith
      have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hgc) hf.le
      linarith
  obtain ⟨c, hc1, hQc, hXc⟩ := hcmp
  by_cases hgec : 2130706434 ≤ a * c
  · have := Xnonpos c hc1 hgec; linarith
  · have hbound := unpack c hc1 hQc hgec
    have hb : QX g ≤ (h : ℤ) * 8265454662 * 2130706434 := le_trans hXc hbound
    have hc1' : 3222960789589604 ≤ 6445967761057932 * g := by omega
    have hc2' : a * g ≤ 2130706434 := by omega
    simp only [curveQ, Bool.or_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq]
    right
    have : (((2130706434 - a * g) * (6445967761057932 * g - 3222960789589604) : ℕ) : ℤ) ≤
        ((h * 8265454662 * 2130706434 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hc1', Nat.cast_sub hc2']
      simpa [QX, curveX] using hb
    exact_mod_cast this

private theorem checkCurveRangeNear_of_fast (a h : ℕ) (ha : 0 < a)
    (hf : checkCurveFast a h = true) : ∀ n, n ≤ 80 → checkCurveRangeNear a h n = true := by
  simp only [checkCurveFast, Bool.and_eq_true] at hf
  have hall := curveQ_of_vertex a h ha hf.1 hf.2
  intro n
  induction n with
  | zero => intro _; simp [checkCurveRangeNear]
  | succ m ih =>
    intro hm
    have hq := hall (m + 1) (by omega) hm
    simp only [checkCurveRangeNear, Bool.and_eq_true]
    exact ⟨hq, ih (by omega)⟩

def checkRateOKListNear : List ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | a :: as, h :: hs, n + 1 =>
    Nat.ble 2130706434 (Nat.mul 81 a) && checkCurveFast a h && checkRateOKListNear as hs n
  | _, _, _ + 1 => false

private theorem curveUnit_near_eq_nat (g : ℕ) (hg : 0 < g) :
    Band.near.curveUnit g =
      (((6445967761057932 * g - 3222960789589604 : ℕ) : ℚ) / (8265454662 : ℚ)) := by
  have h0 : Band.near.curveUnit 0 = -(3222960789589604 : ℚ) / 8265454662 := by decide +kernel
  have h1 : Band.near.curveUnit 1 = (3223006971468328 : ℚ) / 8265454662 := by decide +kernel
  have hlin : Band.near.curveUnit g =
      (g : ℚ) * (Band.near.curveUnit 1 - Band.near.curveUnit 0) + Band.near.curveUnit 0 := by
    change Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit g =
      (g : ℚ) * (Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 1 -
        Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 0) +
      Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 0
    unfold Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit
    push_cast; ring
  have hsub : 3222960789589604 ≤ 6445967761057932 * g := by omega
  rw [hlin, h0, h1, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  ring

private theorem checkCurveRangeNear_sound (a h : ℕ) :
    ∀ n : ℕ, checkCurveRangeNear a h n = true →
      ∀ g : ℕ, 0 < g → g ≤ n →
        max 0 (1 - (a : ℚ) * (g : ℚ) / ((K1.p + 1 : ℕ) : ℚ)) * Band.near.curveUnit g ≤ (h : ℚ) := by
  intro n
  induction n with
  | zero => intro _ g hg hle; omega
  | succ m ih =>
    intro hchk g hg hle
    simp only [checkCurveRangeNear, Bool.and_eq_true, Bool.or_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · have hp : ((K1.p + 1 : ℕ) : ℚ) = (2130706434 : ℚ) := by decide
      rw [hp, curveUnit_near_eq_nat (m + 1) hg]
      rcases hchk.1 with hge | hle_nat
      · have hge' : 2130706434 ≤ a * (m + 1) := by
          have := Nat.le_of_ble_eq_true hge; simpa [Nat.add_eq, Nat.mul_eq] using this
        have hnonpos : 1 - (a : ℚ) * ((m + 1 : ℕ) : ℚ) / (2130706434 : ℚ) ≤ 0 := by
          have hq : (2130706434 : ℚ) ≤ (a : ℚ) * ((m + 1 : ℕ) : ℚ) := by exact_mod_cast hge'
          rw [sub_nonpos, one_le_div (by norm_num : (0 : ℚ) < 2130706434)]
          exact hq
        rw [max_eq_left hnonpos, zero_mul]
        exact Nat.cast_nonneg h
      · by_cases hge' : 2130706434 ≤ a * (m + 1)
        · have hnonpos : 1 - (a : ℚ) * ((m + 1 : ℕ) : ℚ) / (2130706434 : ℚ) ≤ 0 := by
            have hq : (2130706434 : ℚ) ≤ (a : ℚ) * ((m + 1 : ℕ) : ℚ) := by exact_mod_cast hge'
            rw [sub_nonpos, one_le_div (by norm_num : (0 : ℚ) < 2130706434)]
            exact hq
          rw [max_eq_left hnonpos, zero_mul]
          exact Nat.cast_nonneg h
        · have hlt' : a * (m + 1) ≤ 2130706434 := by omega
          have hpos : (0 : ℚ) ≤ 1 - (a : ℚ) * ((m + 1 : ℕ) : ℚ) / (2130706434 : ℚ) := by
            have hq : (a : ℚ) * ((m + 1 : ℕ) : ℚ) ≤ (2130706434 : ℚ) := by exact_mod_cast hlt'
            rw [sub_nonneg, div_le_one (by norm_num : (0 : ℚ) < 2130706434)]
            exact hq
          rw [max_eq_right hpos]
          have hnat : (2130706434 - a * (m + 1)) * (6445967761057932 * (m + 1) - 3222960789589604) ≤
              h * 8265454662 * 2130706434 := by
            have := Nat.le_of_ble_eq_true hle_nat
            simpa [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using this
          have hq : ((2130706434 : ℚ) - (a : ℚ) * ((m + 1 : ℕ) : ℚ)) *
              (((6445967761057932 * (m + 1) - 3222960789589604 : ℕ) : ℚ)) ≤
              (h : ℚ) * (8265454662 : ℚ) * (2130706434 : ℚ) := by
            have hq0 : (((2130706434 - a * (m + 1)) * (6445967761057932 * (m + 1) - 3222960789589604) : ℕ) : ℚ) ≤
                ((h * 8265454662 * 2130706434 : ℕ) : ℚ) := by exact_mod_cast hnat
            rw [Nat.cast_mul, Nat.cast_sub hlt', Nat.cast_mul] at hq0
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using hq0
          have hmul : (1 - (a : ℚ) * ((m + 1 : ℕ) : ℚ) / (2130706434 : ℚ)) *
              (((6445967761057932 * (m + 1) - 3222960789589604 : ℕ) : ℚ) / (8265454662 : ℚ)) =
              ((2130706434 : ℚ) - (a : ℚ) * ((m + 1 : ℕ) : ℚ)) *
              (((6445967761057932 * (m + 1) - 3222960789589604 : ℕ) : ℚ)) / ((8265454662 : ℚ) * (2130706434 : ℚ)) := by
            ring
          rw [hmul, div_le_iff₀ (by norm_num : (0 : ℚ) < 8265454662 * 2130706434)]
          linarith
    · exact ih hchk.2 g hg (Nat.lt_succ_iff.mp hlt)

private theorem checkRateOKListNear_sound :
    ∀ (n : ℕ) (ds hs : List ℕ), checkRateOKListNear ds hs n = true →
      ∀ i < n, Band.near.RateOK (ds.getD i 0 : ℚ) (hs.getD i 0 : ℚ) := by
  intro n
  induction n with
  | zero => intro _ _ _ i hi; omega
  | succ m ih =>
    intro ds hs hchk i hi
    cases ds with
    | nil => simp [checkRateOKListNear] at hchk
    | cons a as =>
      cases hs with
      | nil => simp [checkRateOKListNear] at hchk
      | cons h hs' =>
        simp only [checkRateOKListNear, Bool.and_eq_true] at hchk
        cases i with
        | zero =>
          simp only [List.getD_cons_zero]
          refine ⟨?_, Nat.cast_nonneg h, checkCurveRangeNear_sound a h 80
            (checkCurveRangeNear_of_fast a h (by
              have := Nat.le_of_ble_eq_true hchk.1.1
              simp only [Nat.mul_eq] at this; omega) hchk.1.2 80 le_rfl)⟩
          have hdeg : 2130706434 ≤ 81 * a := by
            have := Nat.le_of_ble_eq_true hchk.1.1
            simpa [Nat.mul_eq] using this
          have hp : ((K1.p + 1 : ℕ) : ℚ) = (2130706434 : ℚ) := by decide
          rw [hp, div_le_iff₀ (by norm_num : (0 : ℚ) < 81)]
          have hq : (2130706434 : ℚ) ≤ (81 : ℚ) * (a : ℚ) := by exact_mod_cast hdeg
          linarith
        | succ k =>
          simp only [List.getD_cons_succ]
          exact ih as hs' hchk.2 k (Nat.lt_of_succ_lt_succ hi)

theorem rate_spec_of_fast (prof : Profile) (sLim : ℚ) (hs : prof.seedLimit = sLim)
    (hr : checkRateOKListNear prof.degreeRates prof.heightRates 25 = true)
    (hd : (List.range 25).all (fun i =>
      decide (min sLim (dot4 (prof.cutWeight 0 i) (prof.history i)) ≤ (prof.degreeRate i : ℚ))) = true) :
    ∀ i : Fin 25,
      Band.near.RateOK (prof.degreeRate i.val) (prof.heightRate i.val) ∧
      min prof.seedLimit (dotQ (prof.cutWeight 0 i.val) (prof.history i.val)) ≤ prof.degreeRate i.val := by
  intro i
  refine ⟨checkRateOKListNear_sound 25 prof.degreeRates prof.heightRates hr i.val i.isLt, ?_⟩
  rw [hs, dotQ_eq_dot4]
  have hmem := List.all_eq_true.mp hd i.val (List.mem_range.mpr i.isLt)
  exact of_decide_eq_true hmem

theorem running_eq_table_fast (n : ℕ) (v tab : ℕ → Mass)
    (h0 : decide (tab 0 0 = 0 ∧ tab 0 1 = 0 ∧ tab 0 2 = 0 ∧ tab 0 3 = 0) = true)
    (hstep : (List.range n).all (fun i =>
      decide (((tab i 0 ≤ v i 0 ∧ v i 0 = tab (i + 1) 0) ∨ (v i 0 ≤ tab i 0 ∧ tab i 0 = tab (i + 1) 0)) ∧
              ((tab i 1 ≤ v i 1 ∧ v i 1 = tab (i + 1) 1) ∨ (v i 1 ≤ tab i 1 ∧ tab i 1 = tab (i + 1) 1)) ∧
              ((tab i 2 ≤ v i 2 ∧ v i 2 = tab (i + 1) 2) ∨ (v i 2 ≤ tab i 2 ∧ tab i 2 = tab (i + 1) 2)) ∧
              ((tab i 3 ≤ v i 3 ∧ v i 3 = tab (i + 1) 3) ∨ (v i 3 ≤ tab i 3 ∧ tab i 3 = tab (i + 1) 3)))) = true) :
    ∀ i ≤ n, ∀ k : Fin 4, P1_7_4.running v i k = tab i k := by
  refine running_eq_table n v tab ?_ ?_
  · intro k
    have h0' := of_decide_eq_true h0
    fin_cases k
    · exact h0'.1
    · exact h0'.2.1
    · exact h0'.2.2.1
    · exact h0'.2.2.2
  · intro i k
    have hi := of_decide_eq_true (List.all_eq_true.mp hstep i.val (List.mem_range.mpr i.isLt))
    fin_cases k
    · exact hi.1
    · exact hi.2.1
    · exact hi.2.2.1
    · exact hi.2.2.2

def checkHistStepK (prof : Profile) (i : ℕ) (hi : i + 1 < 25) (k : Fin 4) (w : Option (ℕ × ℕ × ℕ)) : Bool :=
  let j : Fin 25 := ⟨i + 1, hi⟩
  match w with
  | none => decide (prof.history i k ≤ prof.history (i + 1) k)

  | some (r,v,D) =>
    decide (Weighted82.validRate (WideData.reserve j+1) k r v D) &&
      decide (Weighted82.bound (WideData.freeShape j) (prof.movingShape j) k ((r:ℚ)/D) ((v:ℚ)/D) ≤ prof.history (i+1) k)

def checkHistSteps (prof : Profile) (wits : List (Option (ℕ × ℕ × ℕ))) : Bool :=
  (List.range 24).all fun i =>
    if hi : i + 1 < 25 then
      checkHistStepK prof i hi 0 (wits.getD (4 * i) none) &&
      checkHistStepK prof i hi 1 (wits.getD (4 * i + 1) none) &&
      checkHistStepK prof i hi 2 (wits.getD (4 * i + 2) none) &&
      checkHistStepK prof i hi 3 (wits.getD (4 * i + 3) none)
    else false

private theorem checkHistStepK_sound (prof : Profile) (i : ℕ) (hi : i + 1 < 25) (k : Fin 4) (w : Option (ℕ × ℕ × ℕ))
    (h : checkHistStepK prof i hi k w = true) :

    prof.Step82 i hi k := by
  cases w with
  | none =>
    simp only [checkHistStepK] at h
    exact Or.inl ((min_le_left _ _).trans (of_decide_eq_true h))
  | some x =>
    obtain ⟨r,v,D⟩ := x
    simp only [checkHistStepK, Bool.and_eq_true] at h
    exact Or.inr ⟨r,v,D,of_decide_eq_true h.1,of_decide_eq_true h.2⟩
theorem history_step_of_fast (prof : Profile) (wits : List (Option (ℕ × ℕ × ℕ)))
    (h : checkHistSteps prof wits = true) :
    ∀ (i : Fin 24) (k : Fin 4), prof.Step82 i.val (by have := i.isLt; omega) k := by
  intro i k
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have hlt : i.val + 1 < 25 := by have := i.isLt; omega
  simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at hi
  fin_cases k
  · exact checkHistStepK_sound prof i.val hlt 0 _ hi.1.1.1
  · exact checkHistStepK_sound prof i.val hlt 1 _ hi.1.1.2
  · exact checkHistStepK_sound prof i.val hlt 2 _ hi.1.2
  · exact checkHistStepK_sound prof i.val hlt 3 _ hi.2

end FastCertHelpers

end Koala6978.Band78A1.WideShrink
