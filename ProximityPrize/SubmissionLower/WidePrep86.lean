import ProximityPrize.SubmissionLower.Layer89Effective
import ProximityPrize.SubmissionLower.Ax86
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
open Koala6978.Band78A1.WideData (Ext allShape allCopies allReserve axBox allCutoff allFit bankwideFree25)
open Koala6978.Band78A1.Wide (axis_cap86 TerminalPass SurfacePass terminal_failure)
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

def outerBank (i : Fin 25) : P1_7.Bank :=
  {bank i with shape := {freeShape i with U := max (freeShape i).U (if i=24 then 335910 else 0)}}

theorem widenBank {i : Fin 25} {C : Jet} (h : RowCaps C (freeShape i)) : RowCaps C (outerBank i).shape := by
  intro j u hj
  obtain ⟨b,jj,t⟩:=h j u hj
  exact ⟨b,jj,t.trans (le_max_left _ _)⟩

def stage (prof : Profile) (i : Fin 25) : P1_7.Stage :=
  ⟨reserve i, outerBank i, ⟨prof.movingShape i, 0, 0⟩⟩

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


def tr (prof:Profile) (j:Fin 5):Fin 4:=Layer89.tier j (prof.helperShape j).U


def usesTier (prof:Profile) (j:Fin 5):Prop:=
  j.val=4 ∨ (1≤j.val ∧ (prof.helperShape j).B=(Layer89.deck j 0).shape.B)

instance (prof:Profile) (j:Fin 5):Decidable (prof.usesTier j):=by unfold usesTier;infer_instance

def selected (prof:Profile) (i:Fin 25):Prop:=
  Layer89.boost i ∧ prof.usesTier (helperIdx i)

instance (prof:Profile) (i:Fin 25):Decidable (prof.selected i):=by unfold selected;infer_instance

def zstep (prof:Profile) (j:Fin 25) (k:Fin 4):Prop :=
  prof.selected j ∧ (↑((Layer89.fresh j (prof.tr (helperIdx j))).get k):ℚ)≤prof.history j.val k

def Step82 (prof : Profile) (i : ℕ) (hi : i+1<25) (k : Fin 4) : Prop :=
  let j : Fin 25 := ⟨i+1,hi⟩
  min (prof.history i k)
    (HighCore82258_3.pairedCap (freeShape j) (prof.movingShape j) (reserve j) true k) ≤ prof.history (i+1) k ∨
  (∃ u v D : ℕ, Weighted82.validRate (reserve j+1) k u v D ∧
    Weighted82.bound (freeShape j) (prof.movingShape j) k ((u:ℚ)/D) ((v:ℚ)/D) ≤ prof.history (i+1) k) ∨ prof.zstep j k

abbrev auxShape := bankwideFree25.shape
def xLimit (prof:Profile):ℕ := Layer89.side4 (prof.tr 4)
abbrev axisShape := (helperBank 4).shape
abbrev axisPower := timesShape 3 axisShape
abbrev auxEnvelope : Shape := ⟨0,7121,1565,335910⟩
abbrev auxAxis (prof : Profile) :=
  Weighted82.bound {auxShape with U:=39268}
    {axisPower with U:= 6 * prof.xLimit} 1 (487/59049) (1/59049)

structure Valid (prof : Profile) : Prop where
  initial_small : ∀ k : Fin 4, prof.initialCap k < K1.p
  moving_ode_guard : ∀ i : Fin 25, ODEGuard (prof.movingShape i).B (prof.movingShape i).J
  moving_seed_small : ∀ i : Fin 25, (prof.movingShape i).U < K1.p
  history_zero : ∀ k : Fin 4, prof.history 0 k = prof.initialMass k
  history_step_le : ∀ (i : Fin 24) (k : Fin 4),
    prof.Step82 i.val (by have := i.isLt;omega) k
  rank_guard : prof.initialCap 2 + 2 < K1.p
  seed_limit_small : prof.seedLimit < 5 * (K1.p : ℚ)
  deg_bound : prof.history 24 0 < (prof.degCap + 1 : ℚ)
  aux_fee : 2 * Band.near.fixedFee auxShape.B auxShape.J ≤
    Band.near.fixedFee (prof.movingShape 24).B (prof.movingShape 24).J
  aux_fit : (prof.helperShape 4).B = 7121 ∧ (prof.helperShape 4).J = 1565
  aux_bound : Layer89.axisLimit (prof.tr 4) ≤ prof.widCap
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
    (hR : 0 ≤ (2 : ℚ) * ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (267551 : ℚ))) * g0 +
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (267551 : ℚ))) +
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * ((1 : ℚ) - (267551 : ℚ)) - 2 * (267551 : ℚ)))
    (hL : (2 : ℚ) * ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (267551 : ℚ))) * g0 -
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (267551 : ℚ))) +
      ((a : ℚ) / ((p + 1 : ℕ) : ℚ) * ((1 : ℚ) - (267551 : ℚ)) - 2 * (267551 : ℚ)) ≤ 0) :
    ∀ g : ℕ, 0 < g → g ≤ 80 →
      max 0 (1 - (a : ℚ) * (g : ℚ) / ((p + 1 : ℕ) : ℚ)) * Band.near.curveUnit g ≤ (H : ℚ) := by
  intro g hg _
  have hcu : ∀ n : ℕ, Band.near.curveUnit n =
      2 * (267551 : ℚ) * (n : ℚ) + ((1 : ℚ) - (267551 : ℚ)) := by
    intro n
    have h0 : Band.near.curveUnit 0 = (1 : ℚ) - (267551 : ℚ) := by decide +kernel
    have h1' : Band.near.curveUnit 1 = (1 : ℚ) + (267551 : ℚ) := by decide +kernel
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
    set α : ℚ := (a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (267551 : ℚ))
    set β : ℚ := (a : ℚ) / ((p + 1 : ℕ) : ℚ) * ((1 : ℚ) - (267551 : ℚ)) -
      2 * (267551 : ℚ)
    set γ : ℚ := (H : ℚ) - ((1 : ℚ) - (267551 : ℚ))
    have hα : 0 ≤ α := by
      have hU1 : (0 : ℚ) ≤ 2 * (267551 : ℚ) := by decide +kernel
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
    (P : Ext → Jet) (s : Shape) (r : ℕ) where
  V : Submodule FX Jet
  full : Prepared P allShape allCopies V s
  contact : ∀ γ ∈ Γ, ∀ H ∈ V,
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r + 1) H
  free_ax : ∀ i (ax : Fin 2), (axisRowMap ax (full.free i)).degreeOf 0 ≤ axBox i ax
  helper_ax : ∀ (ax : Fin 2), (axisRowMap ax full.helper).degreeOf 0 ≤ Oct86.side s.U

def HelperSlot.out {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ} {P : Ext → Jet}
    {s : Shape} {r : ℕ} (a : HelperSlot F P s r) :
    Prepared (fun i => P (.inl i)) freeShape copies a.V s where
  exception := a.full.exception
  kind := a.full.kind
  free := fun i => a.full.free (.inl i)
  helper := a.full.helper
  helper_mem := a.full.helper_mem
  helper_ne := a.full.helper_ne
  free_ne := fun i => a.full.free_ne (.inl i)
  stripped := fun i => a.full.stripped (.inl i)
  free_caps := fun i => a.full.free_caps (.inl i)
  moving_caps := fun i => a.full.moving_caps (.inl i)
  no_moving := fun i => a.full.no_moving (.inl i)
  contacts := fun i => a.full.contacts (.inl i)
theorem native_mono {J : Ideal Ambient} {r₁ r₂ : ℕ} {P : Jet}
    (hle : r₁ ≤ r₂) (h : Native J r₂ P) : Native J r₁ P :=
  fun w hw => h w (hw.trans_le hle)

private theorem free_ax_of_prepared {P : Ext → Jet} {V : Submodule FX Jet} {s : Shape}
    (out : Prepared P allShape allCopies V s) (nz : ∀ i, P i ≠ 0)
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ axBox i ax) :
    ∀ i (ax : Fin 2), (axisRowMap ax (out.free i)).degreeOf 0 ≤ axBox i ax := by
  intro i ax
  obtain ⟨k, hk⟩ := out.stripped i
  have hdvd : out.free i ∣ P i := ⟨out.exception ^ k, by rw [hk, mul_comm]⟩
  exact axisRowMap_deg0_dvd hdvd (nz i) (pax i ax)

theorem HelperSlot.ofShrunk {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Ext → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (allShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ axBox i ax)
    (k : Fin 5) (U : ℕ) (hU : U ≤ (helperBank k).shape.U) {G : Jet}
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hshr : Common (KoalaRect.rectEvaluated Crt (word M) (Helper5.bankAt k U).shape
        (helperCutoff k M.overhead.toNat) (Oct86.auxBox U)) G ∧
      (∃ H ∈ KoalaRect.rectEvaluated Crt (word M) (Helper5.bankAt k U).shape
        (helperCutoff k M.overhead.toNat) (Oct86.auxBox U), H ≠ 0) ∧
      (∀ Q₁ Q₂,
        Common (KoalaRect.rectEvaluated Crt (word M) (Helper5.bankAt k U).shape
          (helperCutoff k M.overhead.toNat) (Oct86.auxBox U)) Q₁ →
        Common (KoalaRect.rectEvaluated Crt (word M) (Helper5.bankAt k U).shape
          (helperCutoff k M.overhead.toNat) (Oct86.auxBox U)) Q₂ →
        IsRelPrime Q₁ Q₂ → False)) :
    ∃ sl : HelperSlot F P (Helper5.bankAt k U).shape (helperReserve k),
      sl.out.exception = G := by
  let s := (Helper5.bankAt k U).shape
  let V := KoalaRect.rectEvaluated Crt (word M) s (helperCutoff k M.overhead.toNat) (Oct86.auxBox U)
  have hle : V ≤ evaluated Crt (word M) s (helperCutoff k M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _
  obtain ⟨out, hout⟩ := Prefix6969KnownHelper.prepare_known P allShape allCopies V s
    hshr.1 nz pcaps hshr.2.1 (fun _ hH => evaluated_shape Crt (word M) (hle hH)) hshr.2.2
  have hm : s.m = (helperBank k).shape.m := by fin_cases k <;> rfl
  have hUeq : s.U = U := by fin_cases k <;> rfl
  refine ⟨⟨V, out, ?_, free_ax_of_prepared out nz pax, fun ax => by
    rw [hUeq]; exact axis_cap86 Crt (word M) out.helper_mem ax⟩, hout⟩
  intro γ hγ H hH
  have hfit : helperCutoff k M.overhead.toNat + 2 * M.overhead.toNat * helperReserve k < s.m * 179497 := by
    rw [hm]; exact helper_cutoff_fit k lo (hi.trans (by decide))
  exact contact_at_mark F Crt noPole residues (hle hH) hfit γ hγ


structure AxisSlot88 {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (P : Ext → Jet) (ax : Fin 2) (x : ℕ) where
  V : Submodule FX Jet
  full : Prepared P allShape allCopies V Profile.axisShape
  contact : ∀ γ ∈ Γ, ∀ H ∈ V,
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) 81 H
  free_ax : (axisRowMap ax (full.free (.inr ax))).degreeOf 0 ≤ axBox (.inr ax) ax
  helper_ax : (axisRowMap ax full.helper).degreeOf 0 ≤ x
  helper_cap : RowCaps full.helper Profile.axisShape

def AxisSlot88.fixed {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {P : Ext → Jet} {ax : Fin 2} {x : ℕ} (a : AxisSlot88 F P ax x) :
    FixedPart (a.full.helper ^ 3) Profile.axisPower :=
  Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ a.full.helper_ne)
    (a.full.moving_caps (.inr ax)))

structure Rows (prof : Profile) {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  valid : prof.Valid
  source : Ext → Jet
  slot : ∀ k : Fin 5, HelperSlot F source (prof.helperShape k) (helperReserve k)
  contact : ∀ i γ, γ ∈ Γ → (∀ k : Fin 5, jetAt (slot k).out.exception (M.label γ) (F.scalar γ) ≠ 0) →
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) ((slot (helperIdx i)).out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) ((slot (helperIdx i)).out.helper ^ copies i)
  fixedFree : ∀ i, FixedPart ((slot (helperIdx i)).out.free i) (freeShape i)
  axis : ∀ ax, AxisSlot88 F source ax prof.xLimit
  auxContact : ∀ ax γ, γ ∈ Γ → (∀ k : Fin 5, jetAt (slot k).out.exception (M.label γ) (F.scalar γ) ≠ 0) →
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) 243 ((axis ax).full.free (.inr ax))
  fixedAux : ∀ ax, FixedPart ((axis ax).full.free (.inr ax)) Profile.auxShape
  same89 : ∀ ax, (axis ax).full.exception = (slot 4).out.exception
  lo89 : 2401 ≤ M.overhead.toNat
  hi89 : M.overhead.toNat ≤ 2703
  noPole89 : ∀ j i, (D.block j).eval (nodeL i) ≠ 0
  res89 : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)
  key89 : ∀ j:Fin 5, prof.usesTier j → prof.helperShape j = (Layer89.deck j (prof.tr j)).shape ∧
      Layer89.Key Crt (word M) j (prof.tr j) (slot j).out.exception

def Rows.fixedMoving {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) (i : Fin 25) :
    FixedPart ((R.slot (helperIdx i)).out.helper ^ copies i) (prof.movingShape i) :=
  Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ (R.slot (helperIdx i)).out.helper_ne)
    ((R.slot (helperIdx i)).out.moving_caps i))

def Rows.ofSlots (prof : Profile) (valid : prof.Valid)
    {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Ext → Jet)
    (hPcontact : ∀ i γ, γ ∈ Γ →
      Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (allReserve i + 1) (P i))
    (slot : ∀ k : Fin 5, HelperSlot F P (prof.helperShape k) (helperReserve k))
    (axis : ∀ ax, AxisSlot88 F P ax prof.xLimit)
    (same : ∀ ax, (axis ax).full.exception = (slot 4).out.exception)
    (lo89 : 2401 ≤ M.overhead.toNat)
    (hi89 : M.overhead.toNat ≤ 2703)
    (noPole89 : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res89 : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (key89 : ∀ j:Fin 5, prof.usesTier j → prof.helperShape j = (Layer89.deck j (prof.tr j)).shape ∧
      Layer89.Key Crt (word M) j (prof.tr j) (slot j).out.exception) :
    Rows prof F Crt where
  same89 := same
  lo89 := lo89
  hi89 := hi89
  noPole89 := noPole89
  res89 := res89
  key89 := key89
  valid := valid
  source := P
  slot := slot
  contact := by
    intro i γ mem regular
    let k := helperIdx i
    refine (slot k).out.contacts i _ (RingHom.ker_isPrime _) ?_
      (reserve i + 1) (helperReserve k + 1) (copies_fit i) (hPcontact (.inl i) γ mem)
      ((slot k).contact γ mem)
    intro van
    apply regular k
    simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp van
  fixedFree := fun i =>
    Classical.choice (K1_14_2_2_1.proof _ _ ((slot (helperIdx i)).out.free_ne i)
      ((slot (helperIdx i)).out.free_caps i))
  axis := axis
  auxContact := by
    intro ax γ mem regular
    refine ((axis ax).full.contacts (.inr ax) _ (RingHom.ker_isPrime _) ?_ 243 81
      (by change 243 ≤ 3 * 81; decide) (hPcontact (.inr ax) γ mem) ((axis ax).contact γ mem)).1
    intro van
    apply regular 4
    rw [same ax] at van
    simpa only [HelperSlot.out,K1_14_2.eval_toJet] using RingHom.mem_ker.mp van
  fixedAux := fun ax =>
    Classical.choice (K1_14_2_2_1.proof _ _ ((axis ax).full.free_ne (.inr ax))
      ((axis ax).full.free_caps (.inr ax)))
/-- Free-bank contact directly from `WideData.free_rows`. -/
theorem free_rows_with_contact {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ P : Ext → Jet,
      (∀ i, P i ≠ 0) ∧
      (∀ i, RowCaps (P i) (allShape i)) ∧
      (∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ axBox i ax) ∧
      (∀ i γ, γ ∈ Γ →
        Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (allReserve i + 1) (P i)) := by
  choose P inside nz using Koala6978.Band78A1.Wide.free_rect_rows Crt (word M) lo hi
  have hEv : ∀ i, P i ∈ evaluated Crt (word M) (allShape i) (allCutoff M.overhead.toNat i) :=
    fun i => KoalaRect.rectEvaluated_le Crt (word M) _ _ _ (inside i)
  refine ⟨P, nz, fun i => evaluated_shape Crt (word M) (hEv i),
    fun i ax => axis_cap86 Crt (word M) (inside i) ax, fun i γ mem => ?_⟩
  exact contact_at_mark F Crt noPole residues (hEv i) (allFit i lo hi) γ mem

theorem HelperSlot.ofRawUnit {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Ext → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (allShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ axBox i ax)
    (k : Fin 5)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hno : ∀ Q : Jet, ¬ Common (Helper5.helperSub Crt (word M) k) Q) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = 1 := by
  have hiAll : M.overhead.toNat ≤ 34105 := hi.trans (by decide)
  let V := Helper5.helperSub Crt (word M) k
  have hle : V ≤ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _
  have havoid : ∀ i H, Irreducible H → H ∣ P i → 0 < H.natDegree → K1_14_2.UsesSeed H →
      ∃ R ∈ V, ¬ H ∣ R := by
    intro _ H irr _ pos seed; by_contra! all; exact hno H ⟨irr, pos, seed, all⟩
  obtain ⟨H, hmem, hne, hnoMove⟩ := HelperPrefix.one_helper P allCopies V
    (helper_rect_nonzero k Crt (word M) lo hi) nz havoid
  let out : Prepared P allShape allCopies V (helperBank k).shape :=
    ⟨1, Or.inl rfl, P, H, hmem, hne, nz, fun i => ⟨0, by simp⟩, pcaps,
     fun i => PrefixRows.power_caps hne (evaluated_shape Crt (word M) (hle hmem)) (allCopies i),
     hnoMove, fun i J _ _ r a fit hp hc => ⟨hp, DifferentialContact.native_power (hc H hmem) fit⟩⟩
  refine ⟨⟨V, out, fun γ hγ _ hH => contact_at_mark F Crt noPole residues (hle hH)
    (helper_cutoff_fit k lo hiAll) γ hγ, free_ax_of_prepared out nz pax,
    fun ax => axis_cap86 Crt (word M) hmem ax⟩, rfl⟩

theorem HelperSlot.ofRawKnown {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Ext → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (allShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ axBox i ax)
    (k : Fin 5) {G : Jet}
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (known : Common (Helper5.helperSub Crt (word M) k) G) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = G := by
  have hiAll : M.overhead.toNat ≤ 34105 := hi.trans (by decide)
  let V := Helper5.helperSub Crt (word M) k
  have hle : V ≤ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _
  obtain ⟨out, hout⟩ := Prefix6969KnownHelper.prepare_known P allShape allCopies V
    (helperBank k).shape known nz pcaps (helper_rect_nonzero k Crt (word M) lo hi)
    (fun _ hH => evaluated_shape Crt (word M) (hle hH))
    (fun _ _ c₁ c₂ cop => helper_rect_not_two k Crt (word M) lo hi c₁.1 c₂.1 cop
      c₁.2.1 c₂.2.1 c₁.2.2.1 c₂.2.2.1 c₁.2.2.2 c₂.2.2.2)
  exact ⟨⟨V, out, fun γ hγ _ hH => contact_at_mark F Crt noPole residues (hle hH)
    (helper_cutoff_fit k lo hiAll) γ hγ, free_ax_of_prepared out nz pax,
    fun ax => axis_cap86 Crt (word M) out.helper_mem ax⟩, hout⟩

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


end
end Koala6978.Band78A1.WideShrink


