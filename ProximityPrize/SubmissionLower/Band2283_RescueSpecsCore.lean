import ProximityPrize.SubmissionLower.Band2283_NormalMerge

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Computable Rescue Certificate Verifier & 29-Book Unified Closer (`Band2283_RescueSpecs`)

1. **Computable `NormalSpec` & `EarlySpec`**: mirrors `Prefix6969Rescue.Invoice` in pure computable
   `Nat`/`Rat` arithmetic so batches of `NormalPiece` and `EarlyPrice` rescue certificates verify in
   milliseconds via `decide +kernel`, with ZERO per-certificate proof boilerplate.
2. **Unified 29-Book Closer (`count_of_fitsAnyBook`)**: dispatches any `(WideShrink.Rows prof, NormalPiece)`
   directly into whichever of the 29 verified books (`3` `OrdinaryClaim` + `14` `MergeBook` + `12`
   `MergeBookExtra`) satisfies `(degCap + eP ≤ mDeg, widCap + vP ≤ mWid, repricedFee ≤ book.fee)`.
-/

namespace Koala6972.Band2283.RescueSpecsCore

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2_2 (weight)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word beforeCuts)
open Koala6972.Band2283.WideShrink (Profile Rows reprice_packet)
open Koala6972.Band2283.NormalMerge (NormalPiece normal_piece_of_rows packet_of_profile_and_piece)
open Koala6972.Band2283.RescueCore (RPlan REarlyPrice earlyTotalCap rescue_card_of_rows widthGuard_of_endpoints)
open Research6970.Height2313.Lower6960.Prefix6969Rescue (graphShape)
open Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice
  (eventCut eventLossWeight eventRunning eventLossLimit eventFee rankB rankJ pivot rankWeight rankRound
   seedRate ordRate incidence)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

/-! ### 1. Computable Mirror of `Prefix6969Rescue.Invoice` -/

abbrev nearLambda : ℚ := ((262144 : ℚ) / 179711) * 133427
abbrev nearMu : ℚ := (262144 - 133427 : ℚ) / (179711 - 133427 : ℚ)
abbrev nearInc : ℚ := 2 * (262144 : ℚ) * 133427 / 179711

private theorem nearLambda_eq : nearLambda = Band.lambda .near := by
  unfold nearLambda Band.lambda Band.last; decide +kernel
private theorem nearMu_eq : nearMu = Band.mu .near := by
  unfold nearMu Band.mu Band.last; decide +kernel
private theorem nearInc_eq : nearInc = incidence := by
  unfold nearInc incidence MarkedAdaptive.price Research6970.Height2313.Lower6960.Prefix6969Rates.endpointDegree
  decide +kernel

def fastSeedRate (u : ℕ) : ℕ := (2 * 262144 * 133427 * u + 179711 - 1) / 179711 + 4

def fastOrdRate (a : ℕ) : ℕ :=
  (2 * 262144 * 133427 * (a - 1) * (179711 - 133427) + (262144 - 133427) * 179711 +
    179711 * (179711 - 133427) - 1) / (179711 * (179711 - 133427)) + 4

private theorem fastSeedRate_eq {u : ℕ} (hu : u ≤ 56) : fastSeedRate u = seedRate u := by
  unfold seedRate; rw [← nearInc_eq]
  interval_cases u <;> decide +kernel

private theorem fastOrdRate_eq {a : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) : fastOrdRate a = ordRate a := by
  unfold ordRate; rw [← nearInc_eq]
  have hmu : Band.mu .near = nearMu := nearMu_eq.symm
  change fastOrdRate a = (nearInc * (a - 1 : ℕ) + Band.mu .near).ceil.toNat + 4
  rw [hmu]
  interval_cases a <;> decide +kernel

def fastDot (w m : Fin 4 → ℚ) : ℚ :=
  w 0 * m 0 + w 1 * m 1 + w 2 * m 2 + w 3 * m 3

private theorem fastDot_eq (w m : Fin 4 → ℚ) : fastDot w m = P1_7_4.dotQ w m := by
  unfold fastDot P1_7_4.dotQ
  simp only [Fin.sum_univ_four]

def fastSumN : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => fastSumN n f + f n

private theorem fastSumN_eq (n : ℕ) (f : ℕ → ℚ) :
    fastSumN n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [fastSumN]
  | succ k ih => rw [fastSumN, Finset.sum_range_succ, ih]

def fastRunning (v : ℕ → Fin 4 → ℚ) : ℕ → Fin 4 → ℚ
  | 0 => fun _ => 0
  | i + 1 => fun k => max (fastRunning v i k) (v i k)

private theorem fastRunning_eq (v : ℕ → Fin 4 → ℚ) (n : ℕ) :
    fastRunning v n = P1_7_4.running v n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext j
    simp only [fastRunning, P1_7_4.running, ih]

def fastWeightedBill (n : ℕ) (v cap : ℕ → Fin 4 → ℚ) : ℚ :=
  fastSumN n (fun i => fastDot (fun k => fastRunning v (i + 1) k - fastRunning v i k) (cap i))

private theorem fastWeightedBill_eq (n : ℕ) (v cap : ℕ → Fin 4 → ℚ) :
    fastWeightedBill n v cap = P1_7_4.weightedBill n v cap := by
  unfold fastWeightedBill P1_7_4.weightedBill
  rw [fastSumN_eq]
  apply Finset.sum_congr rfl; intro i _
  rw [← fastDot_eq]
  congr 1; funext k; simp only [fastRunning_eq]

def fastBeforeCuts (x : P1_7_4.Mass) (f : ℕ → P1_7_4.Mass) : ℕ → P1_7_4.Mass
  | 0 => x
  | i + 1 => f i

private theorem fastBeforeCuts_eq (x : P1_7_4.Mass) (f : ℕ → P1_7_4.Mass) :
    fastBeforeCuts x f = beforeCuts x f := by
  funext n; cases n <;> rfl

def stageBank (stages : List (P1_7.Bank × ℕ)) (i : ℕ) : P1_7.Bank :=
  (stages.getD i (stages.headD ⟨⟨⟨0,0,0,0⟩,0,0⟩,0⟩)).1

def stageRes (stages : List (P1_7.Bank × ℕ)) (i : ℕ) : ℕ :=
  (stages.getD i (stages.headD ⟨⟨⟨0,0,0,0⟩,0,0⟩,0⟩)).2

def fastInitCap (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) : Fin 4 → ℕ :=
  pairCap (graphShape a s) (stageBank stages 0).shape

def fastHistory (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) : ℕ → Fin 4 → ℚ
  | 0 => fun k => (fastInitCap stages a s k : ℚ)
  | i + 1 =>
    if i + 1 < stages.length then
      fun k => min (fastHistory stages a s i k)
        ((pairCap (graphShape a s) (stageBank stages (i + 1)).shape k : ℚ) /
          ((stageRes stages (i + 1) + 1 : ℕ) : ℚ))
    else fastHistory stages a s i

def fastCutShape (stages : List (P1_7.Bank × ℕ)) (i : ℕ) : Shape :=
  if i + 1 < stages.length then (stageBank stages (i + 1)).shape else ⟨0, 0, 0, 0⟩

def fastNormalShape (stages : List (P1_7.Bank × ℕ)) (i : ℕ) : Shape :=
  if i + 1 < stages.length then fastCutShape stages i else ⟨3000, 4184, 900, 530820⟩

def fastRankWeight (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) (τ scale : ℚ) : Fin 4 → ℚ :=
  let rB : ℚ := (fastInitCap stages a s 2 + 2 : ℕ)
  let rJ : ℚ := (fastInitCap stages a s 1 + 1 : ℕ)
  let piv : ℚ := min (scale * rJ) (τ * rB)
  ![0, 4 * nearLambda * rB * τ + nearMu - 4 * nearLambda * piv,
    4 * nearLambda * rJ * (1 - τ) + rB, 0]

def fastRankRound (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) (τ scale : ℚ) : ℚ :=
  let rB : ℚ := (fastInitCap stages a s 2 + 2 : ℕ)
  let rJ : ℚ := (fastInitCap stages a s 1 + 1 : ℕ)
  let piv : ℚ := min (scale * rJ) (τ * rB)
  let rw := fastRankWeight stages a s τ scale
  rw 1 + 2 * rw 2 + 2 * nearLambda * piv ^ 2 + 1

def fastEventCut (shape : ℕ → Shape) (fee : Fin 3) (i : ℕ) : Fin 4 → ℚ :=
  fun k => (weight (shape i) fee k : ℚ)

def fastEventLossWeight (shape : ℕ → Shape) (a s : ℕ) (i : ℕ) : Fin 4 → ℚ :=
  fun k => (fastSeedRate s : ℚ) * fastEventCut shape 0 i k +
    (fastOrdRate a : ℚ) * fastEventCut shape 1 i k

def fastEventRunning (stages : List (P1_7.Bank × ℕ)) (steps : ℕ) (shape : ℕ → Shape)
    (a s : ℕ) (τ scale : ℚ) : Fin 4 → ℚ :=
  fastRunning (fastBeforeCuts (fastRankWeight stages a s τ scale) (fastEventLossWeight shape a s))
    (steps + 1)

def fastEventLossLimit (stages : List (P1_7.Bank × ℕ)) (steps : ℕ) (shape : ℕ → Shape)
    (a s : ℕ) (τ scale : ℚ) : ℚ :=
  fastWeightedBill (steps + 1)
    (fastBeforeCuts (fastRankWeight stages a s τ scale) (fastEventLossWeight shape a s))
    (fastBeforeCuts (fun k => (fastInitCap stages a s k : ℚ)) (fastHistory stages a s)) +
  fastWeightedBill steps (fastEventCut shape 0) (fastHistory stages a s) +
  fastRankRound stages a s τ scale

def fastPtBill (stages : List (P1_7.Bank × ℕ)) (steps : ℕ) (shape : ℕ → Shape) (a s : ℕ) : ℚ :=
  fastWeightedBill steps (fastEventCut shape 2) (fun _ k => (fastInitCap stages a s k : ℚ))

def fastFixedTail (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) : ℕ :=
  ((p + 1) * fastInitCap stages a s 2 + fastInitCap stages a s 3) +
    fastInitCap stages a s 0 + (2 * a - 1) * ((p + 1) * s)

/-! ### 2. Computable `NormalSpec` & `EarlySpec` Structures and Soundness -/

def stageValid (st : P1_7.Bank × ℕ) : Bool :=
  decide (st.2 < K1.p) &&
  decide (st.1.shape.J ≤ st.1.shape.B) &&
  decide (st.1.shape.B * (131071 - 2283) < st.1.shape.m * 179711 - 2 * 2315 * st.2)

def planHeaderOk (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) : Bool :=
  decide (0 < stages.length) &&
  decide (stageRes stages 0 = 0) &&
  stages.all stageValid &&
  decide (2 ≤ a) && decide (a ≤ 7) &&
  decide (0 < s) && decide (s ≤ 56) &&
  decide ((2 * a - 1) * s < K1.p) &&
  decide (fastInitCap stages a s 0 < K1.p) &&
  decide (fastInitCap stages a s 1 < K1.p) &&
  decide (fastInitCap stages a s 2 < K1.p) &&
  decide (fastInitCap stages a s 3 < K1.p) &&
  decide (fastInitCap stages a s 2 + 2 < K1.p)

structure NormalSpec where
  stages : List (P1_7.Bank × ℕ)
  a : ℕ
  s : ℕ
  fee : ℕ
  lossCap : ℕ
  ptCap : ℕ
  eStop : ℕ
  vStop : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

def NormalSpec.ok (sp : NormalSpec) : Bool :=
  let τ : ℚ := (sp.τNum : ℚ) / (sp.τDen : ℚ)
  let sc : ℚ := (sp.scaleNum : ℚ) / (sp.scaleDen : ℚ)
  let n := sp.stages.length
  let sh := fastNormalShape sp.stages
  let run := fastEventRunning sp.stages n sh sp.a sp.s τ sc
  let hist := fastHistory sp.stages sp.a sp.s
  planHeaderOk sp.stages sp.a sp.s &&
  decide (0 < sp.τDen) && decide (sp.τNum ≤ sp.τDen) && decide (0 < sp.scaleDen) &&
  decide (fastEventLossLimit sp.stages n sh sp.a sp.s τ sc ≤ (sp.lossCap : ℚ)) &&
  decide (fastPtBill sp.stages n sh sp.a sp.s ≤ (sp.ptCap : ℚ)) &&
  decide (sp.lossCap + sp.ptCap + fastFixedTail sp.stages sp.a sp.s ≤ sp.fee) &&
  decide ((0 : ℚ) ≤ run 0) && decide ((0 : ℚ) ≤ run 1) &&
  decide ((0 : ℚ) ≤ run 2) && decide ((0 : ℚ) ≤ run 3) &&
  decide (hist (n - 1) 0 < (sp.eStop + 1 : ℚ)) &&
  decide (hist (n - 1) 1 < (sp.vStop + 1 : ℚ))

structure EarlySpec where
  stages : List (P1_7.Bank × ℕ)
  a : ℕ
  s : ℕ
  stop : ℕ
  fee : ℕ
  lossCap : ℕ
  ptCap : ℕ
  c0 : ℕ
  c1 : ℕ
  eStop : ℕ
  vStop : ℕ
  totalCap : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

def EarlySpec.ok (sp : EarlySpec) : Bool :=
  let τ : ℚ := (sp.τNum : ℚ) / (sp.τDen : ℚ)
  let sc : ℚ := (sp.scaleNum : ℚ) / (sp.scaleDen : ℚ)
  let sh := fastCutShape sp.stages
  let run := fastEventRunning sp.stages sp.stop sh sp.a sp.s τ sc
  let hist := fastHistory sp.stages sp.a sp.s
  let sw := (2 * 262144 * 133386 * sp.s + 179711 - 1) / 179711 + 4
  let ow := ((2 * 262144 * 133386 * (sp.a - 1) * (179711 - 133386) +
      (262144 - 133386) * 179711) + 179711 * (179711 - 133386) - 1) /
      (179711 * (179711 - 133386)) + 4
  planHeaderOk sp.stages sp.a sp.s &&
  decide (sp.stop < sp.stages.length) &&
  decide (0 < sp.τDen) && decide (sp.τNum ≤ sp.τDen) && decide (0 < sp.scaleDen) &&
  decide (fastEventLossLimit sp.stages sp.stop sh sp.a sp.s τ sc ≤ (sp.lossCap : ℚ)) &&
  decide (fastPtBill sp.stages sp.stop sh sp.a sp.s ≤ (sp.ptCap : ℚ)) &&
  decide (sp.lossCap + sp.ptCap + fastFixedTail sp.stages sp.a sp.s ≤ sp.fee) &&
  decide ((sp.c0 : ℚ) ≤ run 0) && decide ((sp.c1 : ℚ) ≤ run 1) &&
  decide ((0 : ℚ) ≤ run 2) && decide ((0 : ℚ) ≤ run 3) &&
  decide (hist sp.stop 0 < (sp.eStop + 1 : ℚ)) &&
  decide (hist sp.stop 1 < (sp.vStop + 1 : ℚ)) &&
  decide (sp.fee + (sw ^ 2 - sp.c0) * sp.eStop + (2 * sw * ow - sp.c1) * sp.vStop ≤ sp.totalCap)

section Soundness
noncomputable section
open scoped Classical

private theorem getD_eq_get {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

private theorem ceil_toNat_le {q : ℚ} {n : ℕ} (h : q ≤ (n : ℚ)) : q.ceil.toNat ≤ n := by
  have h1 : q.ceil ≤ (n : ℤ) := Rat.ceil_le_iff.mpr (by exact_mod_cast h)
  omega

private def mkPlan (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos : 0 < stages.length) (hr0 : stageRes stages 0 = 0)
    (hall : ∀ st ∈ stages, stageValid st = true)
    (ha2 : 2 ≤ a)
    (hinit : ∀ k : Fin 4, fastInitCap stages a s k < K1.p) : RPlan where
  count := stages.length
  positive := hpos
  primeShape := graphShape a s
  bank i := stageBank stages i.val
  reserve i := stageRes stages i.val
  reserve_zero := hr0
  reserve_small i := by
    have hm : stages[i.val]'i.isLt ∈ stages := List.getElem_mem i.isLt
    have hv := hall _ hm
    simp only [stageValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have heq : stageRes stages i.val = (stages[i.val]'i.isLt).2 := by
      unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    rw [heq]; exact hv.1.1
  prime_fit := by unfold graphShape; dsimp; omega
  stage_fit i := by
    have hm : stages[i.val]'i.isLt ∈ stages := List.getElem_mem i.isLt
    have hv := hall _ hm
    simp only [stageValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have heq : stageBank stages i.val = (stages[i.val]'i.isLt).1 := by
      unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    rw [heq]; exact hv.1.2
  initial_small k := hinit k
  degree := a
  slopeFloor := 1
  physicalFloor := 0
  seedFloor := 1

private theorem mkPlan_history_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) :
    (mkPlan stages a s hpos hr0 hall ha2 hinit).history = fastHistory stages a s := by
  funext n
  induction n with
  | zero => rfl
  | succ i ih =>
    funext k
    unfold Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.history fastHistory
    by_cases h : i + 1 < stages.length
    · have h' : i + 1 < (mkPlan stages a s hpos hr0 hall ha2 hinit).count := h
      rw [dite_eq_left h', ite_eq_left h, ih]; rfl
    · have h' : ¬ i + 1 < (mkPlan stages a s hpos hr0 hall ha2 hinit).count := h
      rw [dite_eq_right h', ite_eq_right h, ih]

private theorem mkPlan_cutShape_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) :
    (mkPlan stages a s hpos hr0 hall ha2 hinit).cutShape = fastCutShape stages := by
  funext i
  change (if hi : i + 1 < stages.length then (stageBank stages (i + 1)).shape else ⟨0, 0, 0, 0⟩) =
    (if i + 1 < stages.length then (stageBank stages (i + 1)).shape else ⟨0, 0, 0, 0⟩)
  split_ifs <;> rfl

private theorem mkPlan_normalShape_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) :
    (mkPlan stages a s hpos hr0 hall ha2 hinit).normalShape = fastNormalShape stages := by
  funext i
  unfold Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.normalShape fastNormalShape
  rw [mkPlan_cutShape_eq]
  change (if i + 1 < stages.length then fastCutShape stages i else ⟨3000, 4184, 900, 530820⟩) = _
  rfl

private theorem mkPlan_rankWeight_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) (τ scale : ℚ) :
    rankWeight (mkPlan stages a s hpos hr0 hall ha2 hinit) τ scale =
      fastRankWeight stages a s τ scale := by
  unfold rankWeight fastRankWeight pivot rankB rankJ
  simp only [← nearLambda_eq, ← nearMu_eq, mkPlan,
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.initialCap,
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.first, fastInitCap]

private theorem mkPlan_rankRound_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) (τ scale : ℚ) :
    rankRound (mkPlan stages a s hpos hr0 hall ha2 hinit) τ scale =
      fastRankRound stages a s τ scale := by
  unfold rankRound fastRankRound
  rw [mkPlan_rankWeight_eq]
  unfold pivot rankB rankJ
  simp only [← nearLambda_eq, mkPlan,
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.initialCap,
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.first, fastInitCap]

private theorem mkPlan_eventLossWeight_eq (shape : ℕ → Shape) {a s : ℕ}
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs56 : s ≤ 56) :
    eventLossWeight shape a s = fastEventLossWeight shape a s := by
  funext i k
  unfold eventLossWeight fastEventLossWeight eventCut fastEventCut
  rw [fastSeedRate_eq hs56, fastOrdRate_eq ha2 ha7]

private theorem mkPlan_eventRunning_eq (stages : List (P1_7.Bank × ℕ)) (steps : ℕ)
    (shape : ℕ → Shape) {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs56 : s ≤ 56)
    (hpos hr0 hall hinit) (τ scale : ℚ) :
    eventRunning (mkPlan stages a s hpos hr0 hall ha2 hinit) steps shape a s τ scale =
      fastEventRunning stages steps shape a s τ scale := by
  unfold eventRunning fastEventRunning
  rw [fastRunning_eq, fastBeforeCuts_eq, mkPlan_rankWeight_eq, mkPlan_eventLossWeight_eq shape ha2 ha7 hs56]

private theorem mkPlan_eventLossLimit_eq (stages : List (P1_7.Bank × ℕ)) (steps : ℕ)
    (shape : ℕ → Shape) {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs56 : s ≤ 56)
    (hpos hr0 hall hinit) (τ scale : ℚ) :
    eventLossLimit (mkPlan stages a s hpos hr0 hall ha2 hinit) steps shape
        (mkPlan stages a s hpos hr0 hall ha2 hinit).history a s τ scale =
      fastEventLossLimit stages steps shape a s τ scale := by
  unfold eventLossLimit fastEventLossLimit
  rw [fastWeightedBill_eq, fastWeightedBill_eq, fastBeforeCuts_eq, fastBeforeCuts_eq,
    mkPlan_rankWeight_eq, mkPlan_rankRound_eq, mkPlan_history_eq,
    mkPlan_eventLossWeight_eq shape ha2 ha7 hs56]
  rfl

/-- **Universal `NormalPiece` constructor from ANY kernel-checked `NormalSpec`!** -/
theorem normal_piece_of_spec {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (sp : NormalSpec) (hok : sp.ok = true)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (hjd : jetDegree G ≤ sp.a) (hsd : seedDegree G ≤ sp.s)
    (hrows : ∀ st ∈ sp.stages,
      ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179711 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt
      (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)) sp.fee sp.eStop sp.vStop) := by
  unfold NormalSpec.ok planHeaderOk at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hpos, hr0, hall, ha2, ha7, hs0, hs56, hchar,
    hi0, hi1, hi2, hi3, hrb, htden, htnum, hsden, hloss, hpt, hfee,
    hr0q, hr1q, hr2q, hr3q, heStop, hvStop⟩ := hok
  have hinit : ∀ k : Fin 4, fastInitCap sp.stages sp.a sp.s k < K1.p := by
    intro k; fin_cases k <;> assumption
  let plan := mkPlan sp.stages sp.a sp.s hpos hr0 hall ha2 hinit
  let τ : ℚ := (sp.τNum : ℚ) / (sp.τDen : ℚ)
  let sc : ℚ := (sp.scaleNum : ℚ) / (sp.scaleDen : ℚ)
  have ht0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht1 : τ ≤ 1 := (div_le_one (by exact_mod_cast htden)).mpr (by exact_mod_cast htnum)
  have hloss' : (eventLossLimit plan plan.count plan.normalShape plan.history sp.a sp.s τ sc).ceil.toNat ≤
      sp.lossCap := by
    apply ceil_toNat_le
    change eventLossLimit plan sp.stages.length plan.normalShape plan.history sp.a sp.s τ sc ≤ _
    rw [mkPlan_normalShape_eq, mkPlan_eventLossLimit_eq _ _ _ ha2 ha7 hs56]
    exact hloss
  have hpt' : (P1_7_4.weightedBill plan.count (eventCut plan.normalShape 2)
      (fun _ k => (plan.initialCap k : ℚ))).ceil.toNat ≤ sp.ptCap := by
    apply ceil_toNat_le
    change P1_7_4.weightedBill sp.stages.length (eventCut plan.normalShape 2)
      (fun _ k => (fastInitCap sp.stages sp.a sp.s k : ℚ)) ≤ _
    rw [mkPlan_normalShape_eq, ← fastWeightedBill_eq]
    exact hpt
  have hfee' : eventFee plan plan.count plan.normalShape plan.history sp.a sp.s τ sc ≤ sp.fee := by
    unfold eventFee
    have htail : ((p + 1) * plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 +
        (2 * sp.a - 1) * ((p + 1) * sp.s) = fastFixedTail sp.stages sp.a sp.s := rfl
    omega
  have hcred : ∀ k : Fin 4, (0 : ℚ) ≤ eventRunning plan plan.count plan.normalShape sp.a sp.s τ sc k := by
    intro k
    change (0 : ℚ) ≤ eventRunning plan sp.stages.length plan.normalShape sp.a sp.s τ sc k
    rw [mkPlan_normalShape_eq, mkPlan_eventRunning_eq _ _ _ ha2 ha7 hs56]
    fin_cases k <;> assumption
  have he' : plan.history (plan.count - 1) 0 < (sp.eStop + 1 : ℚ) := by
    rw [mkPlan_history_eq]; exact heStop
  have hv' : plan.history (plan.count - 1) 1 < (sp.vStop + 1 : ℚ) := by
    rw [mkPlan_history_eq]; exact hvStop
  have hwide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179711 M.overhead.toNat (plan.reserve i) := by
    intro i
    have hm : sp.stages[i.val]'i.isLt ∈ sp.stages := List.getElem_mem i.isLt
    have hv := hall _ hm
    simp only [stageValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hb : plan.bank i = (sp.stages[i.val]'i.isLt).1 := by
      change stageBank sp.stages i.val = _; unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    have hr : plan.reserve i = (sp.stages[i.val]'i.isLt).2 := by
      change stageRes sp.stages i.val = _; unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    rw [hb, hr]
    exact widthGuard_of_endpoints _ _ _ lo hi hv.2
  have hrows' : ∀ i : Fin plan.count,
      ∃ Q ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i), ¬ G ∣ Q := by
    intro i
    have hm : sp.stages[i.val]'i.isLt ∈ sp.stages := List.getElem_mem i.isLt
    have hb : plan.bank i = (sp.stages[i.val]'i.isLt).1 := by
      change stageBank sp.stages i.val = _; unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    have hr : plan.reserve i = (sp.stages[i.val]'i.isLt).2 := by
      change stageRes sp.stages i.val = _; unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    simpa only [Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.cutoff,
      Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.top, hb, hr] using hrows _ hm
  exact normal_piece_of_rows F Crt plan sp.a sp.s sp.fee sp.eStop sp.vStop τ sc
    ha2 hs0 hchar rfl ht0 ht1 hrb hfee' hcred he' hv' hi noPole residues
    prime slope hjd hsd hwide hrows'

/-- **Universal `EarlyPrice` cardinality bound from ANY kernel-checked `EarlySpec`!** -/
theorem early_card_of_spec {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (sp : EarlySpec) (hok : sp.ok = true)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (hjd2 : 2 ≤ jetDegree G)
    (hjd : jetDegree G ≤ sp.a) (hsd : seedDegree G ≤ sp.s)
    (hrows : ∀ st ∈ sp.stages,
      ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179711 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) :
    (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ sp.totalCap := by
  unfold EarlySpec.ok planHeaderOk at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hpos, hr0, hall, ha2, ha7, hs0, hs56, hchar,
    hi0, hi1, hi2, hi3, hrb, hstop, htden, htnum, hsden, hloss, hpt, hfee,
    hr0q, hr1q, hr2q, hr3q, heStop, hvStop, htot⟩ := hok
  have hinit : ∀ k : Fin 4, fastInitCap sp.stages sp.a sp.s k < K1.p := by
    intro k; fin_cases k <;> assumption
  let plan := mkPlan sp.stages sp.a sp.s hpos hr0 hall ha2 hinit
  let τ : ℚ := (sp.τNum : ℚ) / (sp.τDen : ℚ)
  let sc : ℚ := (sp.scaleNum : ℚ) / (sp.scaleDen : ℚ)
  let x : REarlyPrice := ⟨sp.a, sp.s, sp.stop, τ, sc, ![sp.c0, sp.c1, 0, 0], sp.fee⟩
  have ht0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht1 : τ ≤ 1 := (div_le_one (by exact_mod_cast htden)).mpr (by exact_mod_cast htnum)
  have hloss' : (eventLossLimit plan sp.stop plan.cutShape plan.history sp.a sp.s τ sc).ceil.toNat ≤
      sp.lossCap := by
    apply ceil_toNat_le
    rw [mkPlan_cutShape_eq, mkPlan_eventLossLimit_eq _ _ _ ha2 ha7 hs56]
    exact hloss
  have hpt' : (P1_7_4.weightedBill sp.stop (eventCut plan.cutShape 2)
      (fun _ k => (plan.initialCap k : ℚ))).ceil.toNat ≤ sp.ptCap := by
    apply ceil_toNat_le
    change P1_7_4.weightedBill sp.stop (eventCut plan.cutShape 2)
      (fun _ k => (fastInitCap sp.stages sp.a sp.s k : ℚ)) ≤ _
    rw [mkPlan_cutShape_eq, ← fastWeightedBill_eq]
    exact hpt
  have hfee' : x.calculatedFee plan .near ≤ x.fee := by
    change eventFee plan sp.stop plan.cutShape plan.history sp.a sp.s τ sc ≤ sp.fee
    unfold eventFee
    have htail : ((p + 1) * plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 +
        (2 * sp.a - 1) * ((p + 1) * sp.s) = fastFixedTail sp.stages sp.a sp.s := rfl
    omega
  have hret : ∀ k : Fin 4, (x.credit k : ℚ) ≤ x.running plan .near k := by
    intro k
    change ((![sp.c0, sp.c1, 0, 0] k : ℕ) : ℚ) ≤ eventRunning plan sp.stop plan.cutShape sp.a sp.s τ sc k
    rw [mkPlan_cutShape_eq, mkPlan_eventRunning_eq _ _ _ ha2 ha7 hs56]
    fin_cases k <;> simpa using ‹_›
  have hcert : x.Valid plan .near :=
    ⟨hstop, ha2, hs0, hchar, rfl, rfl, ht0, ht1, hrb, hfee', hret⟩
  have he' : plan.history x.stop 0 < (sp.eStop + 1 : ℚ) := by
    rw [mkPlan_history_eq]; exact heStop
  have hv' : plan.history x.stop 1 < (sp.vStop + 1 : ℚ) := by
    rw [mkPlan_history_eq]; exact hvStop
  have hwide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179711 M.overhead.toNat (plan.reserve i) := by
    intro i
    have hm : sp.stages[i.val]'i.isLt ∈ sp.stages := List.getElem_mem i.isLt
    have hv := hall _ hm
    simp only [stageValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hb : plan.bank i = (sp.stages[i.val]'i.isLt).1 := by
      change stageBank sp.stages i.val = _; unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    have hr : plan.reserve i = (sp.stages[i.val]'i.isLt).2 := by
      change stageRes sp.stages i.val = _; unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    rw [hb, hr]
    exact widthGuard_of_endpoints _ _ _ lo hi hv.2
  have hrows' : ∀ i : Fin plan.count,
      ∃ Q ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i), ¬ G ∣ Q := by
    intro i
    have hm : sp.stages[i.val]'i.isLt ∈ sp.stages := List.getElem_mem i.isLt
    have hb : plan.bank i = (sp.stages[i.val]'i.isLt).1 := by
      change stageBank sp.stages i.val = _; unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    have hr : plan.reserve i = (sp.stages[i.val]'i.isLt).2 := by
      change stageRes sp.stages i.val = _; unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    simpa only [Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.cutoff,
      Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.top, hb, hr] using hrows _ hm
  exact rescue_card_of_rows F Crt plan x hcert sp.eStop sp.vStop sp.totalCap he' hv' htot
    hi noPole residues prime slope hjd2 hjd hsd hwide hrows'

end
end Soundness

end Koala6972.Band2283.RescueSpecsCore
