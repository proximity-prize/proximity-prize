import ProximityPrize.SubmissionLower.R6970Height2313Rescue_73
import ProximityPrize.SubmissionLower.R6966ProofNearBook_73

section ZMerged_R6970RescueRankTransfer
set_option Elab.async false
set_option autoImplicit true

namespace Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2 (ODECaps mass)
open P1_7_4 (ODEGuard)
open _root_.Lower6960.Far6969RescueGeometry (Model Family)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Research6970.Height2313.Lower6960.Prefix6969Rates (fixedFee fixed_count)
open scoped Classical BigOperators

noncomputable section

private abbrev rateLambda := Band.lambda .near
private abbrev rateMu := Band.mu .near

def rankBase (plan : Plan) : ℚ :=
  4 * rateLambda * rankB plan * rankJ plan - 2 * rateLambda * (rankJ plan : ℚ)^2 +
    rateMu * rankJ plan + (rankB plan : ℚ)^2 + 1

def rankTransfer (plan : Plan) : ℚ :=
  4 * rateLambda * rankB plan - 2 * rateLambda * rankJ plan

private theorem rank_chord {L μ B₀ J₀ B J s : ℚ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hs : 0 ≤ s)
    (hb : B+s ≤ B₀) (hj : J+s ≤ J₀) (hbox : J₀ ≤ B₀) :
    4*L*B*J - 2*L*J^2 + μ*J + B^2 + 1 + (4*L*B₀-2*L*J₀)*s ≤
      4*L*B₀*J₀ - 2*L*J₀^2 + μ*J₀ + B₀^2 + 1 := by
  have h1 := mul_nonneg (mul_nonneg (show 0 ≤ 4*L by positivity) hJ)
    (show 0 ≤ B₀-s-B by linarith only [hb])
  have h2 := mul_nonneg (mul_nonneg (show 0 ≤ 2*L by positivity)
    (show 0 ≤ J₀-s-J by linarith only [hj]))
    (show 0 ≤ 2*(B₀-s)-(J₀-s)-J by linarith only [hbox,hj])
  have h3 := mul_nonneg (mul_nonneg (show 0 ≤ 2*L by positivity) hs)
    (show 0 ≤ J₀-s by linarith only [hJ,hj])
  have h4 := mul_nonneg hμ (show 0 ≤ J₀-J by linarith only [hj,hs])
  have h5 := mul_nonneg (show 0 ≤ B₀-B by linarith only [hb,hs])
    (show 0 ≤ B₀+B by linarith only [hb,hs,hB])
  nlinarith only [h1,h2,h3,h4,h5]

variable {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
variable {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan}

theorem rank_count_transfer (R : Run F Crt G plan) (hi : M.overhead.toNat ≤ 2377)
    (box : rankJ plan ≤ rankB plan) (small : rankB plan < p) :
    ((rankMarks R).card : ℚ) + rankTransfer plan * (mass R.initial.parents 1 : ℚ) ≤
      rankBase plan := by
  let S := R.initial.rankExit
  let s := mass R.initial.parents 1
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  have merged (k : Fin 4) : mass S k + mass R.initial.parents k ≤ plan.initialCap k := by
    have eq : mass (S ∪ R.initial.parents) k = mass S k + mass R.initial.parents k :=
      sum_union R.initial.disjoint
    rw [← eq]
    exact R.initial.fits k
  have mixed : s ≤ mass R.initial.parents 2 :=
    _root_.Research6969.MixedSectionCredit.mass_le _ (fun I h => (R.initial.parent_geom I h).1)
  have hBm : B ≤ mass S 2 + 2 := max_le (by omega) (by omega)
  have hJm : J ≤ mass S 1 + 1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B+s ≤ rankB plan := by
    unfold rankB
    have h := merged 2
    omega
  have hJ : J+s ≤ rankJ plan := by
    unfold rankJ
    have h := merged 1
    omega
  have hJB : J ≤ B := max_le (by omega) (min_le_right _ _)
  obtain ⟨E, caps, roots⟩ := R.initial.rank_ode
  have degree : E.natDegree ≤ B := by
    have top : E.coeff E.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
    have hn : (E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr top
    exact (Nat.le_add_left _ _).trans ((caps.2.2 _ _ hn).trans (le_max_right _ _))
  have ocaps : ODECaps E B J := ⟨caps.1, (le_min caps.2.1 degree).trans (le_max_right _ _),
    fun j i hz => (caps.2.2 j i hz).trans (le_max_right _ _)⟩
  have guard : ODEGuard B J := ⟨le_max_left _ _, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    hJB, ((Nat.le_add_right B s).trans hB).trans_lt small⟩
  have count : (rankMarks R).card ≤ fixedFee B J :=
    fixed_count F hi guard E ocaps (filter_subset _ _)
      (fun γ hγ => roots γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
  have hL : 0 ≤ rateLambda := by decide +kernel
  have hμ : 0 ≤ rateMu := by decide +kernel
  have lin := HighCore82268JointRank.fixed_fee_linear rateLambda rateMu 1 (J : ℚ)
    hL hμ (by norm_num) le_rfl hJB (le_refl B) (le_refl J)
  have fee : (fixedFee B J : ℚ) ≤ 4*rateLambda*B*J - 2*rateLambda*(J : ℚ)^2 + rateMu*J + (B : ℚ)^2 + 1 := by
    change ((Band.fixedFee .near B J : ℕ) : ℚ) ≤ _
    rw [Band.fixedFee_eq .near B J]
    unfold P1_7_4_3.mix
    dsimp only at lin
    linarith only [lin]
  have bound := rank_chord (B₀ := (rankB plan : ℚ)) (J₀ := (rankJ plan : ℚ)) hL hμ (Nat.cast_nonneg B) (Nat.cast_nonneg J) (Nat.cast_nonneg s)
    (by exact_mod_cast hB) (by exact_mod_cast hJ) (by exact_mod_cast box)
  unfold rankTransfer rankBase
  exact (add_le_add ((Nat.cast_le.mpr count).trans fee) le_rfl).trans bound

end
end Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice

end ZMerged_R6970RescueRankTransfer

section ZMerged_R6970RescueTransferInvoice
set_option Elab.async false
set_option autoImplicit true

namespace Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient)
open K1_14_2_2 (RowCaps mass)
open P1_7_4 (Mass massQ dotQ weightedBill)
open _root_.Lower6960.Far6969RescueGeometry (Model Family)
open scoped BigOperators Classical

noncomputable section

def reducedWeight (rate : ℚ) (w : Mass) (k : Fin 4) : ℚ :=
  if k = 1 then max 0 (w k - rate) else w k

def transferredCredit (plan : Plan) (steps : ℕ) (shape : ℕ → K1_14.Shape)
    (a u : ℕ) (k : Fin 4) : ℚ :=
  P1_7_4.running (fun i => reducedWeight (rankTransfer plan) (eventLossWeight shape a u i))
    steps k + (if k = 1 then rankTransfer plan else 0)

def transferredLossLimit (plan : Plan) (steps : ℕ) (shape : ℕ → K1_14.Shape)
    (capacity : ℕ → Mass) (a u : ℕ) : ℚ :=
  weightedBill steps (fun i => reducedWeight (rankTransfer plan) (eventLossWeight shape a u i))
    capacity + weightedBill steps (eventCut shape 0) capacity + rankBase plan

def transferredFee (plan : Plan) (steps : ℕ) (shape : ℕ → K1_14.Shape)
    (capacity : ℕ → Mass) (a u : ℕ) : ℕ :=
  (transferredLossLimit plan steps shape capacity a u).ceil.toNat +
    (weightedBill steps (eventCut shape 2) (fun _ k => plan.initialCap k)).ceil.toNat +
    ((p+1)*plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 +
    (2*a-1)*((p+1)*u)

private theorem round_card {a : ℕ} {q : ℚ} (bound : (a : ℚ) ≤ q) : a ≤ q.ceil.toNat := by
  have hn : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans hn)

private theorem reduce_dot (rate : ℚ) (w : Mass) (S : Finset (Ideal Ambient)) :
    dotQ w (massQ S) ≤ dotQ (reducedWeight rate w) (massQ S) + rate * massQ S 1 := by
  have bound := mul_le_mul_of_nonneg_right (le_max_right 0 (w 1-rate))
    (P1_7_4.massQ_nonneg S 1)
  simp only [dotQ, Fin.sum_univ_four, reducedWeight] at *
  have h0 : (0 : Fin 4) ≠ 1 := by decide
  have h2 : (2 : Fin 4) ≠ 1 := by decide
  have h3 : (3 : Fin 4) ≠ 1 := by decide
  simp only [h0,h2,h3,ite_false,ite_true] at *
  linarith only [bound]

variable {u₀ deleted} {M : Model u₀ deleted} {Γ} {F : Family M Γ}
variable {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan}
variable {R : Run F Crt G plan} (B : Book R)

private theorem sum_lost_mass (n : ℕ) (hn : n ≤ B.steps) :
    (∑ i∈range n, massQ (B.lost i) 1) + massQ (B.live n) 1 = massQ (B.live 0) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := P1_7_4.massQ_split (B.next n (by omega)) (1 : Fin 4)
    rw [sum_range_succ, add_assoc]
    change _ + (massQ (B.live n \ B.live (n+1)) 1 + massQ (B.live (n+1)) 1) = _
    rw [step]
    exact ih (by omega)

theorem transferred_count {a u : ℕ} (ha : 2 ≤ a) (hu : 0 < u)
    (prime : Prime G) (slope : G.natDegree = 1) (caps : RowCaps G (graphShape a u))
    (small : (2*a-1)*u < p) (hi : M.overhead.toNat ≤ 2377)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
    (box : rankJ plan ≤ rankB plan) (rankSmall : rankB plan < p)
    (credit : Fin 4 → ℕ)
    (retained : ∀ k, (credit k : ℚ) ≤ transferredCredit plan B.steps B.shape a u k) :
    (paid B).card + charge B credit ≤ transferredFee plan B.steps B.shape B.capacity a u := by
  let rebate := rankTransfer plan
  let reduced (i : ℕ) := reducedWeight rebate (lossWeight B a u i)
  have cut (i : ℕ) (hi' : i < B.steps) :
      ((regularCutMarks B i).card : ℚ) ≤ dotQ (reduced i) (massQ (B.lost i)) +
        rebate * massQ (B.lost i) 1 :=
    (curve_count B ha hu slope caps hi roots hi').trans (reduce_dot rebate _ _)
  have cuts := sum_le_sum (fun i (mem : i∈range B.steps) => cut i (mem_range.mp mem))
  rw [sum_add_distrib, ← mul_sum] at cuts
  have lossRail : ((lossMarks B).card : ℚ) ≤ (rankMarks R).card +
      ∑ i∈range B.steps, ((regularCutMarks B i).card : ℚ) := by
    exact_mod_cast (show (lossMarks B).card ≤ (rankMarks R).card +
      ∑ i∈range B.steps, ((regularCutMarks B i).card) from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have rank := rank_count_transfer R hi box rankSmall
  have split := sum_lost_mass B B.steps le_rfl
  rw [B.start] at split
  change (∑ i∈range B.steps, massQ (B.lost i) 1) + massQ B.final 1 =
    (mass R.initial.parents 1 : ℚ) at split
  have paidTransfer :
      rebate * (∑ i∈range B.steps, massQ (B.lost i) 1) +
        rebate * massQ B.final 1 = rebate * (mass R.initial.parents 1 : ℚ) := by
    rw [← mul_add,split]
  have creditBill : (charge B credit : ℚ) ≤
      dotQ (P1_7_4.running reduced B.steps) (massQ B.final) + rebate * massQ B.final 1 := by
    have h : (charge B credit : ℚ) ≤
        dotQ (transferredCredit plan B.steps B.shape a u) (massQ B.final) := by
      unfold charge dotQ massQ
      push_cast
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (retained k) (Nat.cast_nonneg _)
    refine h.trans_eq ?_
    unfold dotQ transferredCredit reduced rebate
    simp only [Fin.sum_univ_four]
    have h0 : (0 : Fin 4) ≠ 1 := by decide
    have h2 : (2 : Fin 4) ≠ 1 := by decide
    have h3 : (3 : Fin 4) ≠ 1 := by decide
    simp only [h0,h2,h3,ite_false,ite_true,add_zero]
    change
      P1_7_4.running reduced B.steps 0 * massQ B.final 0 +
      (P1_7_4.running reduced B.steps 1 + rankTransfer plan) * massQ B.final 1 +
      P1_7_4.running reduced B.steps 2 * massQ B.final 2 +
      P1_7_4.running reduced B.steps 3 * massQ B.final 3 = _
    ring
  have bill := P1_7_4.bill_bound_with_final B.steps reduced B.capacity B.live B.lost
    (fun i hi' => B.next i hi') (fun _ _ => subset_rfl) (fun i hi' => B.bound i hi')
  rw [← Book.final] at bill
  have seedNonneg : 0 ≤ seedLimit B :=
    le_trans (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (seed_bill B)
  have loss : (lossMarks B).card + charge B credit ≤
      (transferredLossLimit plan B.steps B.shape B.capacity a u).ceil.toNat := by
    apply round_card
    push_cast
    change _ ≤ weightedBill B.steps reduced B.capacity + seedLimit B + rankBase plan
    change _ + rebate * _ ≤ _ at rank
    linarith only [lossRail,cuts,rank,paidTransfer,creditBill,bill,seedNonneg]
  have point := round_card (point_bill B)
  have singular : (singularMarks (M:=M) (F:=F) G).card ≤ (2*a-1)*((p+1)*u) :=
    singular_count F prime slope caps small (fun γ hγ => roots γ (mem_filter.mp hγ).1)
      (fun _ hγ => (mem_filter.mp hγ).2)
  have union₀ := card_union_le ((lossMarks B ∪ pointMarks B) ∪ (seedMarks R ∪ ordinateMarks R))
    (singularMarks (M:=M) (F:=F) G)
  have union₁ := card_union_le (lossMarks B ∪ pointMarks B) (seedMarks R ∪ ordinateMarks R)
  have union₂ := card_union_le (lossMarks B) (pointMarks B)
  have union₃ := card_union_le (seedMarks R) (ordinateMarks R)
  have seed := seed_count R
  have ord := ordinate_count R
  unfold paid
  change _ ≤ (transferredLossLimit plan B.steps B.shape B.capacity a u).ceil.toNat +
    (pointLimit B).ceil.toNat + ((p+1)*plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 +
    (2*a-1)*((p+1)*u)
  omega

theorem transferred_normal_event (R : Run F Crt G plan) {a u bound : ℕ}
    (ha : 2 ≤ a) (hu : 0 < u) (prime : Prime G) (slope : G.natDegree = 1)
    (caps : RowCaps G (graphShape a u)) (small : (2*a-1)*u < p)
    (hi : M.overhead.toNat ≤ 2377)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
    (box : rankJ plan ≤ rankB plan) (rankSmall : rankB plan < p)
    (credit : Fin 4 → ℕ)
    (noPole : ∀ j i, (D.block j).eval (K1_14_1.nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, K1_14_1.MarkResidues D (M.label γ) (F.scalar γ))
    (feeFit : transferredFee plan plan.count plan.normalShape plan.history a u ≤ bound)
    (retained : ∀ k, (credit k : ℚ) ≤ transferredCredit plan plan.count plan.normalShape a u k) :
    Nonempty (Event R R.terminal bound credit) := by
  obtain ⟨B, steps, final, shape, capacity⟩ := Book.normal R noPole residues
  refine ⟨B, final, ?_, ?_⟩
  · have h := transferred_count B ha hu prime slope caps small hi roots box rankSmall credit
      (fun k => by rw [steps,shape]; exact retained k)
    rw [steps,shape,capacity] at h
    exact h.trans feeFit
  · intro γ hγ
    rw [← final]
    exact paid_cover B hγ (roots γ hγ)

def realizedCredit (plan : Plan) (a u : ℕ) (credit : Fin 4 → ℕ) (k : Fin 4) : ℕ :=
  min (credit k) ⌊transferredCredit plan plan.count plan.normalShape a u k⌋₊

def creditAdjustment (plan : Plan) (a u : ℕ) (credit : Fin 4 → ℕ) : ℕ :=
  ∑ k, (credit k - realizedCredit plan a u credit k) * ⌊plan.history (plan.count-1) k⌋₊

theorem transferred_normal_event_adjusted (R : Run F Crt G plan) {a u bound : ℕ}
    (ha : 2 ≤ a) (hu : 0 < u) (prime : Prime G) (slope : G.natDegree = 1)
    (caps : RowCaps G (graphShape a u)) (small : (2*a-1)*u < p)
    (hi : M.overhead.toNat ≤ 2377)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
    (box : rankJ plan ≤ rankB plan) (rankSmall : rankB plan < p)
    (credit : Fin 4 → ℕ)
    (noPole : ∀ j i, (D.block j).eval (K1_14_1.nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, K1_14_1.MarkResidues D (M.label γ) (F.scalar γ))
    (feeFit : transferredFee plan plan.count plan.normalShape plan.history a u +
      creditAdjustment plan a u credit ≤ bound)
    (retained : ∀ k, (realizedCredit plan a u credit k : ℚ) ≤
      transferredCredit plan plan.count plan.normalShape a u k) :
    Nonempty (Event R R.terminal bound credit) := by
  obtain ⟨event⟩ := transferred_normal_event R ha hu prime slope caps small hi roots box rankSmall
    (realizedCredit plan a u credit) noPole residues le_rfl retained
  have debt : charge event.book credit ≤ charge event.book (realizedCredit plan a u credit) +
      creditAdjustment plan a u credit := by
    unfold charge creditAdjustment
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have cap : mass event.book.final k ≤ ⌊plan.history (plan.count-1) k⌋₊ := by
      apply Nat.le_floor
      rw [event.final]
      exact Run.mass_terminal R k
    calc
      _ ≤ (realizedCredit plan a u credit k + (credit k - realizedCredit plan a u credit k)) *
          mass event.book.final k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
  refine ⟨event.book,event.final,?_,event.cover⟩
  have paid := event.count
  omega

end
end Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice

end ZMerged_R6970RescueTransferInvoice

section ZMerged_R6970TransferRescuePlan
set_option Elab.async false
set_option autoImplicit true

namespace Research6970.Height2313.Lower6960.Prefix6969Rescue
open _root_.Lower6960 _root_.Research6969
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_2 (UsesSeed toJet)
open K1_14_3 (Surface Parent)
open P1_7_4 (massQ)
open Far6969RescueGeometry (Model Family OnSurface word)
open Research6966
open scoped Classical BigOperators

noncomputable section

structure TransferPrice where
  seed : ℕ
  credit : Fin 4 → ℕ
  fee : ℕ

namespace TransferPrice

def calculatedFee (x : TransferPrice) (plan : Plan) : ℕ :=
  Invoice.transferredFee plan plan.count plan.normalShape plan.history 2 x.seed +
    Invoice.creditAdjustment plan 2 x.seed x.credit

structure Valid (x : TransferPrice) (plan : Plan) : Prop where
  seed_pos : 0 < x.seed
  char : 3*x.seed < p
  graph_shape : plan.primeShape = graphShape 2 x.seed
  slope_floor : plan.slopeFloor = 1
  rank_box : Invoice.rankJ plan ≤ Invoice.rankB plan
  rank_small : Invoice.rankB plan < p
  exact_fee : x.calculatedFee plan ≤ x.fee
  retained : ∀ k, (Invoice.realizedCredit plan 2 x.seed x.credit k : ℚ) ≤
    Invoice.transferredCredit plan plan.count plan.normalShape 2 x.seed k

end TransferPrice

/-- Run the full slope-one rescue schedule, including the proper terminal-bank cut. -/
theorem normal_prefix_transferred {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {plan : Plan} {x : TransferPrice}
    {first : ℕ} (S : plan.Sources first 2377) (cert : x.Valid plan)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G plan.primeShape)
    (degree : plan.degree ≤ jetDegree G) (seed : plan.seedFloor ≤ seedDegree G)
    (physical : plan.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0) :
    ∃ (R : Run F Crt G plan) (B : Book R) (Q : Finset Surface),
      B.final = R.terminal ∧
      (Invoice.paid B).card + Invoice.charge B x.credit ≤ x.fee ∧
      (∀ k, massQ B.final k ≤ plan.history (plan.count-1) k) ∧
      (∀ q∈Q, Parent q ∧ Prefix6969Wide.SurfacePass Crt (word M) q ∧
        G∈q.asIdeal ∧ ∃ J∈B.final, q.asIdeal=J.comap toJet) ∧
      ∀ γ∈Γ, γ∈Invoice.paid B ∨
        (regular G (M.label γ) (F.scalar γ) ∧ ∃ q∈Q, OnSurface F q γ) := by
  obtain ⟨R⟩ := S.run F Crt lo hi noPole residues phys prime
    (le_of_eq (cert.slope_floor.trans slope.symm)) seeded caps degree seed physical
  have geomCaps : RowCaps G (graphShape 2 x.seed) := cert.graph_shape ▸ caps
  obtain ⟨event⟩ := Invoice.transferred_normal_event_adjusted R (le_refl 2) cert.seed_pos prime slope geomCaps cert.char hi roots
    cert.rank_box cert.rank_small x.credit noPole residues cert.exact_fee cert.retained
  let B := event.book
  obtain ⟨surfaces, geom, marked⟩ := Invoice.Book.surfaces B
  refine ⟨R, B, surfaces, event.final, event.count, ?_, ?_, ?_⟩
  · intro k
    show massQ event.book.final k ≤ _
    rw [event.final]
    exact Invoice.Run.mass_terminal R k
  · intro q hq
    obtain ⟨parent, J, mem, origin⟩ := geom q hq
    obtain ⟨pass, inIdeal⟩ := Invoice.Book.terminal_parent B event.final mem origin
    exact ⟨parent, pass, inIdeal, J, mem, origin⟩
  · intro γ mem
    rcases Invoice.Book.paid_or_regular B mem (roots γ mem) with paid | ⟨reg, survivor⟩
    · exact Or.inl paid
    · exact Or.inr ⟨reg, marked γ mem survivor⟩

end
end Research6970.Height2313.Lower6960.Prefix6969Rescue

end ZMerged_R6970TransferRescuePlan
