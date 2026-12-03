import ProximityPrize.SubmissionLower.CP_LightPacketQuadRows
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescueEngine
import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
import ProximityPrize.SubmissionLower.CP_CubicHelperBand07
import ProximityPrize.SubmissionLower.Z6969PoleFast
set_option Elab.async false

-- merge9 module CP_Batch_HelperRescue_ecc510e4ec893fcf
section Merged_CP_Batch_HelperRescue_ecc510e4ec893fcf

/- Transported from Checkpoint.HelperRescue. -/
section PackedOriginalSource



set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Checkpoint.HelperRescue

noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Shape atX jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient ODE toJet UsesSeed)
open K1_14_2_2 (Active CutCover ODECaps RowCaps mass mass_mono weight)
open K1_14_2_2_2_1 (jetDegree jetDegree_le seedDegree seedDegree_le)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (Parent Surface)
open P1_7_4 (Mass ODEGuard dotQ dotQ_mono_mass dotQ_scale_add massQ massQ_mono running weightedBill)
open Lower6960
open Lower6960.EarlyJoinRescue (Book Plan Run)
open Lower6960.EarlyJoinRescue.Invoice (rankMarks rankB rankJ seedMarks ordinateMarks
  pointMarks pointLimit seedLimit cutWeight charge)
open Lower6960.Mid6971RescueGeometry (beforeCuts)
open LightPacket (Band Pricing)
open LightPacketGeometry (Family Model OnSurface word)
open LightPacketRates (curveMarks mem_curveMarks)
open Research6966
open scoped Classical BigOperators

abbrev shape (a u : ℕ) : Shape := ⟨0, a, 2, u⟩

/-- Mixed section degrees of a slope-two helper and an ordinary bank. -/
theorem pair_caps (a u : ℕ) (t : Shape) (slope : 2 ≤ a) :
    pairCap (shape a u) t = ![2*t.B+(a-2)*t.J, u*t.J+2*t.U, u*t.B+a*t.U, u*t.U] := by
  ext k
  fin_cases k
  · change a*t.J+t.B*2-2*t.J = 2*t.B+(a-2)*t.J
    rw [Nat.mul_comm t.B 2, Nat.sub_mul]
    have le := Nat.mul_le_mul_right t.J slope
    omega
  · change u*t.J+t.U*2 = u*t.J+2*t.U
    rw [Nat.mul_comm t.U 2]
  · change u*t.B+t.U*a = u*t.B+a*t.U
    rw [Nat.mul_comm t.U a]
  · rfl

def normalCut (plan : Plan) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => weight (plan.normalShape i) fee k

def normalSeed (plan : Plan) : ℚ :=
  weightedBill plan.count (normalCut plan 0) plan.history

def pivot (x : Pricing) (plan : Plan) : ℚ :=
  min (x.pivotScale * rankJ plan) (x.tau * rankB plan)

def rankWeight (x : Pricing) (plan : Plan) : Mass :=
  ![0, 4*Band.near.lambda*rankB plan*x.tau+Band.near.mu-4*Band.near.lambda*pivot x plan,
    4*Band.near.lambda*rankJ plan*(1-x.tau)+rankB plan, 0]

def rankRound (x : Pricing) (plan : Plan) : ℚ :=
  rankWeight x plan 1 + 2*rankWeight x plan 2 + 2*Band.near.lambda*(pivot x plan)^2 + 1

def lossWeight (x : Pricing) (plan : Plan) (i : ℕ) : Mass :=
  fun k => (x.degreeRate i : ℚ)*normalCut plan 0 i k + (x.heightRate i : ℚ)*normalCut plan 1 i k

def lossLimit (x : Pricing) (plan : Plan) : ℚ :=
  weightedBill (plan.count+1) (beforeCuts (rankWeight x plan) (lossWeight x plan))
    (beforeCuts (fun k => plan.initialCap k) plan.history) + normalSeed plan + rankRound x plan

def retained (x : Pricing) (plan : Plan) : Mass :=
  running (beforeCuts (rankWeight x plan) (lossWeight x plan)) (plan.count+1)

def normalFee (x : Pricing) (plan : Plan) : ℕ :=
  (lossLimit x plan).ceil.toNat +
    (weightedBill plan.count (normalCut plan 2) (fun _ k => plan.initialCap k)).ceil.toNat +
    ((p+1)*plan.initialCap 2+plan.initialCap 3) + plan.initialCap 0

structure Priced (x : Pricing) (plan : Plan) : Prop where
  seed_legal : normalSeed plan < (p : ℚ)
  tau_nonneg : 0 ≤ x.tau
  tau_le_one : x.tau ≤ 1
  rank_guard : rankB plan < p ∧ 0 ≤ rankWeight x plan 1 ∧ 0 ≤ rankWeight x plan 2
  rates : ∀ i : Fin plan.count,
    ((p+1 : ℕ) : ℚ)/81 ≤ (x.degreeRate i.val : ℚ) ∧
      min (normalSeed plan) (dotQ (normalCut plan 0 i.val) (plan.history i.val)) ≤ (x.degreeRate i.val : ℚ) ∧
      Pricing.heightBound Band.near (x.degreeRate i.val) ≤ (x.heightRate i.val : ℚ)
  retained_le : ∀ k, (x.retainedCredit k : ℚ) ≤ retained x plan k
  fee_le : normalFee x plan ≤ x.fee

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}
  {G : Jet} {plan : Plan} {x : Pricing} {R : Run F crt G plan}

theorem rank_count (R : Run F crt G plan)
    (tau_nonneg : 0 ≤ x.tau) (tau_le_one : x.tau ≤ 1)
    (rank_guard : rankB plan < p ∧ 0 ≤ rankWeight x plan 1 ∧ 0 ≤ rankWeight x plan 2)
    (hi : M.overhead.toNat ≤ 2328) :
    ((rankMarks R).card : ℚ) ≤ dotQ (rankWeight x plan) (massQ R.initial.rankExit) + rankRound x plan := by
  let S := R.initial.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := R.initial.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ plan.initialCap k :=
    (mass_mono (subset_union_left : S ⊆ R.initial.rankExit ∪ R.initial.parents) k).trans (R.initial.fits k)
  have hBm : B ≤ mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J ≤ mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
  have hJB : J ≤ B := max_le (by omega) (min_le_right _ _)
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
  obtain ⟨small,cJ,cB⟩ := rank_guard
  have guard : ODEGuard B J := ⟨le_max_left _ _,(Nat.zero_lt_succ 0).trans_le (le_max_left _ _),hJB,hB.trans_lt small⟩
  have count := Band.near.fixed_count F hi guard E ocaps (filter_subset _ _ : rankMarks R ⊆ Γ)
    (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := HighCore82268JointRank.fixed_fee_linear Band.near.lambda Band.near.mu x.tau (pivot x plan)
    Band.near.lambda_nonneg Band.near.mu_nonneg tau_nonneg tau_le_one hJB hB hJ
  have fee : (Band.near.fixedFee B J : ℚ) ≤
      rankWeight x plan 1 * J + rankWeight x plan 2 * B + 2*Band.near.lambda*(pivot x plan)^2+1 := by
    rw [Band.fixedFee_eq]
    exact lin
  have hJq : (J : ℚ) ≤ (mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ) ≤ (mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ (rankWeight x plan) (massQ R.initial.rankExit) =
      rankWeight x plan 1 * (mass S 1 : ℚ)+rankWeight x plan 2 * (mass S 2 : ℚ) := by
    simp [dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,rankRound]
  linarith only [hjfee,hbfee]

private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ) ≤ q) : a ≤ q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)

private theorem curve_count (B : Book R) (checked : Priced x plan)
    (hiM : M.overhead.toNat ≤ 2328) (steps : B.steps = plan.count)
    (shapeEq : B.shape = plan.normalShape) (capacity : B.capacity = plan.history)
    {i : ℕ} (hi : i < B.steps) :
    ((curveMarks F (B.cut i)).card : ℚ) ≤
      dotQ (lossWeight x plan i) (massQ (B.lost i)) + (B.cut i).cost 0 := by
  have cutEq (fee : Fin 3) : cutWeight B fee = normalCut plan fee := by
    unfold cutWeight normalCut
    rw [shapeEq]
  have seedEq : seedLimit B = normalSeed plan := by unfold seedLimit normalSeed; rw [steps, cutEq, capacity]
  have global : ((B.cut i).cost 0 : ℚ) ≤ normalSeed plan := by
    rw [← seedEq]
    exact (single_le_sum (fun j _ => Nat.cast_nonneg (α := ℚ) ((B.cut j).cost 0))
      (mem_range.mpr hi)).trans (EarlyJoinRescue.Invoice.seed_bill B)
  have localCap : ((B.cut i).cost 0 : ℚ) ≤ dotQ (normalCut plan 0 i) (plan.history i) := by
    rw [← cutEq, ← capacity]
    exact (EarlyJoinRescue.Invoice.costQ B hi 0).trans
      (dotQ_mono_mass (fun _ => Nat.cast_nonneg _) (fun k =>
        (massQ_mono sdiff_subset k).trans (B.bound i hi k)))
  have prime : (B.cut i).cost 0 < p := by exact_mod_cast global.trans_lt checked.seed_legal
  obtain ⟨minimum,degree,height⟩ := checked.rates ⟨i,steps ▸ hi⟩
  have ok : Band.near.RateOK (x.degreeRate i) (x.heightRate i) :=
    ⟨minimum,Nat.cast_nonneg _,fun g pg sg => (Pricing.height_spec Band.near _ g pg sg).trans height⟩
  have counted := Band.near.curve_count F hiM ok (B.cut i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  have cost (j : Fin 3) : ((B.cut i).cost j : ℚ) ≤ dotQ (normalCut plan j i) (massQ (B.lost i)) := by
    rw [← cutEq]
    exact EarlyJoinRescue.Invoice.costQ B hi j
  calc
    _ ≤ (x.degreeRate i : ℚ)*((B.cut i).cost 0 : ℚ) +
          (x.heightRate i : ℚ)*((B.cut i).cost 1 : ℚ)+((B.cut i).cost 0 : ℚ) := counted
    _ ≤ (x.degreeRate i : ℚ)*dotQ (normalCut plan 0 i) (massQ (B.lost i)) +
          (x.heightRate i : ℚ)*dotQ (normalCut plan 1 i) (massQ (B.lost i))+
          ((B.cut i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (cost 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (cost 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl

def lossMarks (B : Book R) : Finset K :=
  rankMarks R ∪ (range B.steps).biUnion (fun i => curveMarks F (B.cut i))

def paid (B : Book R) : Finset K :=
  (lossMarks B ∪ pointMarks B) ∪ (seedMarks R ∪ ordinateMarks R)

theorem paid_count (B : Book R) (checked : Priced x plan) (hi : M.overhead.toNat ≤ 2328)
    (steps : B.steps = plan.count) (shapeEq : B.shape = plan.normalShape)
    (capacity : B.capacity = plan.history) :
    (paid B).card + charge B x.retainedCredit ≤ x.fee := by
  have cutEq (fee : Fin 3) : cutWeight B fee = normalCut plan fee := by
    unfold cutWeight normalCut
    rw [shapeEq]
  have seedEq : seedLimit B = normalSeed plan := by unfold seedLimit normalSeed; rw [steps, cutEq, capacity]
  have cuts := sum_le_sum (fun i (mem : i ∈ range B.steps) =>
    curve_count B checked hi steps shapeEq capacity (mem_range.mp mem))
  rw [sum_add_distrib] at cuts
  have total : ((lossMarks B).card : ℚ) ≤ ((rankMarks R).card : ℚ) +
      ∑ i∈range B.steps, ((curveMarks F (B.cut i)).card : ℚ) := by
    exact_mod_cast (show (lossMarks B).card ≤ (rankMarks R).card +
      ∑ i∈range B.steps, (curveMarks F (B.cut i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have subtotal := total.trans (add_le_add (rank_count R checked.tau_nonneg checked.tau_le_one checked.rank_guard hi) cuts)
  have joint := B.joint_bill (rankWeight x plan) (lossWeight x plan)
  have creditBill : (charge B x.retainedCredit : ℚ) ≤ dotQ (retained x plan) (massQ B.final) := by
    unfold charge dotQ massQ
    push_cast
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (checked.retained_le k) (Nat.cast_nonneg _)
  have seedBill := EarlyJoinRescue.Invoice.seed_bill B
  rw [seedEq] at seedBill
  have loss : (lossMarks B).card + charge B x.retainedCredit ≤ (lossLimit x plan).ceil.toNat := by
    apply card_round
    push_cast
    unfold retained at creditBill
    rw [steps, capacity] at joint
    rw [steps] at subtotal seedBill
    unfold lossLimit
    linarith only [subtotal,joint,creditBill,seedBill]
  have points := card_round (EarlyJoinRescue.Invoice.point_bill B)
  unfold pointLimit at points
  rw [steps, cutEq] at points
  have seeds := EarlyJoinRescue.Invoice.seed_count R
  have ords := EarlyJoinRescue.Invoice.ordinate_count R
  have outer := card_union_le (lossMarks B ∪ pointMarks B) (seedMarks R ∪ ordinateMarks R)
  have cuts := card_union_le (lossMarks B) (pointMarks B)
  have init := card_union_le (seedMarks R) (ordinateMarks R)
  have budget := checked.fee_le
  unfold paid normalFee at *
  omega

theorem paid_cover (B : Book R) {γ : K} (mem : γ ∈ Γ)
    (root : jetAt G (M.label γ) (F.scalar γ) = 0) :
    γ ∈ paid B ∨ ∃ J ∈ B.final, Lower6960.Mid6971RescueGeometry.OnMark F J γ := by
  rcases B.cut_marks mem root with seed | ord | rank | ⟨i, hi, point | ⟨Q,hQ,hmark⟩⟩ | hit
  · exact Or.inl (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem,seed⟩)))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem,ord⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,rank⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks mem hQ hmark⟩))))
  · exact Or.inr hit

/-- The full rescue cut produces the actual exceptional cover and charges
the source masses that survive its terminal bank. -/
theorem cover_of_run (R : Run F crt G plan) (checked : Priced x plan)
    (hi : M.overhead.toNat ≤ 2328) (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (roots : ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0) :
    ∃ (P : CombinedPacket.Cover F crt Γ) (src : Finset (Ideal Ambient)),
      (∀ J ∈ src, Active J) ∧
      (∀ q ∈ P.parents, G ∈ q.asIdeal ∧ ∃ J ∈ src, q.asIdeal = J.comap toJet) ∧
      P.paid.card + (∑ k, x.retainedCredit k * mass src k) ≤ x.fee ∧
      ∀ k, massQ src k ≤ plan.history (plan.count-1) k := by
  obtain ⟨B,steps,final,shapeEq,capacity⟩ := Book.normal R nodes res
  obtain ⟨S,geom,marks⟩ := EarlyJoinRescue.Invoice.Book.surfaces B
  have terminal (q : Surface) (hq : q ∈ S) :
      TerminalBanks.Pass crt (word M) 179720 Research6969.SpreadCatalogue.shape q := by
    obtain ⟨_,J,hJ,origin⟩ := geom q hq
    exact (EarlyJoinRescue.Invoice.Book.terminal_parent B final hJ origin).1
  have cover (γ : K) (hγ : γ ∈ Γ) :
      γ ∈ paid B ∨ ∃ q ∈ S, OnSurface F q γ :=
    (paid_cover B hγ (roots γ hγ)).imp_right (marks γ hγ)
  obtain ⟨P,hPaid,hParent⟩ := CombinedPacket.Cover.of_surfaces (F := F) (crt := crt)
    (fun q hq => (geom q hq).1) terminal cover
  refine ⟨P, B.final, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    have present : J ∈ R.live (plan.count-1) := (mem_filter.mp (final ▸ hJ)).1
    exact (R.parent_geom present).1
  · intro q hq
    rw [hParent] at hq
    obtain ⟨_,J,hJ,origin⟩ := geom q hq
    exact ⟨(EarlyJoinRescue.Invoice.Book.terminal_parent B final hJ origin).2,J,hJ,origin⟩
  · rw [hPaid]
    exact paid_count B checked hi steps shapeEq capacity
  · intro k
    rw [final]
    exact EarlyJoinRescue.Invoice.Run.mass_terminal R k

#print axioms pair_caps
#print axioms cover_of_run

end
end Checkpoint.HelperRescue

end PackedOriginalSource

/- Transported from Checkpoint.NeckRescue. -/
section PackedOriginalSource



set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Checkpoint.NeckRescue

noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Shape atX jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient ODE toJet UsesSeed)
open K1_14_2_2 (Active CutCover ODECaps RowCaps mass mass_mono weight)
open K1_14_2_2_2_1 (jetDegree jetDegree_le seedDegree seedDegree_le)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (Parent Surface)
open P1_7_4 (Mass ODEGuard dotQ dotQ_mono_mass dotQ_scale_add massQ massQ_mono running weightedBill)
open Lower6960
open Lower6960.EarlyJoinRescue (Book Plan Run)
open Lower6960.EarlyJoinRescue.Invoice (rankMarks rankB rankJ seedMarks ordinateMarks
  pointMarks pointLimit seedLimit cutWeight charge)
open Lower6960.Mid6971RescueGeometry (beforeCuts)
open LightPacket (Band Pricing)
open LightPacketGeometry (Family Model OnSurface word)
open LightPacketRates (curveMarks mem_curveMarks)
open Research6966
open scoped Classical BigOperators

abbrev shape (a u : ℕ) : Shape := ⟨0, a, 2, u⟩

/-- Mixed section degrees of a slope-two helper and an ordinary bank. -/
theorem pair_caps (a u : ℕ) (t : Shape) (slope : 2 ≤ a) :
    pairCap (shape a u) t = ![2*t.B+(a-2)*t.J, u*t.J+2*t.U, u*t.B+a*t.U, u*t.U] := by
  ext k
  fin_cases k
  · change a*t.J+t.B*2-2*t.J = 2*t.B+(a-2)*t.J
    rw [Nat.mul_comm t.B 2, Nat.sub_mul]
    have le := Nat.mul_le_mul_right t.J slope
    omega
  · change u*t.J+t.U*2 = u*t.J+2*t.U
    rw [Nat.mul_comm t.U 2]
  · change u*t.B+t.U*a = u*t.B+a*t.U
    rw [Nat.mul_comm t.U a]
  · rfl

def normalCut (plan : Plan) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => weight (plan.normalShape i) fee k

def normalSeed (plan : Plan) : ℚ :=
  weightedBill plan.count (normalCut plan 0) plan.history

def pivot (x : Pricing) (plan : Plan) : ℚ :=
  min (x.pivotScale * rankJ plan) (x.tau * rankB plan)

def rankWeight (x : Pricing) (plan : Plan) : Mass :=
  ![0, 4*Band.early.lambda*rankB plan*x.tau+Band.early.mu-4*Band.early.lambda*pivot x plan,
    4*Band.early.lambda*rankJ plan*(1-x.tau)+rankB plan, 0]

def rankRound (x : Pricing) (plan : Plan) : ℚ :=
  rankWeight x plan 1 + 2*rankWeight x plan 2 + 2*Band.early.lambda*(pivot x plan)^2 + 1

def lossWeight (x : Pricing) (plan : Plan) (i : ℕ) : Mass :=
  fun k => (x.degreeRate i : ℚ)*normalCut plan 0 i k + (x.heightRate i : ℚ)*normalCut plan 1 i k

def lossLimit (x : Pricing) (plan : Plan) : ℚ :=
  weightedBill (plan.count+1) (beforeCuts (rankWeight x plan) (lossWeight x plan))
    (beforeCuts (fun k => plan.initialCap k) plan.history) + normalSeed plan + rankRound x plan

def retained (x : Pricing) (plan : Plan) : Mass :=
  running (beforeCuts (rankWeight x plan) (lossWeight x plan)) (plan.count+1)

def normalFee (x : Pricing) (plan : Plan) : ℕ :=
  (lossLimit x plan).ceil.toNat +
    (weightedBill plan.count (normalCut plan 2) (fun _ k => plan.initialCap k)).ceil.toNat +
    ((p+1)*plan.initialCap 2+plan.initialCap 3) + plan.initialCap 0

structure Priced (x : Pricing) (plan : Plan) : Prop where
  seed_legal : normalSeed plan < (p : ℚ)
  tau_nonneg : 0 ≤ x.tau
  tau_le_one : x.tau ≤ 1
  rank_guard : rankB plan < p ∧ 0 ≤ rankWeight x plan 1 ∧ 0 ≤ rankWeight x plan 2
  rates : ∀ i : Fin plan.count,
    ((p+1 : ℕ) : ℚ)/81 ≤ (x.degreeRate i.val : ℚ) ∧
      min (normalSeed plan) (dotQ (normalCut plan 0 i.val) (plan.history i.val)) ≤ (x.degreeRate i.val : ℚ) ∧
      Pricing.heightBound Band.early (x.degreeRate i.val) ≤ (x.heightRate i.val : ℚ)
  retained_le : ∀ k, (x.retainedCredit k : ℚ) ≤ retained x plan k
  fee_le : normalFee x plan ≤ x.fee

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}
  {G : Jet} {plan : Plan} {x : Pricing} {R : Run F crt G plan}

theorem rank_count (R : Run F crt G plan)
    (tau_nonneg : 0 ≤ x.tau) (tau_le_one : x.tau ≤ 1)
    (rank_guard : rankB plan < p ∧ 0 ≤ rankWeight x plan 1 ∧ 0 ≤ rankWeight x plan 2)
    (hi : M.overhead.toNat ≤ 2333) :
    ((rankMarks R).card : ℚ) ≤ dotQ (rankWeight x plan) (massQ R.initial.rankExit) + rankRound x plan := by
  let S := R.initial.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := R.initial.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ plan.initialCap k :=
    (mass_mono (subset_union_left : S ⊆ R.initial.rankExit ∪ R.initial.parents) k).trans (R.initial.fits k)
  have hBm : B ≤ mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J ≤ mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
  have hJB : J ≤ B := max_le (by omega) (min_le_right _ _)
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
  obtain ⟨small,cJ,cB⟩ := rank_guard
  have guard : ODEGuard B J := ⟨le_max_left _ _,(Nat.zero_lt_succ 0).trans_le (le_max_left _ _),hJB,hB.trans_lt small⟩
  have count := Band.early.fixed_count F (by change _≤2411; omega) guard E ocaps (filter_subset _ _ : rankMarks R ⊆ Γ)
    (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := HighCore82268JointRank.fixed_fee_linear Band.early.lambda Band.early.mu x.tau (pivot x plan)
    Band.early.lambda_nonneg Band.early.mu_nonneg tau_nonneg tau_le_one hJB hB hJ
  have fee : (Band.early.fixedFee B J : ℚ) ≤
      rankWeight x plan 1 * J + rankWeight x plan 2 * B + 2*Band.early.lambda*(pivot x plan)^2+1 := by
    rw [Band.fixedFee_eq]
    exact lin
  have hJq : (J : ℚ) ≤ (mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ) ≤ (mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ (rankWeight x plan) (massQ R.initial.rankExit) =
      rankWeight x plan 1 * (mass S 1 : ℚ)+rankWeight x plan 2 * (mass S 2 : ℚ) := by
    simp [dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,rankRound]
  linarith only [hjfee,hbfee]

private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ) ≤ q) : a ≤ q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)

private theorem curve_count (B : Book R) (checked : Priced x plan)
    (hiM : M.overhead.toNat ≤ 2333) (steps : B.steps = plan.count)
    (shapeEq : B.shape = plan.normalShape) (capacity : B.capacity = plan.history)
    {i : ℕ} (hi : i < B.steps) :
    ((curveMarks F (B.cut i)).card : ℚ) ≤
      dotQ (lossWeight x plan i) (massQ (B.lost i)) + (B.cut i).cost 0 := by
  have cutEq (fee : Fin 3) : cutWeight B fee = normalCut plan fee := by
    unfold cutWeight normalCut
    rw [shapeEq]
  have seedEq : seedLimit B = normalSeed plan := by unfold seedLimit normalSeed; rw [steps, cutEq, capacity]
  have global : ((B.cut i).cost 0 : ℚ) ≤ normalSeed plan := by
    rw [← seedEq]
    exact (single_le_sum (fun j _ => Nat.cast_nonneg (α := ℚ) ((B.cut j).cost 0))
      (mem_range.mpr hi)).trans (EarlyJoinRescue.Invoice.seed_bill B)
  have localCap : ((B.cut i).cost 0 : ℚ) ≤ dotQ (normalCut plan 0 i) (plan.history i) := by
    rw [← cutEq, ← capacity]
    exact (EarlyJoinRescue.Invoice.costQ B hi 0).trans
      (dotQ_mono_mass (fun _ => Nat.cast_nonneg _) (fun k =>
        (massQ_mono sdiff_subset k).trans (B.bound i hi k)))
  have prime : (B.cut i).cost 0 < p := by exact_mod_cast global.trans_lt checked.seed_legal
  obtain ⟨minimum,degree,height⟩ := checked.rates ⟨i,steps ▸ hi⟩
  have ok : Band.early.RateOK (x.degreeRate i) (x.heightRate i) :=
    ⟨minimum,Nat.cast_nonneg _,fun g pg sg => (Pricing.height_spec Band.early _ g pg sg).trans height⟩
  have counted := Band.early.curve_count F (by change _≤2411; omega) ok (B.cut i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  have cost (j : Fin 3) : ((B.cut i).cost j : ℚ) ≤ dotQ (normalCut plan j i) (massQ (B.lost i)) := by
    rw [← cutEq]
    exact EarlyJoinRescue.Invoice.costQ B hi j
  calc
    _ ≤ (x.degreeRate i : ℚ)*((B.cut i).cost 0 : ℚ) +
          (x.heightRate i : ℚ)*((B.cut i).cost 1 : ℚ)+((B.cut i).cost 0 : ℚ) := counted
    _ ≤ (x.degreeRate i : ℚ)*dotQ (normalCut plan 0 i) (massQ (B.lost i)) +
          (x.heightRate i : ℚ)*dotQ (normalCut plan 1 i) (massQ (B.lost i))+
          ((B.cut i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (cost 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (cost 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl

def lossMarks (B : Book R) : Finset K :=
  rankMarks R ∪ (range B.steps).biUnion (fun i => curveMarks F (B.cut i))

def paid (B : Book R) : Finset K :=
  (lossMarks B ∪ pointMarks B) ∪ (seedMarks R ∪ ordinateMarks R)

theorem paid_count (B : Book R) (checked : Priced x plan) (hi : M.overhead.toNat ≤ 2333)
    (steps : B.steps = plan.count) (shapeEq : B.shape = plan.normalShape)
    (capacity : B.capacity = plan.history) :
    (paid B).card + charge B x.retainedCredit ≤ x.fee := by
  have cutEq (fee : Fin 3) : cutWeight B fee = normalCut plan fee := by
    unfold cutWeight normalCut
    rw [shapeEq]
  have seedEq : seedLimit B = normalSeed plan := by unfold seedLimit normalSeed; rw [steps, cutEq, capacity]
  have cuts := sum_le_sum (fun i (mem : i ∈ range B.steps) =>
    curve_count B checked hi steps shapeEq capacity (mem_range.mp mem))
  rw [sum_add_distrib] at cuts
  have total : ((lossMarks B).card : ℚ) ≤ ((rankMarks R).card : ℚ) +
      ∑ i∈range B.steps, ((curveMarks F (B.cut i)).card : ℚ) := by
    exact_mod_cast (show (lossMarks B).card ≤ (rankMarks R).card +
      ∑ i∈range B.steps, (curveMarks F (B.cut i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have subtotal := total.trans (add_le_add (rank_count R checked.tau_nonneg checked.tau_le_one checked.rank_guard hi) cuts)
  have joint := B.joint_bill (rankWeight x plan) (lossWeight x plan)
  have creditBill : (charge B x.retainedCredit : ℚ) ≤ dotQ (retained x plan) (massQ B.final) := by
    unfold charge dotQ massQ
    push_cast
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (checked.retained_le k) (Nat.cast_nonneg _)
  have seedBill := EarlyJoinRescue.Invoice.seed_bill B
  rw [seedEq] at seedBill
  have loss : (lossMarks B).card + charge B x.retainedCredit ≤ (lossLimit x plan).ceil.toNat := by
    apply card_round
    push_cast
    unfold retained at creditBill
    rw [steps, capacity] at joint
    rw [steps] at subtotal seedBill
    unfold lossLimit
    linarith only [subtotal,joint,creditBill,seedBill]
  have points := card_round (EarlyJoinRescue.Invoice.point_bill B)
  unfold pointLimit at points
  rw [steps, cutEq] at points
  have seeds := EarlyJoinRescue.Invoice.seed_count R
  have ords := EarlyJoinRescue.Invoice.ordinate_count R
  have outer := card_union_le (lossMarks B ∪ pointMarks B) (seedMarks R ∪ ordinateMarks R)
  have cuts := card_union_le (lossMarks B) (pointMarks B)
  have init := card_union_le (seedMarks R) (ordinateMarks R)
  have budget := checked.fee_le
  unfold paid normalFee at *
  omega

theorem paid_cover (B : Book R) {γ : K} (mem : γ ∈ Γ)
    (root : jetAt G (M.label γ) (F.scalar γ) = 0) :
    γ ∈ paid B ∨ ∃ J ∈ B.final, Lower6960.Mid6971RescueGeometry.OnMark F J γ := by
  rcases B.cut_marks mem root with seed | ord | rank | ⟨i, hi, point | ⟨Q,hQ,hmark⟩⟩ | hit
  · exact Or.inl (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem,seed⟩)))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem,ord⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,rank⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks mem hQ hmark⟩))))
  · exact Or.inr hit

/-- The full rescue cut produces the actual exceptional cover and charges
the source masses that survive its terminal bank. -/
theorem cover_of_run (R : Run F crt G plan) (checked : Priced x plan)
    (hi : M.overhead.toNat ≤ 2333) (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (roots : ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0) :
    ∃ (P : CombinedPacket.Cover F crt Γ) (src : Finset (Ideal Ambient)),
      (∀ J ∈ src, Active J) ∧
      (∀ q ∈ P.parents, G ∈ q.asIdeal ∧ ∃ J ∈ src, q.asIdeal = J.comap toJet) ∧
      P.paid.card + (∑ k, x.retainedCredit k * mass src k) ≤ x.fee ∧
      ∀ k, massQ src k ≤ plan.history (plan.count-1) k := by
  obtain ⟨B,steps,final,shapeEq,capacity⟩ := Book.normal R nodes res
  obtain ⟨S,geom,marks⟩ := EarlyJoinRescue.Invoice.Book.surfaces B
  have terminal (q : Surface) (hq : q ∈ S) :
      TerminalBanks.Pass crt (word M) 179720 Research6969.SpreadCatalogue.shape q := by
    obtain ⟨_,J,hJ,origin⟩ := geom q hq
    exact (EarlyJoinRescue.Invoice.Book.terminal_parent B final hJ origin).1
  have cover (γ : K) (hγ : γ ∈ Γ) :
      γ ∈ paid B ∨ ∃ q ∈ S, OnSurface F q γ :=
    (paid_cover B hγ (roots γ hγ)).imp_right (marks γ hγ)
  obtain ⟨P,hPaid,hParent⟩ := CombinedPacket.Cover.of_surfaces (F := F) (crt := crt)
    (fun q hq => (geom q hq).1) terminal cover
  refine ⟨P, B.final, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    have present : J ∈ R.live (plan.count-1) := (mem_filter.mp (final ▸ hJ)).1
    exact (R.parent_geom present).1
  · intro q hq
    rw [hParent] at hq
    obtain ⟨_,J,hJ,origin⟩ := geom q hq
    exact ⟨(EarlyJoinRescue.Invoice.Book.terminal_parent B final hJ origin).2,J,hJ,origin⟩
  · rw [hPaid]
    exact paid_count B checked hi steps shapeEq capacity
  · intro k
    rw [final]
    exact EarlyJoinRescue.Invoice.Run.mass_terminal R k

#print axioms pair_caps
#print axioms cover_of_run

end
end Checkpoint.NeckRescue

end PackedOriginalSource

end Merged_CP_Batch_HelperRescue_ecc510e4ec893fcf

-- merge9 module CP_HelperRescueCase
section Merged_CP_HelperRescueCase

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Checkpoint.HelperRescue
noncomputable section
open Finset Polynomial
open K1 (K I)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps mass)
open K1_14_2_2_2_1 (jetDegree jetDegree_le seedDegree seedDegree_le)
open Lower6960.EarlyJoinRescue (Plan)
open LightPacket (Pricing)
open LightPacketGeometry (Model Family)
open DirectionalPrice (ordinateCredit seedCredit)
open Research6966
open scoped Classical

structure CertifiedFor (s : Fin 2) (seedShift aLo aHi U : ℕ) where
  plan : Plan
  price : Pricing
  sources : plan.Sources 2295 2328
  priced : Priced price plan
  shape_eq : plan.primeShape = ⟨0,aHi,s.val+1,U⟩
  slope_eq : plan.slopeFloor = s.val+1
  degree_eq : plan.degree = aLo
  seed_eq : plan.seedFloor = seedShift+1
  floor_eq : plan.physicalFloor = aLo*128743-(s.val+1)
  gradeCap : ℕ
  seedCap : ℕ
  fee : ℕ
  grade_bound : plan.history (plan.count-1) 0 < ((gradeCap+1 : ℕ) : ℚ)
  seed_bound : plan.history (plan.count-1) 1 < ((seedCap+1 : ℕ) : ℚ)
  closes : price.fee + (ordinateCredit-price.retainedCredit 0)*gradeCap +
    (seedCredit-(price.retainedCredit 1+price.retainedCredit 2))*seedCap ≤ fee

abbrev Certified := CertifiedFor 1 0
abbrev SlopeOne := CertifiedFor 0

private theorem compensate (target available n cap : ℕ) (le : n ≤ cap) :
    target*n ≤ available*n + (target-available)*cap := by
  have gap : target ≤ available+(target-available) := by omega
  exact (Nat.mul_le_mul_right n gap).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}

def marks (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

def marked_family (F : Family M Γ) (G : Jet) : Family M (marks F G) :=
  ⟨F.scalar, fun γ hγ => F.mark γ (mem_filter.mp hγ).1, F.distinct.mono (filter_subset _ _)⟩

/-- The certified normal schedule pays actual helper roots and retains the
native projection of the surviving parents passing the shared terminal bank. -/
theorem CertifiedFor.cover {s : Fin 2} {seedShift aLo aHi U : ℕ} (C : CertifiedFor s seedShift aLo aHi U) (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = s.val+1)
    (degreeLo : aLo ≤ jetDegree G) (degreeHi : jetDegree G ≤ aHi)
    (seed : seedShift+1 ≤ seedDegree G) (seedHi : seedDegree G ≤ U) :
    ∃ P : CombinedPacket.Cover F crt (marks F G),
      P.Invoice ordinateCredit seedCredit C.fee ∧
      P.equation.natDegree ≤ C.gradeCap ∧ K1_14_4.seedDegree P.equation ≤ C.seedCap ∧
      KoalaRect.axisDegree P.equation 1 ≤ C.seedCap ∧
      ∀ q ∈ P.parents, G ∈ q.asIdeal := by
  let F' := marked_family F G
  have res' : ∀ γ ∈ marks F G, MarkResidues D (M.label γ) (F'.scalar γ) :=
    fun γ hγ => res γ (mem_filter.mp hγ).1
  have roots : ∀ γ ∈ marks F G, jetAt G (M.label γ) (F'.scalar γ) = 0 :=
    fun _ hγ => (mem_filter.mp hγ).2
  have caps : RowCaps G C.plan.primeShape := by
    rw [C.shape_eq]
    intro j i nz
    refine ⟨((jetDegree_le G aHi).mp degreeHi j i nz), ?_, (seedDegree_le G U).mp seedHi j i⟩
    change j ≤ s.val+1
    rw [← slope]
    exact le_natDegree_of_ne_zero (fun zero => nz (by simp [zero]))
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt prime.irreducible (by omega)
  have lower := HelperWeightCap.weight_lower phys prime.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [slope] at lower
  have physical : C.plan.physicalFloor ≤
      RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw := by
    rw [C.floor_eq, Nat.mul_comm]
    have w : 128743 ≤ 131071-M.overhead.toNat := by omega
    have bound := (Nat.mul_le_mul w degreeLo).trans lower
    omega
  have seeded : UsesSeed G := by
    unfold UsesSeed
    by_contra! none
    exact (Nat.not_le_of_lt (by omega : 0<seedDegree G)) ((seedDegree_le G 0).mpr none)
  obtain ⟨R⟩ := C.sources.run F' crt lo hi nodes res' phys prime
    (by rw [C.slope_eq,slope]) seeded caps
    (by rw [C.degree_eq]; exact degreeLo) (by rw [C.seed_eq]; exact seed) physical
  obtain ⟨P,src,active,geo,bill,bounds⟩ := cover_of_run R C.priced hi nodes res' roots
  have origin := fun q hq => (geo q hq).2
  have gradeCap : mass src 0 ≤ C.gradeCap := by
    apply Nat.le_of_lt_succ
    have h : (mass src 0 : ℚ) < ((C.gradeCap+1 : ℕ) : ℚ) := (bounds 0).trans_lt C.grade_bound
    exact_mod_cast h
  have seedCap : mass src 1 ≤ C.seedCap := by
    apply Nat.le_of_lt_succ
    have h : (mass src 1 : ℚ) < ((C.seedCap+1 : ℕ) : ℚ) := (bounds 1).trans_lt C.seed_bound
    exact_mod_cast h
  obtain ⟨dg,ds⟩ := P.measure src active origin
  have gradeUse := dg.trans gradeCap
  have seedUse := ds.trans seedCap
  have invoice := P.invoice_of_sources src active origin C.price.retainedCredit le_rfl le_rfl bill
  have go := compensate ordinateCredit (C.price.retainedCredit 0) P.equation.natDegree C.gradeCap gradeUse
  have so := compensate seedCredit (C.price.retainedCredit 1+C.price.retainedCredit 2)
    (K1_14_4.seedDegree P.equation) C.seedCap seedUse
  let Q : CombinedPacket.Cover F crt (marks F G) := P.of_subfamily (fun _ _ => rfl)
  have axis : KoalaRect.axisDegree P.equation 1 ≤ C.seedCap := (KoalaRect.axisDegree_le_iff ..).mpr fun j =>
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((K1_14_4.seedDegree_le_iff ..).mp seedUse j)
  refine ⟨Q,?_,gradeUse,seedUse,axis,fun q hq => (geo q hq).1⟩
  have fee := C.closes
  unfold CombinedPacket.Cover.Invoice CombinedPacket.discount at invoice ⊢
  change P.paid.card + (ordinateCredit*P.equation.natDegree + seedCredit*K1_14_4.seedDegree P.equation) ≤ C.fee
  omega

#print axioms CertifiedFor.cover
end
end Checkpoint.HelperRescue

end Merged_CP_HelperRescueCase

-- merge9 module CP_KnownCubicAxis
section Merged_CP_KnownCubicAxis

set_option autoImplicit false
set_option Elab.async false
namespace Checkpoint.KnownCubicAxis
noncomputable section
open Finset Polynomial
open K1 (I K)
open K1_14 (Jet Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open LightPacketGeometry (Model Family word)
open Research6966 Research6969
open scoped Classical
variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ K' : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}

private theorem axis_of_dvd {a b : Equation} (bn : b≠0) (ab : a∣b) :
    KoalaRect.axisDegree a 1≤KoalaRect.axisDegree b 1 := by
  obtain ⟨c,h⟩ := ab
  have nz := h ▸ bn
  rw [h,KoalaRect.axisDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
  omega

theorem axis (P : CombinedPacket.Cover F crt K') {G : Jet} (prime : Prime G) (slope : G.natDegree=1)
    (deg : jetDegree G=3) (small : seedDegree G≤226)
    (positive : 17≤PadeNativeQuotient.axis G 1) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (owner : ∀ q∈P.parents,G∈q.asIdeal) :
    KoalaRect.axisDegree P.equation 1 ≤ (if PadeNativeQuotient.axis G 1≤20 then 411 else 1318) := by
  classical
  by_cases empty : P.parents=∅
  · have unit : P.equation∣(1:Equation) := P.projected.divides (by simp [empty])
    have x := axis_of_dvd one_ne_zero unit
    have z : KoalaRect.axisDegree (1:Equation) 1=0 := by rw [KoalaRect.axisDegree,map_one,MvPolynomial.degreeOf_one]
    exact x.trans (z ▸ Nat.zero_le _)
  obtain ⟨H,N,gp,same,grade⟩ := HelperGraph.of_prime prime slope
  have live := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨f,witness⟩ := NativeWitnessBank.exists_witnessed N gp live P.geometry (fun q hq=>same ▸ owner q hq)
  have own : NearBook.owning N.poly P.parents=P.parents :=
    filter_eq_self.mpr (fun q hq=>same ▸ owner q hq)
  have on : NativeWitnessBank.witnessed N (NearBook.owning N.poly P.parents) f := own.symm ▸ witness
  have dvd := P.projected.divides (fun q hq=>witness.1.vanishes q hq)
  have useAxis := axis_of_dvd witness.1.primitive.ne_zero dvd
  have ax : 17≤PadeNativeQuotient.axis N.poly 1 := same ▸ positive
  by_cases mild : PadeNativeQuotient.axis G 1≤20
  · rw [if_pos mild]
    exact useAxis.trans (GraphAxes.cubic_middle crt (word M) lo hi N gp (grade.trans deg) ax
      (same ▸ mild) on P.geometry P.terminal)
  · rw [if_neg mild]
    rcases GraphAxes.cubic crt (word M) lo hi N gp (grade.trans deg)
      (by rw [same]; omega) (same ▸ small) on P.geometry P.terminal with ⟨_,x⟩ | ⟨_,x⟩
    · exact useAxis.trans (x.trans (by decide))
    · exact useAxis.trans x

#print axioms axis
end
end Checkpoint.KnownCubicAxis

end Merged_CP_KnownCubicAxis

-- merge9 module CP_CubicHelperJoint
section Merged_CP_CubicHelperJoint

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
namespace Checkpoint.CubicHelperJoint
noncomputable section
open Polynomial Finset K1
open LightPacketGeometry (Model Family word)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960.PrefixRows (Common)
open Research6966 Research6969
open scoped Classical

theorem count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0) (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G) (slope : G.natDegree=1) (deg : jetDegree G=3)
    {c : HigherPinnedHead.Spec} (P : HigherPinnedPrefix.Certificate c)
    {shift v : ℕ} (Q : HelperRescue.SlopeOne shift 3 3 v)
    (cDeg : c.degree≤3) (cSeed : c.seed≤seedDegree G) (rSeed : shift+1≤seedDegree G)
    (size : seedDegree G≤v) (room : v≤226)
    (direct : CombinedTerminal.Arithmetic (P.fee+37000000000000000) P.seedCap P.axisCap)
    (joint : CombinedTerminal.Arithmetic (P.fee+Q.fee) (P.seedCap+Q.seedCap) (P.axisCap+1318)) :
    Γ.card≤DirectionalPrice.markAllowance := by
  classical
  letI : UniqueFactorizationMonoid K1_14.Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  letI : UniqueFactorizationMonoid K1_14.Equation := Polynomial.uniqueFactorizationMonoid (D:=K1_14.Seeds)
  letI : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=K1_14.Equation)
  have prime := known.1.prime
  by_cases small : PadeNativeQuotient.axis G 1≤16
  · obtain ⟨H,N,gp,eq,degree⟩ := HelperGraph.of_prime prime slope
    have native := CubicPrice.count F lo hi N gp (degree.trans deg) (eq ▸ size.trans room)
      (by rw [eq]; omega) D nodes res
    rw [eq] at native
    unfold Research6977.MixedCubicScheduleCover.budget at native
    rw [ite_eq_left small] at native
    exact P.count_with_root_fee F crt lo hi nodes res known slope (deg ▸ cDeg) cSeed native direct
  obtain ⟨L,lp,ls,la⟩ := P.cover F crt lo hi nodes res known slope (deg ▸ cDeg) cSeed
  obtain ⟨R,rp,_,rs,_,own⟩ := Q.cover F crt lo hi nodes res prime slope deg.ge deg.le rSeed size
  have ax := KnownCubicAxis.axis R prime slope deg (size.trans room) (by omega) lo hi own
  have ax' : KoalaRect.axisDegree R.equation 1≤1318 := by split at ax <;> omega
  apply CombinedTerminal.count_of_prefixes L R _ joint lp rp (Nat.add_le_add ls rs) (Nat.add_le_add la ax') lo hi nodes res
  intro z hz
  by_cases hit : jetAt G (M.label z) (F.scalar z)=0
  · exact mem_union_right _ (mem_filter.mpr ⟨hz,hit⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hz,hit⟩)

#print axioms count
end
end Checkpoint.CubicHelperJoint

end Merged_CP_CubicHelperJoint

-- merge9 module CP_Batch_HelperRescueCubic27_aea8d87f220aa39f
section Merged_CP_Batch_HelperRescueCubic27_aea8d87f220aa39f

/- Transported from Checkpoint.HelperRescueCubic27. -/
section PackedOriginalSource



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HelperRescue.Cubic27
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨940,1307,292,12355⟩,25615532032000,82450421965⟩,0,3,1,386228,27⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (940-2*292) 292=6*25615532032000 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (940-2*292) 292 at h
    change P1_7_1.nodeRows row0.bank.shape = 25615532032000
    omega
  · exact ZPoleFast.certified_of_fast 1307 292 82450421965 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨940,1307,284,15636⟩,25082189578240,80691721413⟩,1,3,1,386228,27⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (940-2*284) 284=6*25082189578240 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (940-2*284) 284 at h
    change P1_7_1.nodeRows row1.bank.shape = 25082189578240
    omega
  · exact ZPoleFast.certified_of_fast 1307 284 80691721413 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2299, 2314, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨1050,1465,321,17590⟩,35254032400384,128113210998⟩,2,3,1,386228,27⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row2.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨1050,1465,321,19788⟩,35254032400384,128113210998⟩,3,3,1,386228,27⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row3.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2301, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨1150,1600,358,19788⟩,46937775538176,185171638689⟩,4,3,1,386228,27⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1150-2*358) 358=6*46937775538176 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (1150-2*358) 358 at h
    change P1_7_1.nodeRows row4.bank.shape = 46937775538176
    omega
  · exact ZPoleFast.certified_of_fast 1600 358 185171638689 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2302, 2326, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨1450,2023,444,19788⟩,92840432762880,465695909195⟩,5,3,1,386228,27⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row5.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2023 444 465695909195 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2301, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨1450,2023,444,22261⟩,92840432762880,465695909195⟩,6,3,1,386228,27⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row6.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2023 444 465695909195 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨1050,1465,321,19788⟩,35254032400384,128113210998⟩,3,3,1,386228,27⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row7.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2301, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨1450,2023,444,25043⟩,92840432762880,465695909195⟩,8,3,1,386228,27⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row8.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2023 444 465695909195 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨1750,2437,544,25043⟩,164993235681280,993007122883⟩,10,3,1,386228,27⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1750-2*544) 544=6*164993235681280 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (1750-2*544) 544 at h
    change P1_7_1.nodeRows row9.bank.shape = 164993235681280
    omega
  · exact ZPoleFast.certified_of_fast 2437 544 993007122883 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2328 2295 [2297, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨2300,3209,704,31694⟩,369969130373120,2943002668620⟩,15,3,1,386228,27⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2300-2*704) 704=6*369969130373120 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (2300-2*704) 704 at h
    change P1_7_1.nodeRows row10.bank.shape = 369969130373120
    omega
  · exact ZPoleFast.certified_of_fast 3209 704 2943002668620 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨2450,3414,762,35655⟩,452575913574400,3820502810279⟩,18,3,1,386228,27⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2450-2*762) 762=6*452575913574400 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (2450-2*762) 762 at h
    change P1_7_1.nodeRows row11.bank.shape = 452575913574400
    omega
  · exact ZPoleFast.certified_of_fast 3414 762 3820502810279 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2328 2295 [2300, 2317, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨2950,4111,900,57109⟩,778340368384000,7909447957828⟩,29,3,1,386228,27⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2950-2*900) 900=6*778340368384000 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (2950-2*900) 900 at h
    change P1_7_1.nodeRows row12.bank.shape = 778340368384000
    omega
  · exact ZPoleFast.certified_of_fast 4111 900 7909447957828 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨2700,3763,815,102908⟩,592025390940160,5507253326530⟩,29,3,1,386228,27⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2700-2*815) 815=6*592025390940160 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (2700-2*815) 815 at h
    change P1_7_1.nodeRows row13.bank.shape = 592025390940160
    omega
  · exact ZPoleFast.certified_of_fast 3763 815 5507253326530 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2328 2295 [2296, 2301, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 14
  positive := by decide
  primeShape := ⟨0,3,1,44⟩
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank] i
  reserve i := ![0, 1, 2, 3, 4, 5, 6, 3, 8, 10, 15, 18, 29, 29] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 3
  slopeFloor := 1
  physicalFloor := 386228
  seedFloor := 27

theorem sources : plan.Sources 2295 2328 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank0
    · exact rank1
    · exact rank2
    · exact rank3
    · exact rank4
    · exact rank5
    · exact rank6
    · exact rank7
    · exact rank8
    · exact rank9
    · exact rank10
    · exact rank11
    · exact rank12
    · exact rank13
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; unfold Lower6960.HelperSource.WidthGuard; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact ⟨_,covers0⟩
    · exact ⟨_,covers1⟩
    · exact ⟨_,covers2⟩
    · exact ⟨_,covers3⟩
    · exact ⟨_,covers4⟩
    · exact ⟨_,covers5⟩
    · exact ⟨_,covers6⟩
    · exact ⟨_,covers7⟩
    · exact ⟨_,covers8⟩
    · exact ⟨_,covers9⟩
    · exact ⟨_,covers10⟩
    · exact ⟨_,covers11⟩
    · exact ⟨_,covers12⟩
    · exact ⟨_,covers13⟩

def price : Pricing := ⟨0, 0,
  [82209077, 72733265, 64959629, 65216140, 57971204, 57971204, 65216140, 57971204, 70041196, 55343020, 55802272, 65560191, 59592483, 116576484],
  [4849127, 5506972, 6186303, 6160021, 6955491, 6955491, 6160021, 6955491, 5720857, 7292945, 7233978, 6124768, 6763548, 3358045], ![61881129236880, 2165354620356, 104918835600, 5512291620], 29823459378273127⟩

theorem priced : Priced price plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel

def certificate : CertifiedFor 0 26 3 3 44 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  gradeCap := 179
  seedCap := 3223
  fee := 41107194000159967
  grade_bound := by decide +kernel
  seed_bound := by decide +kernel
  closes := by decide +kernel

#print axioms certificate

end Checkpoint.HelperRescue.Cubic27

end PackedOriginalSource

/- Transported from Checkpoint.HelperRescueCommon. -/
section PackedOriginalSource



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HelperRescue.Common
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨240,334,72,6858⟩,421385994240,348454927⟩,0,2,2,257484,1⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (240-2*72) 72=6*421385994240 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (240-2*72) 72 at h
    change P1_7_1.nodeRows row0.bank.shape = 421385994240
    omega
  · exact ZPoleFast.certified_of_fast 334 72 348454927 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2295, 2299, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨320,442,97,6858⟩,1001721692160,1076914191⟩,1,2,2,257484,1⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (320-2*97) 97=6*1001721692160 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (320-2*97) 97 at h
    change P1_7_1.nodeRows row1.bank.shape = 1001721692160
    omega
  · exact ZPoleFast.certified_of_fast 442 97 1076914191 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2318, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨320,446,98,7715⟩,1009482203136,1117315496⟩,2,2,2,257484,1⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (320-2*98) 98=6*1009482203136 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (320-2*98) 98 at h
    change P1_7_1.nodeRows row2.bank.shape = 1009482203136
    omega
  · exact ZPoleFast.certified_of_fast 446 98 1117315496 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2317, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨320,446,98,8679⟩,1009482203136,1117315496⟩,3,2,2,257484,1⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (320-2*98) 98=6*1009482203136 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (320-2*98) 98 at h
    change P1_7_1.nodeRows row3.bank.shape = 1009482203136
    omega
  · exact ZPoleFast.certified_of_fast 446 98 1117315496 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2304, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨420,586,129,8679⟩,2279474462720,3319794917⟩,4,2,2,257484,1⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row4.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨320,446,98,7715⟩,1009482203136,1117315496⟩,2,2,2,257484,1⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (320-2*98) 98=6*1009482203136 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (320-2*98) 98 at h
    change P1_7_1.nodeRows row5.bank.shape = 1009482203136
    omega
  · exact ZPoleFast.certified_of_fast 446 98 1117315496 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2317, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨420,585,122,9763⟩,2185210101760,3161914710⟩,5,2,2,257484,1⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*122) 122=6*2185210101760 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*122) 122 at h
    change P1_7_1.nodeRows row6.bank.shape = 2185210101760
    omega
  · exact ZPoleFast.certified_of_fast 585 122 3161914710 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2304, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨420,585,129,10983⟩,2279474462720,3301625792⟩,7,2,2,257484,1⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row7.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 585 129 3301625792 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2299, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨420,585,129,12355⟩,2279474462720,3301625792⟩,8,2,2,257484,1⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row8.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 585 129 3301625792 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2298, 2312, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨600,837,184,10983⟩,6615717642240,13743840558⟩,9,2,2,257484,1⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row9.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2328 2295 [2302, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨460,637,139,13899⟩,2955225333760,4598672534⟩,10,2,2,257484,1⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (460-2*139) 139=6*2955225333760 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (460-2*139) 139 at h
    change P1_7_1.nodeRows row10.bank.shape = 2955225333760
    omega
  · exact ZPoleFast.certified_of_fast 637 139 4598672534 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2328 2295 [2296, 2303, 2327, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨600,836,184,13899⟩,6615717642240,13691112783⟩,13,2,2,257484,1⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row11.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 836 184 13691112783 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2328 2295 [2296, 2303, 2325, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨750,1042,227,17590⟩,12773446123520,32716945490⟩,18,2,2,257484,1⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (750-2*227) 227=6*12773446123520 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (750-2*227) 227 at h
    change P1_7_1.nodeRows row12.bank.shape = 12773446123520
    omega
  · exact ZPoleFast.certified_of_fast 1042 227 32716945490 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2328 2295 [2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨600,832,181,22261⟩,6533936840704,13310935993⟩,18,2,2,257484,1⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*181) 181=6*6533936840704 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*181) 181 at h
    change P1_7_1.nodeRows row13.bank.shape = 6533936840704
    omega
  · exact ZPoleFast.certified_of_fast 832 181 13310935993 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2328 2295 [2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨1150,1599,347,22261⟩,45840589127680,180374013557⟩,29,2,2,257484,1⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1150-2*347) 347=6*45840589127680 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (1150-2*347) 347 at h
    change P1_7_1.nodeRows row14.bank.shape = 45840589127680
    omega
  · exact ZPoleFast.certified_of_fast 1599 347 180374013557 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2328 2295 [2302, 2327, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row15 : Request := ⟨⟨⟨1450,2021,444,35655⟩,92840432762880,464215789800⟩,48,2,2,257484,1⟩
private theorem rank15 : P3_7_1.BankOK row15.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row15.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row15.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row15.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2021 444 464215789800 (by decide) (by decide +kernel)
private theorem covers15 : Cover (Triangular row15) 2328 2295 [2301, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row16 : Request := ⟨⟨⟨800,1115,245,64247⟩,15634922209280,43158925731⟩,34,2,2,257484,1⟩
private theorem rank16 : P3_7_1.BankOK row16.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row16.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row16.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row16.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1115 245 43158925731 (by decide) (by decide +kernel)
private theorem covers16 : Cover (Triangular row16) 2328 2295 [2302, 2327, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row17 : Request := ⟨⟨⟨2850,3974,872,57109⟩,703417311559680,6919454278372⟩,90,2,2,257484,1⟩
private theorem rank17 : P3_7_1.BankOK row17.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row17.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2850-2*872) 872=6*703417311559680 := by decide +kernel
    change 6*P1_7_1.nodeRows row17.bank.shape = 262144*P1_7_1_2.sixPerNode (2850-2*872) 872 at h
    change P1_7_1.nodeRows row17.bank.shape = 703417311559680
    omega
  · exact ZPoleFast.certified_of_fast 3974 872 6919454278372 (by decide) (by decide +kernel)
private theorem covers17 : Cover (Triangular row17) 2328 2295 [2301, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row18 : Request := ⟨⟨⟨3000,4177,900,234698⟩,808165480857600,8325461320571⟩,155,2,2,257484,1⟩
private theorem rank18 : P3_7_1.BankOK row18.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row18.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (3000-2*900) 900=6*808165480857600 := by decide +kernel
    change 6*P1_7_1.nodeRows row18.bank.shape = 262144*P1_7_1_2.sixPerNode (3000-2*900) 900 at h
    change P1_7_1.nodeRows row18.bank.shape = 808165480857600
    omega
  · exact ZPoleFast.certified_of_fast 4177 900 8325461320571 (by decide) (by decide +kernel)
private theorem covers18 : Cover (Triangular row18) 2328 2295 [2303, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 19
  positive := by decide
  primeShape := shape 7 12
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank, row15.bank, row16.bank, row17.bank, row18.bank] i
  reserve i := ![0, 1, 2, 3, 4, 2, 5, 7, 8, 9, 10, 13, 18, 18, 29, 48, 34, 90, 155] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 2
  slopeFloor := 2
  physicalFloor := 257484
  seedFloor := 1

theorem sources : plan.Sources 2295 2328 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank0
    · exact rank1
    · exact rank2
    · exact rank3
    · exact rank4
    · exact rank5
    · exact rank6
    · exact rank7
    · exact rank8
    · exact rank9
    · exact rank10
    · exact rank11
    · exact rank12
    · exact rank13
    · exact rank14
    · exact rank15
    · exact rank16
    · exact rank17
    · exact rank18
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; unfold Lower6960.HelperSource.WidthGuard; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact ⟨_,covers0⟩
    · exact ⟨_,covers1⟩
    · exact ⟨_,covers2⟩
    · exact ⟨_,covers3⟩
    · exact ⟨_,covers4⟩
    · exact ⟨_,covers5⟩
    · exact ⟨_,covers6⟩
    · exact ⟨_,covers7⟩
    · exact ⟨_,covers8⟩
    · exact ⟨_,covers9⟩
    · exact ⟨_,covers10⟩
    · exact ⟨_,covers11⟩
    · exact ⟨_,covers12⟩
    · exact ⟨_,covers13⟩
    · exact ⟨_,covers14⟩
    · exact ⟨_,covers15⟩
    · exact ⟨_,covers16⟩
    · exact ⟨_,covers17⟩
    · exact ⟨_,covers18⟩

def price : Pricing := ⟨11/20, 0,
  [52648814, 52111581, 50134265, 52610031, 59183728, 47490573, 50134265, 54655462, 55343020, 49979821, 55343020, 52610031, 43932089, 53965942, 43932089, 43932089, 47866735, 32181834, 74761620],
  [7676766, 7760676, 8071620, 7682292, 6810581, 8534746, 8071620, 7390896, 7292945, 8098305, 7292945, 7682292, 9239522, 7489126, 9239522, 9239522, 8463638, 12687475, 5345820], ![39684963128400, 3083185332480, 67285458000, 11418727500], 10288665195928051⟩

theorem priced : Priced price plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel

def certificate : Certified 2 7 12 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  gradeCap := 82
  seedCap := 1370
  fee := 17277835950872131
  grade_bound := by decide +kernel
  seed_bound := by decide +kernel
  closes := by decide +kernel

#print axioms certificate

end Checkpoint.HelperRescue.Common

end PackedOriginalSource

end Merged_CP_Batch_HelperRescueCubic27_aea8d87f220aa39f
