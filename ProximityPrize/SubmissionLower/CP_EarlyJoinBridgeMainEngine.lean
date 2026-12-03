import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescueBase
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinRates_12e2a37960c09fbd
import ProximityPrize.SubmissionLower.Z6969Pack0561

section Z6969Source0608
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000

namespace Lower6960.EarlyJoinBridgeMain
noncomputable section

open Finset
open K1 (K p)
open K1_14_2 (ODE fixedAt)
open K1_14_2_2 (ODECaps CutCover)
open P1_7_4 (ODEGuard)
open P1_7_4_3 (mix)
open Mid6971RescueGeometry (Model Family)

inductive Band
  | near

namespace Band

def last : Band → ℕ
  | near => 2432

def lambda (b : Band) : ℚ := ((262144 : ℚ) / 179720) * (131071+b.last : ℕ)
def mu (b : Band) : ℚ := ((262144 - (131071+b.last) : ℕ) : ℚ) / (179720 - (131071+b.last) : ℕ)

def fixedFee : Band → ℕ → ℕ → ℕ
  | near => EarlyJoinBridgeRates.fixedFee

theorem fixedFee_eq (b : Band) (B J : ℕ) :
    b.fixedFee B J = (mix B J (b.mu+2*b.lambda*(B-1 : ℕ))
      (min (b.mu+2*b.lambda*(B-1 : ℕ)) (b.lambda*(2*J-1 : ℕ)))).ceil.toNat+B^2 := by
  cases b
  · have he : 2*EarlyJoinBridgeRates.density*(EarlyJoinBridgeRates.endpointDegree : ℚ)=2*lambda .near := by
      unfold lambda EarlyJoinBridgeRates.density last
      ring
    have hl : EarlyJoinBridgeRates.density*(EarlyJoinBridgeRates.endpointDegree : ℚ)=lambda .near := rfl
    have hm : EarlyJoinBridgeRates.siteRatio EarlyJoinBridgeRates.endpointDegree=mu .near := rfl
    unfold fixedFee EarlyJoinBridgeRates.fixedFee EarlyJoinBridgeRates.persistentTop EarlyJoinBridgeRates.persistentTotal
    rw [he,hl,hm]

theorem lambda_nonneg (b : Band) : 0 ≤ b.lambda := by cases b <;> decide +kernel
theorem mu_nonneg (b : Band) : 0 ≤ b.mu := by cases b <;> decide +kernel

theorem fixed_count (b : Band) {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat ≤ b.last) {B J : ℕ} (guard : ODEGuard B J)
    (G : ODE) (caps : ODECaps G B J) {T : Finset K} (hT : T⊆Γ)
    (roots : ∀ γ∈T, fixedAt G (F.scalar γ)=0) : T.card ≤ b.fixedFee B J := by
  cases b
  · exact EarlyJoinBridgeRates.fixed_count F hi guard G caps hT roots

def curveUnit : Band → ℕ → ℚ
  | near => EarlyJoinBridgeRates.curveUnit

structure RateOK (b : Band) (a h : ℚ) : Prop where
  degree : ((p+1 : ℕ) : ℚ)/81 ≤ a
  height : 0 ≤ h
  interpolation : ∀ g : ℕ, 0 < g → g ≤ 80 →
    max 0 (1-a*g/((p+1 : ℕ) : ℚ))*b.curveUnit g ≤ h

theorem curve_count (b : Band) {u del} {M : Model u del} {Γ}
    (F : Family M Γ) (hi : M.overhead.toNat ≤ b.last)
    {a h globalCap : ℚ} (hu : b.RateOK a h) (C : CutCover)
    (hglobal : (C.cost 0 : ℚ) ≤ globalCap)
    (hdegree : min globalCap (C.cost 0 : ℚ) ≤ a) (hp : C.cost 0 < p) :
    ((EarlyJoinBridgeRates.curveMarks F C).card : ℚ) ≤ a*(C.cost 0 : ℚ)+h*(C.cost 1 : ℚ)+C.cost 0 := by
  cases b
  · exact EarlyJoinBridgeRates.rated_curve_count F (EarlyJoinBridgeRates.curve_tariff F hi)
      ⟨hu.degree, hu.height, hu.interpolation⟩ C hglobal hdegree hp

end Band

end
end Lower6960.EarlyJoinBridgeMain
end Z6969Source0608

section Z6969Source0609
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.EarlyJoinBridgeMain
noncomputable section
variable {sched : Plan}

local notation "freeShape" => (Plan.freeShape sched)
local notation "movingShape" => (Plan.movingShape sched)
local notation "reserve" => (Plan.reserve sched)
local notation "initialCap" => (Plan.initialCap sched)
local notation "cutShape" => (Plan.cutShape sched)

open Finset Polynomial
open K1 (K)
open K1_14 (Jet atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass mass_mono weight dot CutCover emptyCut)
open P1_7_4 (Mass massQ massQ_mono dotQ pairedCap weightedBill bill_bound)
open Mid6971RescueGeometry (Model Family OnMark label_injective beforeCuts)
open scoped Classical BigOperators


local notation "initialMass" => (Plan.initialMass sched)
local notation "history" => (Plan.history sched)

theorem Initial.cap_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (n : ℕ) (k : Fin 4) : massQ (ini.kept n) k ≤ initialMass k := by
  exact (Nat.cast_le (α:=ℚ)).mpr ((mass_mono
    ((filter_subset _ _).trans subset_union_right) k).trans (ini.fits k))

theorem Initial.cap_kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<sched.count) (k : Fin 4) : massQ (ini.kept i) k≤history i k := by
  induction i with
  | zero => rw [R.valid.history_zero]; exact ini.cap_initial _ _
  | succ i ih =>
    have hl : i < sched.last := Nat.lt_of_succ_lt_succ hi
    have hstep := R.valid.history_step ⟨i,hl⟩ k
    dsimp only at hstep
    exact (le_min ((massQ_mono (ini.kept_anti (Nat.le_succ i)) k).trans (ih (by omega)))
      (ini.stage_mass ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k)).trans hstep

theorem Initial.cap_live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<sched.count) (k : Fin 4) : massQ (ini.live i) k≤history i k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_kept hi k

theorem Initial.live_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<sched.count) (k : Fin 4) : massQ (ini.live i) k ≤ initialMass k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_initial _ k


def Plan.cutWeight (s : Plan) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => weight (s.cutShape i) fee k

def Plan.seedLimit (s : Plan) : ℚ := weightedBill s.count (s.cutWeight 0) s.history
def Plan.pointLimit (s : Plan) : ℚ := weightedBill s.count (s.cutWeight 2) (fun _ => s.initialMass)
def Plan.initialSeedLimit (s : Plan) : ℕ := (K1.p+1)*s.initialCap 2+s.initialCap 3
def Plan.contentLimit (s : Plan) : ℕ := (K1.p+1)*(s.freeShape 0).U
def Plan.fixedLimit (s : Plan) (band : Band) : ℕ :=
  ∑ i : Fin s.count, (band.fixedFee (s.freeShape i).B (s.freeShape i).J +
    band.fixedFee (s.movingShape i).B (s.movingShape i).J)

local notation "cutWeight" => (Plan.cutWeight sched)
local notation "seedLimit" => (Plan.seedLimit sched)
local notation "pointLimit" => (Plan.pointLimit sched)
local notation "initialSeedLimit" => (Plan.initialSeedLimit sched)
local notation "contentLimit" => (Plan.contentLimit sched)

theorem Initial.ordinary_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)).card ≤ initialCap 0 := by
  apply (card_le_card_of_injOn (fun γ=>atX (R.family.scalar γ))
    (fun _ hγ=>(mem_filter.mp hγ).2) ?_).trans ini.ordinate_cap
  intro γ hγ δ hδ eq
  exact R.family.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1
    (K1_14_3.scalar_atX_injective eq)

theorem Initial.seed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))).card ≤ initialSeedLimit := by
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))) (label_injective M).injOn ini.seed
    (ini.seed_cap.trans_lt (R.valid.initial_small 2)) (fun _ hγ=>(mem_filter.mp hγ).2)
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.seed_cap) ini.seed_points)

theorem Initial.content_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤contentLimit := by
  let C : K1_14_3.SeedCover := ⟨ini.content,ini.content_ne,∅⟩
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)) (label_injective M).injOn C
    (ini.content_cap.trans_lt (R.valid.free_seed_small 0)) (fun _ hγ=>Or.inl (mem_filter.mp hγ).2)
  exact (by simpa only [C,card_empty,Nat.add_zero] using bound :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤(K1.p+1)*ini.content.totalDegree)
    |>.trans (Nat.mul_le_mul_left _ ini.content_cap)

theorem Rows.fixed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) (band : Band) (hi : M.overhead.toNat≤band.last) :
    R.fixedMarks.card≤sched.fixedLimit band := by
  calc
    _ ≤ ∑ i : Fin sched.count, (R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation).card :=
      card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
      (band.fixed_count R.family hi (R.valid.free_ode_guard i) _ (R.fixedFree i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2))
      (band.fixed_count R.family hi (R.valid.moving_ode_guard i) _ (R.fixedMoving i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2)))

structure CutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) where
  cover : ℕ→CutCover
  cost : ∀ i<sched.count,∀ fee,(cover i).cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))
  covers : ∀ i<sched.count,∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) →
    γ∈(cover i).direct ∨ ∃ Q∈(cover i).curves,OnMark R.family Q γ

theorem Initial.cutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutBooks ini) := by
  have pick (i : ℕ) : ∃ C : CutCover,i<sched.count →
      (∀ fee,C.cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    by_cases hi : i<sched.count
    · obtain ⟨C,cap,cover⟩ := ini.cutCover noPole residues hi
      exact ⟨C,fun _=>⟨cap,cover⟩⟩
    · exact ⟨emptyCut,fun h=>(hi h).elim⟩
  choose C hC using pick
  exact ⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩

theorem CutBooks.costQ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) {i : ℕ} (hi : i<sched.count) (fee : Fin 3) :
    ((C.cover i).cost fee : ℚ)≤dotQ (cutWeight fee i) (massQ (ini.lost i)) := by
  have bound := (Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
  simpa only [Plan.cutWeight,dotQ,dot,massQ,Nat.cast_sum,Nat.cast_mul] using bound

theorem CutBooks.seed_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) : (∑ i∈range sched.count,((C.cover i).cost 0 : ℚ))≤seedLimit :=
  (sum_le_sum fun _ h=>C.costQ (mem_range.mp h) 0).trans
    (bill_bound sched.count _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.cap_live hi))

def CutBooks.pointMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K := (range sched.count).biUnion fun i=>(C.cover i).direct

theorem CutBooks.point_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) : (C.pointMarks.card : ℚ) ≤ pointLimit := by
  calc
    _ ≤ ∑ i∈range sched.count,((C.cover i).cost 2 : ℚ) := by
      exact_mod_cast (show C.pointMarks.card ≤ ∑ i∈range sched.count,(C.cover i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range sched.count,dotQ (cutWeight 2 i) (massQ (ini.lost i)) :=
      sum_le_sum fun i h=>C.costQ (mem_range.mp h) 2
    _ ≤ _ := bill_bound sched.count _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.live_initial hi)

private def Initial.jointLive {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit∪ini.parents
  | i+1 => ini.live i

private def Initial.jointLost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit
  | i+1 => ini.lost i

/-- The rank exit and the seventeen cut bins spend a single weighted
history, starting from the mass of the initial proper cover. -/
theorem Initial.joint_bill_with_final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range sched.count,dotQ (cut i) (massQ (ini.lost i))) +
      dotQ (P1_7_4.running (beforeCuts rank cut) (sched.count+1)) (massQ ini.final) ≤
      weightedBill (sched.count+1) (beforeCuts rank cut) (beforeCuts (initialMass) (history)) := by
  have bill := P1_7_4.bill_bound_with_final (sched.count+1) (beforeCuts rank cut) (beforeCuts (initialMass) (history))
    ini.jointLive ini.jointLost ?_ ?_ ?_
  · rw [sum_range_succ'] at bill
    have final : ini.jointLive (sched.count+1) = ini.final := by simp [Initial.jointLive,Initial.live]
    simp only [beforeCuts,Initial.jointLost,final] at bill
    linarith only [bill]
  · intro i hi
    cases i with
    | zero => simpa only [Initial.jointLive,ini.live_zero] using
        (subset_union_right : ini.parents⊆ ini.rankExit∪ini.parents)
    | succ i => exact ini.next_sub (by omega)
  · intro i hi
    cases i with
    | zero =>
      intro J mem
      apply mem_sdiff.mpr
      refine ⟨mem_union_left _ mem,?_⟩
      rw [Initial.jointLive,ini.live_zero]
      exact fun h=>(disjoint_left.mp ini.disjoint) mem h
    | succ i => exact subset_rfl
  · intro i hi k
    cases i with
    | zero => exact (Nat.cast_le (α:=ℚ)).mpr (ini.fits k)
    | succ i => exact ini.cap_live (by omega) k


theorem Initial.joint_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range sched.count,dotQ (cut i) (massQ (ini.lost i))) ≤
      weightedBill (sched.count+1) (beforeCuts rank cut) (beforeCuts initialMass history) :=
  (le_add_of_nonneg_right (P1_7_4.final_credit_nonneg (sched.count+1) (beforeCuts rank cut) ini.final)).trans
    (ini.joint_bill_with_final rank cut)


end
end Lower6960.EarlyJoinBridgeMain
end Z6969Source0609

section Z6969Source0610
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.EarlyJoinBridgeMain
noncomputable section

open Finset
open K1 (p)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass)
open P1_7_4 (Mass dotQ weightedBill running)
open Mid6971RescueGeometry (beforeCuts)
open scoped BigOperators

structure Pricing where
  tau : ℚ
  pivotScale : ℚ
  degreeRates : List ℕ
  heightRates : List ℕ
  retainedCredit : Fin 4 → ℕ
  fee : ℕ

namespace Pricing

def degreeRate (x : Pricing) (i : ℕ) : ℕ := x.degreeRates.getD i 0
def heightRate (x : Pricing) (i : ℕ) : ℕ := x.heightRates.getD i 0

def rankB (s : Plan) : ℕ := s.initialCap 2+2
def rankJ (s : Plan) : ℕ := s.initialCap 1+1
def pivot (x : Pricing) (s : Plan) : ℚ := min (x.pivotScale * rankJ s) (x.tau*rankB s)

def rankWeight (x : Pricing) (s : Plan) (b : Band) : Mass :=
  ![0,4*b.lambda*rankB s*x.tau+b.mu-4*b.lambda*x.pivot s,
    4*b.lambda*rankJ s*(1-x.tau)+rankB s,0]

def rankRound (x : Pricing) (s : Plan) (b : Band) : ℚ :=
  x.rankWeight s b 1 + 2*x.rankWeight s b 2 + 2*b.lambda*(x.pivot s)^2 + 1

def lossWeight (x : Pricing) (s : Plan) (i : ℕ) : Mass :=
  fun k => (x.degreeRate i : ℚ)*s.cutWeight 0 i k+(x.heightRate i : ℚ)*s.cutWeight 1 i k

def lossLimit (x : Pricing) (s : Plan) (b : Band) : ℚ :=
  weightedBill (s.count+1) (beforeCuts (x.rankWeight s b) (x.lossWeight s))
    (beforeCuts s.initialMass s.history)+s.seedLimit+x.rankRound s b

def mainFee (x : Pricing) (s : Plan) (b : Band) : ℕ :=
  (x.lossLimit s b).ceil.toNat+s.pointLimit.ceil.toNat+s.initialSeedLimit+s.initialCap 0+
    s.fixedLimit b+s.contentLimit

def charge (x : Pricing) (S : Finset (Ideal Ambient)) : ℕ :=
  ∑ k : Fin 4, x.retainedCredit k * mass S k

private def heightTerms (b : Band) (a : ℕ) : List ℚ :=
  (List.range 80).map (fun i : ℕ =>
    let g := i+1
    max 0 (1-(a : ℚ)*(g : ℚ)/((p+1 : ℕ) : ℚ))*b.curveUnit g)

def heightBound (b : Band) (a : ℕ) : ℚ := (heightTerms b a).foldr max 0

private theorem le_max_fold {q : ℚ} {terms : List ℚ} (mem : q∈terms) :
    q ≤ terms.foldr max 0 := by
  induction terms with
  | nil => simp at mem
  | cons a rest ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with eq | h
    · exact eq.symm ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem height_spec (b : Band) (a g : ℕ) (pos : 0<g) (small : g≤80) :
    max 0 (1-(a : ℚ)*g/((p+1 : ℕ) : ℚ))*b.curveUnit g ≤ heightBound b a := by
  apply le_max_fold
  unfold heightTerms
  apply List.mem_map.mpr
  refine ⟨g-1,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1≤g)]

/-- These are closed arithmetic checks of the saved schedule, not geometric conditions. -/
structure Valid (x : Pricing) (s : Plan) (b : Band) : Prop where
  seed_limit_small : s.seedLimit < (p : ℚ)
  tau_nonneg : 0 ≤ x.tau
  tau_le_one : x.tau ≤ 1
  rank_guard : rankB s<p ∧ 0≤x.rankWeight s b 1 ∧ 0≤x.rankWeight s b 2
  rates : ∀ i : Fin s.count,
    ((p+1 : ℕ) : ℚ)/81 ≤ (x.degreeRate i.val : ℚ) ∧
      min s.seedLimit (dotQ (s.cutWeight 0 i.val) (s.history i.val)) ≤ (x.degreeRate i.val : ℚ) ∧
      heightBound b (x.degreeRate i.val) ≤ (x.heightRate i.val : ℚ)
  retained : ∀ k, (x.retainedCredit k : ℚ) ≤
    running (beforeCuts (x.rankWeight s b) (x.lossWeight s)) (s.count+1) k
  fee_bound : x.mainFee s b ≤ x.fee

theorem Valid.rate_spec {x s b} (v : Valid x s b) {i : ℕ} (hi : i<s.count) :
    b.RateOK (x.degreeRate i) (x.heightRate i) ∧
      min s.seedLimit (dotQ (s.cutWeight 0 i) (s.history i)) ≤ x.degreeRate i := by
  obtain ⟨base,degree,height⟩ := v.rates ⟨i,hi⟩
  exact ⟨⟨base,Nat.cast_nonneg _,fun g hp hg => (height_spec b _ g hp hg).trans height⟩,degree⟩

end Pricing

end
end Lower6960.EarlyJoinBridgeMain
end Z6969Source0610

section Z6969Source0611
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.EarlyJoinBridgeMain
noncomputable section

open Finset
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated evaluated_mono evaluated_shape nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open PrefixRows (Common)
open EarlyJoinBridgeKnownHelper
open Checkpoint.MidJoinStockWindow
open Research6966

/-- A bank-indexed schedule produces the same named helper on either verified height band. -/
theorem rows {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (sched : Plan) (valid : sched.Valid) {first last extra a low floor : ℕ} {outer : P1_7.Bank}
    (source : sched.Sources first last outer extra a low floor)
    (firstPos : 0 < first) (lastSafe : last ≤ 131070)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (known : Common (evaluated Crt (word M) outer.shape
      (HelperSource.cutoffCount outer.shape 179720 M.overhead.toNat 10-1)) G)
    (degree : a ≤ jetDegree G) (seed : low ≤ seedDegree G)
    (physical : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ R : Rows sched F Crt, R.out.exception = G := by
  classical
  have hh := firstPos.trans_le lo
  have hm := hi.trans lastSafe
  let h := M.overhead.toNat
  have shape : sched.head = ⟨sched.head.bank, sched.head.reserve, a+1, 2, floor+extra, low+1⟩ := by
    rw [← source.level, ← source.slope, ← source.weight, ← source.seed]
  have hw := HelperSource.width_at_height _ 179720 first h _ lo (by omega) source.reserve_fit source.width
  obtain ⟨ends, cover⟩ := source.physical
  obtain ⟨left, right, hlo, hhi, rmax, cert⟩ := covered cover lo hi
  have narrow := source.narrow.trans_le (Nat.sub_le_sub_left rmax 131071)
  have nz := restricted_nonzero sched.head hh hm hlo hhi narrow
    (show 0 < sched.head.slope from source.slope.symm ▸ by decide) cert source.rank hw Crt (word M)
  have above : restricted sched.head Crt (word M) ≤ evaluated Crt (word M) outer.shape
      (HelperSource.cutoffCount outer.shape 179720 h 10-1) := by
    intro P hp
    refine evaluated_mono Crt (word M) (s := sched.head.bank.shape) (s' := outer.shape)
      source.same_m source.same_ord source.same_slope source.seed_le ?_ hp
    change sched.helperCutoff h ≤ HelperSource.cutoffCount outer.shape 179720 h 10-1
    change sched.head.bank.shape.m * 179720 - 2*h*sched.head.reserve - 1 ≤
      outer.shape.m * 179720 - 2*h*10 - 1
    rw [source.same_m]
    exact Nat.sub_le_sub_right
      (Nat.sub_le_sub_left (Nat.mul_le_mul_left (2*h) source.reserve_le) _) 1
  have common := common_of_le above known
  have unique : ∀ Q₁ Q₂, Common (restricted sched.head Crt (word M)) Q₁ →
      Common (restricted sched.head Crt (word M)) Q₂ → IsRelPrime Q₁ Q₂ → False := by
    have extraBound : extra ≤ 131071-h-1 :=
      source.extra_fit.trans (Nat.sub_le_sub_right (Nat.sub_le_sub_left hi _) _)
    exact known_unique sched.head.bank sched.head.reserve a floor low extra hh hm hlo hhi narrow
      source.rank source.seed_small hw (shape ▸ cert) Crt (word M) phys
      (shape ▸ common) degree physical seed extraBound
  have free (i : Fin sched.count) : ∃ Q ∈ evaluated Crt (word M) (sched.freeShape i)
      (sched.freeCutoff h i), Q ≠ 0 := (source.free i).row Crt (word M) hh lo hm
  choose P inside nonzero using free
  obtain ⟨out, eq⟩ := prepare_known P sched.freeShape sched.copies _ _ common nonzero
    (fun i => evaluated_shape Crt (word M) (inside i)) nz
    (fun _ mem => evaluated_shape Crt (word M) mem) unique
  have fw (i : Fin sched.count) : sched.freeCutoff h i + 2*h*sched.reserve i <
      (sched.freeShape i).m*179720 := by
    have w := HelperSource.width_at_height _ 179720 first h _ lo (by omega)
      (source.free i).reserve_fit (source.free i).width
    exact FreeSource.buffered_fit _ 179720 h _ w
  obtain ⟨R, outEq⟩ := rows_from_prepared F Crt valid noPole residues P inside fw
    (FreeSource.buffered_fit _ 179720 h _ hw) out
  exact ⟨R, outEq.trans eq⟩

end
end Lower6960.EarlyJoinBridgeMain
end Z6969Source0611

section Z6969Source0612
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.EarlyJoinBridgeMain
noncomputable section

variable {sched : Plan} {band : Band} {price : Pricing}

local notation "freeShape" => (Plan.freeShape sched)
local notation "movingShape" => (Plan.movingShape sched)
local notation "initialCap" => (Plan.initialCap sched)
local notation "history" => (Plan.history sched)
local notation "cutWeight" => (Plan.cutWeight sched)
local notation "seedLimit" => (Plan.seedLimit sched)
local notation "pointLimit" => (Plan.pointLimit sched)
local notation "initialSeedLimit" => (Plan.initialSeedLimit sched)
local notation "contentLimit" => (Plan.contentLimit sched)
local notation "rankB" => (Pricing.rankB sched)
local notation "rankJ" => (Pricing.rankJ sched)
local notation "rankWeight" => (Pricing.rankWeight price sched band)
local notation "rankRound" => (Pricing.rankRound price sched band)
local notation "lossWeight" => (Pricing.lossWeight price sched)
local notation "degreeRate" => (Pricing.degreeRate price)
local notation "heightRate" => (Pricing.heightRate price)
local notation "lossLimit" => (Pricing.lossLimit price sched band)
local notation "mainFee" => (Pricing.mainFee price sched band)
local notation "retainedCharge" => (Pricing.charge price)
local notation "tau" => (Pricing.tau price)
local notation "pivot" => (Pricing.pivot price sched)
local notation "lambda" => (Band.lambda band)
local notation "mu" => (Band.mu band)

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open HighCore82268JointRank (fixed_fee_linear)
open Mid6971RescueGeometry (Model Family OnMark OnSurface word beforeCuts)
open P1_7_4_3 (mix)
open scoped Classical BigOperators
open EarlyJoinBridgeRates (curveMarks mem_curveMarks)
def Initial.rankMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>∃ J∈ini.rankExit,OnMark R.family J γ)
theorem Initial.rank_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) (checked : price.Valid sched band) (hi : M.overhead.toNat≤band.last) :
    (ini.rankMarks.card : ℚ)≤dotQ rankWeight (massQ ini.rankExit)+rankRound := by
  let S := ini.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := ini.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ initialCap k :=
    (mass_mono (subset_union_left : S⊆ini.rankExit∪ini.parents) k).trans (ini.fits k)
  have hBm : B≤mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J≤mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B≤rankB := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J≤rankJ := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
  have hB2 : 2≤B := le_max_left _ _
  have hJ1 : 1≤J := le_max_left _ _
  have hJB : J≤B := max_le (by omega) (min_le_right _ _)
  have degree : E.natDegree≤B := by
    have top : E.coeff E.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
    have hn : (E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree≠0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr top
    exact (Nat.le_add_left _ _).trans ((caps.2.2 _ _ hn).trans (le_max_right _ _))
  have ocaps : ODECaps E B J := ⟨caps.1,(le_min caps.2.1 degree).trans (le_max_right _ _),
    fun j i hz => (caps.2.2 j i hz).trans (le_max_right _ _)⟩
  obtain ⟨small,cJ,cB⟩ := checked.rank_guard
  have guard : ODEGuard B J := ⟨hB2,hJ1,hJB,hB.trans_lt small⟩
  have count : ini.rankMarks.card≤band.fixedFee B J :=
    band.fixed_count R.family hi guard E ocaps (filter_subset _ _)
      (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := fixed_fee_linear lambda mu tau pivot band.lambda_nonneg band.mu_nonneg
    checked.tau_nonneg checked.tau_le_one hJB hB hJ
  have fee : (band.fixedFee B J : ℚ) ≤
      rankWeight 1 * J + rankWeight 2 * B + 2*lambda*pivot^2+1 := by
    rw [band.fixedFee_eq]
    exact lin
  have hJq : (J : ℚ)≤(mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ)≤(mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ rankWeight (massQ ini.rankExit) =
      rankWeight 1 * (mass S 1 : ℚ)+rankWeight 2 * (mass S 2 : ℚ) := by
    simp [dotQ,Pricing.rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,Pricing.rankRound]
  linarith only [hjfee,hbfee]
private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ)≤q) : a≤q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) (checked : price.Valid sched band) (hiM : M.overhead.toNat≤band.last) {i : ℕ} (hi : i<sched.count) :
    ((curveMarks R.family (C.cover i)).card : ℚ)≤
      dotQ (lossWeight i) (massQ (ini.lost i))+((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ)≤seedLimit :=
    (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ)≤ dotQ (cutWeight 0 i) (history i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
      (fun k=>(massQ_mono sdiff_subset k).trans (ini.cap_live hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt checked.seed_limit_small
  obtain ⟨ok,degree⟩ := checked.rate_spec hi
  have count := band.curve_count R.family hiM ok (C.cover i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  calc
    _ ≤ (degreeRate i : ℚ)*((C.cover i).cost 0 : ℚ) +
          (heightRate i : ℚ)*((C.cover i).cost 1 : ℚ)+((C.cover i).cost 0 : ℚ) := count
    _ ≤ (degreeRate i : ℚ)*dotQ (cutWeight 0 i) (massQ (ini.lost i)) +
          (heightRate i : ℚ)*dotQ (cutWeight 1 i) (massQ (ini.lost i)) +
          ((C.cover i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl
def CutBooks.lossMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R} (C : CutBooks ini) :
    Finset K := ini.rankMarks ∪ (range sched.count).biUnion (fun i=>curveMarks R.family (C.cover i))
theorem retainedCharge_cast_le (checked : price.Valid sched band) (S : Finset (Ideal Ambient)) :
    (retainedCharge S : ℚ) ≤
      dotQ (P1_7_4.running (beforeCuts rankWeight lossWeight) (sched.count+1)) (massQ S) := by
  unfold Pricing.charge dotQ massQ
  push_cast
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
    (checked.retained k) (Nat.cast_nonneg _))

theorem CutBooks.loss_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) (checked : price.Valid sched band) (hi : M.overhead.toNat≤band.last) : C.lossMarks.card + retainedCharge ini.final ≤ (lossLimit).ceil.toNat := by
  apply card_round
  have cum : (C.lossMarks.card : ℚ) ≤ (ini.rankMarks.card : ℚ) +
      ∑ i∈range sched.count,((curveMarks R.family (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ ini.rankMarks.card +
      ∑ i∈range sched.count,(curveMarks R.family (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have sum_cuts := sum_le_sum (fun _ mem=>C.curve_bin_count checked hi (mem_range.mp mem))
    (s:=range sched.count)
  rw [sum_add_distrib] at sum_cuts
  have both := add_le_add (ini.rank_count checked hi) sum_cuts
  have joint := ini.joint_bill_with_final rankWeight lossWeight
  have seed := C.seed_bill
  have total := cum.trans both
  have retained := retainedCharge_cast_le checked ini.final
  push_cast
  unfold Pricing.lossLimit
  linarith only [total, joint, seed, retained]
def Initial.seedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))
def Initial.ordinateMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)
def Initial.contentMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)
def CutBooks.paid {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  (C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks) ∪ (R.fixedMarks ∪ ini.contentMarks)
theorem CutBooks.paid_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) (checked : price.Valid sched band) (hi : M.overhead.toNat≤band.last) : C.paid.card + retainedCharge ini.final ≤ mainFee := by
  have combined := card_union_le
    ((C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks)) (R.fixedMarks ∪ ini.contentMarks)
  have left := card_union_le (C.lossMarks ∪ C.pointMarks) (ini.seedMarks ∪ ini.ordinateMarks)
  have cuts := card_union_le C.lossMarks C.pointMarks
  have low := card_union_le ini.seedMarks ini.ordinateMarks
  have fixed := card_union_le R.fixedMarks ini.contentMarks
  have loss := C.loss_count checked hi
  have points := card_round C.point_bill
  have seeds : ini.seedMarks.card ≤ initialSeedLimit := ini.seed_count
  have ordinates : ini.ordinateMarks.card ≤ initialCap 0 := ini.ordinary_count
  have content : ini.contentMarks.card ≤ contentLimit := ini.content_count
  have fixedCard := R.fixed_count band hi
  unfold Pricing.mainFee CutBooks.paid
  omega
theorem Rows.main_prefix {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (checked : price.Valid sched band) (hi : M.overhead.toNat≤band.last) (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      C.paid.card + retainedCharge ini.final ≤ price.fee ∧
      (∀ k, massQ ini.final k ≤ history sched.last k) ∧
      (∀ q∈S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S, ∃ J∈ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks, γ∈C.paid ∨ ∃ q∈S, OnSurface F q γ := by
  obtain ⟨ini⟩ := R.initial_cover
  obtain ⟨C⟩ := ini.cutBooks noPole residues
  obtain ⟨S, geom, origin, surface⟩ := ini.terminal_surfaces_with_origins
  refine ⟨ini, C, S, (C.paid_count checked hi).trans checked.fee_bound, ?_, geom, origin, ?_⟩
  intro k
  exact (massQ_mono (filter_subset _ _) k).trans (ini.cap_kept (Nat.lt_succ_self sched.last) k)
  intro γ hγ
  rcases ini.covers γ hγ with fixed | content | seed | ord | rank | ⟨J,mem,on⟩
  · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,content⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ,seed⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,ord⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
  · rcases ini.retained_or_lost mem with final | ⟨i,hi,lost⟩
    · exact Or.inr (surface γ hγ ⟨J,final,on⟩)
    · rcases C.covers i hi γ hγ ⟨J,lost,on⟩ with point | ⟨Q,hQ,hmark⟩
      · have mark : γ∈C.pointMarks := mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ mark)))
      · have mark : γ∈(range sched.count).biUnion (fun i=>curveMarks R.family (C.cover i)) :=
          mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=R.family) hγ hQ hmark⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))

end
end Lower6960.EarlyJoinBridgeMain
end Z6969Source0612

section Z6969Source0613
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000

namespace Lower6960.EarlyJoinBridgeMain
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2 (toJet)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open P1_7_4 (massQ)
open Mid6971RescueGeometry (Model Family word OnSurface)
open PrefixRows (Common)
open Research6966

/-- The shared main endpoint constructs the real rows, surfaces and finite paid set
from a schedule of verified physical banks and checked numerical data. -/
theorem main_prefix {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (sched : Plan) (valid : sched.Valid) (band : Band) (price : Pricing)
    (priced : price.Valid sched band)
    {first extra a low floor : ℕ} {outer : P1_7.Bank}
    (source : sched.Sources first band.last outer extra a low floor)
    (firstPos : 0 < first)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ band.last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (known : Common (evaluated Crt (word M) outer.shape
      (HelperSource.cutoffCount outer.shape 179720 M.overhead.toNat 10-1)) G)
    (degree : a ≤ jetDegree G) (seed : low ≤ seedDegree G)
    (physical : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ (R : Rows sched F Crt) (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      R.out.exception = G ∧ C.paid.card + price.charge ini.final ≤ price.fee ∧
      (∀ k, massQ ini.final k ≤ sched.history sched.last k) ∧
      (∀ q∈S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S, ∃ J∈ini.final, q.asIdeal = J.comap toJet) ∧
      ∀ γ∈R.marks, γ∈C.paid ∨ ∃ q∈S, OnSurface F q γ := by
  have safe : band.last ≤ 131070 := by cases band <;> decide
  obtain ⟨R, identity⟩ := rows F Crt sched valid source firstPos safe lo hi noPole residues phys known degree seed physical
  obtain ⟨ini, C, S, paid, massCap, regular, origins, covered⟩ :=
    R.main_prefix priced hi noPole residues
  exact ⟨R, ini, C, S, identity, paid, massCap, regular, origins, covered⟩

end
end Lower6960.EarlyJoinBridgeMain
end Z6969Source0613
