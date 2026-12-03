import ProximityPrize.SubmissionLower.CP_MidJoinStockMainBase
import ProximityPrize.SubmissionLower.CP_MidJoinStockMainEngine
import ProximityPrize.SubmissionLower.R6966ProofOdeSurfaceBridge
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescueBase
import ProximityPrize.SubmissionLower.Z6969PoleFast
set_option Elab.async false

-- merge9 module CP_MidJoinStockRescueEngine
section Merged_CP_MidJoinStockRescueEngine

namespace Lower6960.Stock6971Math
abbrev lambda := Stock6971Main.Band.lambda .middle
abbrev mu := Stock6971Main.Band.mu .middle
theorem fixedFee_eq (B J : ℕ) :
    Stock6971Rates.fixedFee B J =
      (P1_7_4_3.mix B J (mu+2*lambda*(B-1 : ℕ))
        (min (mu+2*lambda*(B-1 : ℕ)) (lambda*(2*J-1 : ℕ)))).ceil.toNat+B^2 :=
  Stock6971Main.Band.fixedFee_eq .middle B J
end Lower6960.Stock6971Math
section Z6969Source0636
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Lower6960.Stock6971Rescue

noncomputable section

open Polynomial Finset ProximityPrize.Benchmark
open K1 (K I p)
open K1_14 (Jet FX Shape atX graphEval jetAt)
open K1_14_2 (OnJet)
open K1_14_2_2 (CutCover RowCaps)
open K1_14_2_2_2_1 (jetDegree)
open Mid6971RescueGeometry (Model Family OnMark label_injective)
open Research6966
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open Research6969
open scoped Classical Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

abbrev graphShape (a u : ℕ) : Shape := ⟨0, a, 1, u⟩

abbrev denominator (G : Jet) : Eqn (Fin 2) FX := G.coeff 1
abbrev numerator (G : Jet) : Eqn (Fin 2) FX := -G.coeff 0

def regular (G : Jet) (z : K) (S : Polynomial K) : Prop :=
  evaluate (NativeLostCurve.seed z) (atX S) (denominator G) ≠ 0

private theorem evaluation_eq (P : Eqn (Fin 2) FX) (z : K) (S : Polynomial K) :
    evaluate (NativeLostCurve.seed z) (atX S) P = P.eval₂ (graphEval z) (atX S) := rfl

theorem graph_law {G : Jet} (slope : G.natDegree = 1) {z : K} {S : Polynomial K}
    (root : jetAt G z S = 0) :
    evaluate (NativeLostCurve.seed z) (atX S) (denominator G) * atX S.derivative =
      evaluate (NativeLostCurve.seed z) (atX S) (numerator G) := by
  simp only [evaluation_eq]
  let ev := eval₂RingHom (eval₂RingHom (graphEval z) (atX S)) (atX S.derivative)
  change ev G = 0 at root
  have id := congrArg ev (eq_X_add_C_of_natDegree_le_one slope.le)
  simp only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X] at id
  unfold numerator denominator
  rw [eval₂_neg]
  apply eq_neg_of_add_eq_zero_left
  exact id.symm.trans root

private theorem seed_cap {G : Jet} {a u : ℕ} (caps : RowCaps G (graphShape a u))
    (j i : ℕ) : ((G.coeff j).coeff i).totalDegree ≤ u := by
  by_cases hz : (G.coeff j).coeff i = 0
  · simp [hz]
  · exact (caps j i hz).2.2

theorem coefficient_cap {G : Jet} {a u : ℕ} (caps : RowCaps G (graphShape a u)) (j : ℕ) :
    cap (fun _ => 1) u (G.coeff j) := by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  change m.weight (fun _ => 1) ≤ u
  rw [← Finsupp.degree_eq_weight_one]
  exact (MvPolynomial.le_totalDegree hm).trans (seed_cap caps j i)

private theorem denominator_degree {G : Jet} {a u : ℕ} (caps : RowCaps G (graphShape a u)) :
    (denominator G).natDegree ≤ a - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hn
  have hb := (caps 1 i hn).1
  change i + 1 ≤ a at hb
  omega

private theorem numerator_degree {G : Jet} {a u : ℕ} (caps : RowCaps G (graphShape a u)) :
    (numerator G).natDegree ≤ a := by
  rw [show numerator G = -G.coeff 0 from rfl, natDegree_neg]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hn
  have hb := (caps 0 i hn).1
  change i + 0 ≤ a at hb
  omega

theorem regular_cut_count {u₀ deleted} {M : Model u₀ deleted} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ) (C : CutCover)
    (inside : ∀ z∈T, ∃ Q∈C.curves, OnMark F Q z)
    {G : Jet} {a u d : ℕ} (ha : 2 ≤ a) (hu : 0 < u) (slope : G.natDegree = 1)
    (caps : RowCaps G (graphShape a u))
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z) = 0)
    (good : ∀ z∈T, regular G (M.label z) (F.scalar z))
    (dp : 0 < d) (gap : d < 179720) (deg : ∀ z∈T, (F.scalar z).natDegree ≤ d) :
    (T.card : ℚ) ≤ ((u * C.cost 0 + (a-1) * C.cost 1 : ℕ) : ℚ) *
      MarkedAdaptive.price 262144 d 179720 := by
  have bcap : cap (fun _ => 1) u (numerator G) := by
    intro i
    rw [show numerator G = -G.coeff 0 from rfl, coeff_neg]
    exact Submodule.neg_mem _ (coefficient_cap caps 0 i)
  have possible : 179720 ≤ Fintype.card I := by
    rw [IRSProfile.card_index]
    decide
  have tame : d < p := gap.trans (by decide)
  have numDegree : (numerator G).natDegree ≤ a - 1 + 1 :=
    (numerator_degree caps).trans (by omega)
  have bound := NativeLostCurve.cut_count F sub C inside
    (show 1 ≤ a - 1 by omega) hu dp gap possible tame
    (denominator G) (numerator G) (denominator_degree caps) numDegree (coefficient_cap caps 1)
    bcap deg (fun z hz => graph_law slope (roots z hz)) good
  simpa only [IRSProfile.card_index] using bound

theorem singular_count {u₀ deleted} {M : Model u₀ deleted} {Γ T : Finset K}
    (F : Family M Γ) {G : Jet} {a u : ℕ} (prime : Prime G) (slope : G.natDegree = 1)
    (caps : RowCaps G (graphShape a u)) (small : (2 * a - 1) * u < p)
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z) = 0)
    (bad : ∀ z∈T, ¬ regular G (M.label z) (F.scalar z)) :
    T.card ≤ (2 * a - 1) * ((p + 1) * u) := by
  let H := PhysicalHelperTariff.graphOf G
  let N := PhysicalHelperTariff.realization prime slope
  have prim := PhysicalHelperTariff.primitive prime slope
  have graph : H.graphDegree ≤ a := by
    rw [← HelperWeightCap.native_degree N prim]
    apply (K1_14_2_2_2_1.jetDegree_le G a).mpr
    intro j i nz
    exact (caps j i nz).1
  have char : (2 * H.graphDegree - 1) * u < p := by
    exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ graph) _)).trans_lt small
  have coeff (j i : ℕ) (z : Fin 2) : ((G.coeff j).coeff i).degreeOf z ≤ u :=
    (((G.coeff j).coeff i).degreeOf_le_totalDegree z).trans (seed_cap caps j i)
  have zeros (z : K) (hz : z∈T) :
      (G.coeff 1).eval₂ (graphEval (M.label z)) (atX (F.scalar z)) = 0 := by
    have hb := not_ne_iff.mp (bad z hz)
    simpa only [regular, denominator, evaluation_eq] using hb
  have other (z : K) (hz : z∈T) :
      (-G.coeff 0).eval₂ (graphEval (M.label z)) (atX (F.scalar z)) = 0 := by
    have law := graph_law slope (roots z hz)
    rw [evaluation_eq, evaluation_eq, zeros z hz, zero_mul] at law
    exact law.symm
  have bound := NativeGraphExceptional.singular_count N prim (fun _ => u) coeff char
    T M.label (label_injective M).injOn (fun z => atX (F.scalar z)) zeros other
  exact bound.trans (by
    have rate : 2 * H.graphDegree - 1 ≤ 2 * a - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left _ graph) _
    calc
      _ ≤ (2 * a - 1) * (u + p * u) := Nat.mul_le_mul_right _ rate
      _ = _ := by ring)


end
end Lower6960.Stock6971Rescue
end Z6969Source0636

section Z6969Source0637
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.Stock6971Rescue.Invoice
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet atX jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient fixedAt ODE)
open K1_14_2_2 (ODECaps RowCaps mass mass_mono weight dot)
open K1_14_3 (seed_count scalar_atX_injective)
open P1_7_4 (Mass massQ dotQ dotQ_scale_add weightedBill bill_bound ODEGuard)
open HighCore82268JointRank (fixed_fee_linear)
open Stock6971Math (lambda mu fixedFee_eq)
open Stock6971Rates (fixedFee fixed_count fixed_word endpointDegree)
open Mid6971RescueGeometry (Model Family OnMark label_injective beforeCuts)
open Research6969
open scoped BigOperators Classical

private theorem ceil_up (q : ℚ) : q ≤ (q.ceil.toNat : ℚ) := by
  have hn : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact Rat.le_ceil.trans hn

private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ) ≤ q) : a ≤ q.ceil.toNat := by
  exact_mod_cast bound.trans (ceil_up q)

def incidence : ℚ := MarkedAdaptive.price 262144 endpointDegree 179720
def seedRate (u : ℕ) : ℕ := (incidence * u).ceil.toNat + 4
def ordRate (a : ℕ) : ℕ := (incidence * (a - 1 : ℕ) + mu).ceil.toNat + 4

theorem seed_le (u : ℕ) : incidence * u ≤ (seedRate u : ℚ) :=
  (ceil_up _).trans (by exact_mod_cast Nat.le_add_right _ 4)

theorem ord_le (a : ℕ) : incidence * (a - 1 : ℕ) ≤ (ordRate a : ℚ) := by
  have h : incidence * (a - 1 : ℕ) ≤ incidence * (a - 1 : ℕ) + mu :=
    le_add_of_nonneg_right (by decide +kernel)
  exact h.trans ((ceil_up _).trans (by exact_mod_cast Nat.le_add_right _ 4))

def rankB (plan : Plan) : ℕ := plan.initialCap 2 + 2
def rankJ (plan : Plan) : ℕ := plan.initialCap 1 + 1
def pivot (plan : Plan) (τ scale : ℚ) : ℚ := min (scale * rankJ plan) (τ * rankB plan)
def rankWeight (plan : Plan) (τ scale : ℚ) : Mass :=
  ![0, 4*lambda*rankB plan*τ + mu - 4*lambda*pivot plan τ scale,
    4*lambda*rankJ plan*(1-τ) + rankB plan, 0]
def rankRound (plan : Plan) (τ scale : ℚ) : ℚ :=
  rankWeight plan τ scale 1 + 2*rankWeight plan τ scale 2 + 2*lambda*(pivot plan τ scale)^2 + 1

variable {u₀ deleted} {M : Model u₀ deleted} {Γ} {F : Family M Γ}
variable {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan}
variable (R : Run F Crt G plan)

def rankMarks : Finset K :=
  Γ.filter (fun γ => ∃ J∈R.initial.rankExit, OnMark F J γ)
def seedMarks : Finset K :=
  Γ.filter (fun γ => R.initial.seeds.Covers (M.label γ))
def ordinateMarks : Finset K :=
  Γ.filter (fun γ => atX (F.scalar γ) ∈ R.initial.ordinates)
def singularMarks (G : Jet) : Finset K :=
  Γ.filter (fun γ => ¬ regular G (M.label γ) (F.scalar γ))

theorem seed_count : (seedMarks R).card ≤ (p+1) * plan.initialCap 2 + plan.initialCap 3 := by
  have h := K1_14_3.seed_count (T := seedMarks R) (label_injective M).injOn R.initial.seeds
    (R.initial.seed_degree.trans_lt (plan.initial_small 2)) (fun _ hγ => (mem_filter.mp hγ).2)
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ R.initial.seed_degree) R.initial.seed_points)

theorem ordinate_count : (ordinateMarks R).card ≤ plan.initialCap 0 := by
  apply (card_le_card_of_injOn (fun γ => atX (F.scalar γ))
    (fun _ hγ => (mem_filter.mp hγ).2) ?_).trans R.initial.ordinate_card
  intro γ hγ δ hδ same
  exact F.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1 (scalar_atX_injective same)

theorem rank_count (hi : M.overhead.toNat ≤ 2579) {τ scale : ℚ} (htau : 0 ≤ τ) (htau' : τ ≤ 1)
    (small : rankB plan < p) :
    ((rankMarks R).card : ℚ) ≤ dotQ (rankWeight plan τ scale) (massQ R.initial.rankExit) +
      rankRound plan τ scale := by
  let S := R.initial.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E, caps, roots⟩ := R.initial.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ plan.initialCap k :=
    (mass_mono (subset_union_left : S ⊆ R.initial.rankExit ∪ R.initial.parents) k).trans
      (R.initial.fits k)
  have hBm : B ≤ mass S 2 + 2 := max_le (by omega) (by omega)
  have hJm : J ≤ mass S 1 + 1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B ≤ rankB plan := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J ≤ rankJ plan := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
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
  have guard : ODEGuard B J := ⟨le_max_left _ _, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), hJB, hB.trans_lt small⟩
  have count : (rankMarks R).card ≤ fixedFee B J :=
    fixed_count F hi guard E ocaps (filter_subset _ _)
      (fun γ hγ => roots γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
  have lin := fixed_fee_linear lambda mu τ (pivot plan τ scale)
    (by decide +kernel) (by decide +kernel) htau htau' hJB hB hJ
  have fee : (fixedFee B J : ℚ) ≤ rankWeight plan τ scale 1 * J +
      rankWeight plan τ scale 2 * B + 2*lambda*(pivot plan τ scale)^2 + 1 := by
    rw [fixedFee_eq]
    exact lin
  have pmax : pivot plan τ scale ≤ τ * rankB plan := min_le_right _ _
  have hlambda : (0 : ℚ) ≤ 4 * lambda := by decide +kernel
  have hmu : (0 : ℚ) ≤ mu := by decide +kernel
  have cj : 0 ≤ rankWeight plan τ scale 1 := by
    change 0 ≤ 4*lambda*rankB plan*τ + mu - 4*lambda*pivot plan τ scale
    have key := mul_le_mul_of_nonneg_left pmax hlambda
    linarith only [hmu, show 4*lambda*pivot plan τ scale ≤ 4*lambda*rankB plan*τ by
      calc _ ≤ _ := key
           _ = _ := by ring]
  have cB : 0 ≤ rankWeight plan τ scale 2 := by
    change 0 ≤ 4*lambda*rankJ plan*(1-τ) + rankB plan
    exact add_nonneg (mul_nonneg (mul_nonneg hlambda (Nat.cast_nonneg _)) (sub_nonneg.mpr htau'))
      (Nat.cast_nonneg _)
  have hJq : (J : ℚ) ≤ (mass S 1 : ℚ) + 1 := by exact_mod_cast hJm
  have hBq : (B : ℚ) ≤ (mass S 2 : ℚ) + 2 := by exact_mod_cast hBm
  have advanceJ := mul_le_mul_of_nonneg_left hJq cj
  have advanceB := mul_le_mul_of_nonneg_left hBq cB
  have expand : dotQ (rankWeight plan τ scale) (massQ R.initial.rankExit) =
      rankWeight plan τ scale 1 * (mass S 1 : ℚ) + rankWeight plan τ scale 2 * (mass S 2 : ℚ) := by
    simp [dotQ, rankWeight, massQ, Fin.sum_univ_succ, S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [expand, rankRound]
  linarith only [advanceJ, advanceB]

variable {R} (B : Book R)

def cutWeight (fee : Fin 3) (i : ℕ) : Mass := fun k => weight (B.shape i) fee k
def seedLimit : ℚ := weightedBill B.steps (cutWeight B 0) B.capacity
def pointLimit : ℚ := weightedBill B.steps (cutWeight B 2) (fun _ k => plan.initialCap k)

theorem costQ {i : ℕ} (hi : i < B.steps) (fee : Fin 3) :
    ((B.cut i).cost fee : ℚ) ≤ dotQ (cutWeight B fee i) (massQ (B.lost i)) := by
  exact (by simpa only [cutWeight,dotQ,dot,massQ,Book.lost,Nat.cast_sum,Nat.cast_mul] using
    ((Nat.cast_le (α := ℚ)).mpr (B.cut_cost i hi fee)))

theorem seed_bill : (∑ i∈range B.steps, ((B.cut i).cost 0 : ℚ)) ≤ seedLimit B :=
  (sum_le_sum fun _ hi => costQ B (mem_range.mp hi) 0).trans
    (bill_bound B.steps _ _ B.live B.lost (fun i hi => B.next i hi)
      (fun _ _ => subset_rfl) (fun i hi => B.bound i hi))

def pointMarks : Finset K := (range B.steps).biUnion (fun i => (B.cut i).direct)

theorem point_bill : ((pointMarks B).card : ℚ) ≤ pointLimit B := by
  calc
    _ ≤ ∑ i∈range B.steps, ((B.cut i).cost 2 : ℚ) := by
      exact_mod_cast (show (pointMarks B).card ≤ ∑ i∈range B.steps,(B.cut i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range B.steps, dotQ (cutWeight B 2 i) (massQ (B.lost i)) :=
      sum_le_sum fun i hi => costQ B (mem_range.mp hi) 2
    _ ≤ _ := bill_bound B.steps _ _ B.live B.lost (fun i hi => B.next i hi)
      (fun _ _ => subset_rfl) (fun i hi => B.initial_bound i hi)

def regularCutMarks (i : ℕ) : Finset K :=
  Γ.filter (fun γ => regular G (M.label γ) (F.scalar γ) ∧
    ∃ Q∈(B.cut i).curves, OnMark F Q γ)

def lossWeight (a u : ℕ) (i : ℕ) : Mass :=
  fun k => (seedRate u : ℚ) * cutWeight B 0 i k + (ordRate a : ℚ) * cutWeight B 1 i k

theorem curve_count {a u : ℕ} (ha : 2 ≤ a) (hu : 0 < u)
    (slope : G.natDegree = 1) (caps : RowCaps G (graphShape a u))
    (hiM : M.overhead.toNat ≤ 2579)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
    {i : ℕ} (hi : i < B.steps) :
    ((regularCutMarks B i).card : ℚ) ≤ dotQ (lossWeight B a u i) (massQ (B.lost i)) := by
  let T := regularCutMarks B i
  have sub : T ⊆ Γ := filter_subset _ _
  have deg := fixed_word F hiM sub
  have cut := regular_cut_count F sub (B.cut i)
    (fun γ hγ => (mem_filter.mp hγ).2.2) ha hu slope caps
    (fun γ hγ => roots γ (sub hγ)) (fun γ hγ => (mem_filter.mp hγ).2.1)
    (by decide : 0 < endpointDegree) (by decide) deg.degree
  have shape : (T.card : ℚ) ≤ incidence * (u : ℚ) * (B.cut i).cost 0 +
      incidence * (a - 1 : ℕ) * (B.cut i).cost 1 := by
    push_cast at cut
    unfold incidence
    linarith only [cut]
  calc
    _ ≤ (seedRate u : ℚ) * (B.cut i).cost 0 + (ordRate a : ℚ) * (B.cut i).cost 1 :=
      shape.trans (add_le_add (mul_le_mul_of_nonneg_right (seed_le _) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right (ord_le _) (Nat.cast_nonneg _)))
    _ ≤ (seedRate u : ℚ) * dotQ (cutWeight B 0 i) (massQ (B.lost i)) +
        (ordRate a : ℚ) * dotQ (cutWeight B 1 i) (massQ (B.lost i)) :=
      add_le_add (mul_le_mul_of_nonneg_left (costQ B hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (costQ B hi 1) (Nat.cast_nonneg _))
    _ = _ := by rw [dotQ_scale_add]; rfl

def lossMarks : Finset K := rankMarks R ∪ (range B.steps).biUnion (regularCutMarks B)
def paid : Finset K :=
  ((lossMarks B ∪ pointMarks B) ∪ (seedMarks R ∪ ordinateMarks R)) ∪ singularMarks (M := M) (F := F) G

def eventCut (shape : ℕ → K1_14.Shape) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => weight (shape i) fee k

def eventLossWeight (shape : ℕ → K1_14.Shape) (a u : ℕ) (i : ℕ) : Mass :=
  fun k => (seedRate u : ℚ) * eventCut shape 0 i k + (ordRate a : ℚ) * eventCut shape 1 i k

def eventRunning (plan : Plan) (steps : ℕ) (shape : ℕ → K1_14.Shape)
    (a u : ℕ) (τ scale : ℚ) : Mass :=
  P1_7_4.running (beforeCuts (rankWeight plan τ scale) (eventLossWeight shape a u)) (steps + 1)

def eventLossLimit (plan : Plan) (steps : ℕ) (shape : ℕ → K1_14.Shape)
    (capacity : ℕ → Mass) (a u : ℕ) (τ scale : ℚ) : ℚ :=
  weightedBill (steps + 1) (beforeCuts (rankWeight plan τ scale) (eventLossWeight shape a u))
    (beforeCuts (fun k => plan.initialCap k) capacity) +
    weightedBill steps (eventCut shape 0) capacity + rankRound plan τ scale

def eventFee (plan : Plan) (steps : ℕ) (shape : ℕ → K1_14.Shape)
    (capacity : ℕ → Mass) (a u : ℕ) (τ scale : ℚ) : ℕ :=
  (eventLossLimit plan steps shape capacity a u τ scale).ceil.toNat +
    (weightedBill steps (eventCut shape 2) (fun _ k => plan.initialCap k)).ceil.toNat +
    ((p+1)*plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 +
    (2*a-1)*((p+1)*u)

def lossLimit (a u : ℕ) (τ scale : ℚ) : ℚ :=
  eventLossLimit plan B.steps B.shape B.capacity a u τ scale

def fee (a u : ℕ) (τ scale : ℚ) : ℕ :=
  eventFee plan B.steps B.shape B.capacity a u τ scale

theorem eventFee_eq (a u : ℕ) (τ scale : ℚ) :
    fee B a u τ scale = eventFee plan B.steps B.shape B.capacity a u τ scale := rfl

theorem eventRunning_eq (a u : ℕ) (τ scale : ℚ) :
    P1_7_4.running (beforeCuts (rankWeight plan τ scale) (lossWeight B a u)) (B.steps+1) =
      eventRunning plan B.steps B.shape a u τ scale := rfl

def charge (credit : Fin 4 → ℕ) : ℕ := ∑ k, credit k * mass B.final k

theorem paid_count {a u : ℕ} (ha : 2 ≤ a) (hu : 0 < u)
    (prime : Prime G) (slope : G.natDegree = 1) (caps : RowCaps G (graphShape a u))
    (small : (2*a-1)*u < p) (hiM : M.overhead.toNat ≤ 2579)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
    {τ scale : ℚ} (htau : 0 ≤ τ) (htau' : τ ≤ 1) (rankSmall : rankB plan < p)
    (credit : Fin 4 → ℕ) (retained : ∀ k, (credit k : ℚ) ≤
      P1_7_4.running (beforeCuts (rankWeight plan τ scale) (lossWeight B a u)) (B.steps+1) k) :
    (paid B).card + charge B credit ≤ fee B a u τ scale := by
  have cuts := sum_le_sum (fun i (mem : i ∈ range B.steps) =>
    curve_count B ha hu slope caps hiM roots (mem_range.mp mem))
  have lossRail : ((lossMarks B).card : ℚ) ≤ ((rankMarks R).card : ℚ) +
      ∑ i∈range B.steps, ((regularCutMarks B i).card : ℚ) := by
    exact_mod_cast (show (lossMarks B).card ≤ (rankMarks R).card +
      ∑ i∈range B.steps, (regularCutMarks B i).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have subtotal := lossRail.trans (add_le_add (rank_count R hiM (scale := scale) htau htau' rankSmall) cuts)
  have joint := B.joint_bill (rankWeight plan τ scale) (lossWeight B a u)
  have creditBill : (charge B credit : ℚ) ≤
      dotQ (P1_7_4.running (beforeCuts (rankWeight plan τ scale) (lossWeight B a u))
        (B.steps+1)) (massQ B.final) := by
    unfold charge dotQ massQ
    push_cast
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (retained k) (Nat.cast_nonneg _)
  have seedNonneg : 0 ≤ seedLimit B := le_trans (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (seed_bill B)
  have loss : (lossMarks B).card + charge B credit ≤ (lossLimit B a u τ scale).ceil.toNat := by
    apply card_round
    push_cast
    change _ ≤ weightedBill (B.steps + 1)
      (beforeCuts (rankWeight plan τ scale) (lossWeight B a u))
      (beforeCuts (fun k => plan.initialCap k) B.capacity) + seedLimit B + rankRound plan τ scale
    linarith only [subtotal, joint, creditBill, seedNonneg]
  have point := card_round (point_bill B)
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
  change _ ≤ (lossLimit B a u τ scale).ceil.toNat + (pointLimit B).ceil.toNat +
    ((p+1)*plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 + (2*a-1)*((p+1)*u)
  omega

/-- Every graph mark is paid by this actual book or lies on a surviving parent. -/
theorem paid_cover {γ : K} (mem : γ ∈ Γ) (root : jetAt G (M.label γ) (F.scalar γ) = 0) :
    γ ∈ paid B ∨ ∃ J∈B.final, OnMark F J γ := by
  by_cases bad : ¬ regular G (M.label γ) (F.scalar γ)
  · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem, bad⟩))
  have good := not_not.mp bad
  rcases B.cut_marks mem root with seed | ord | rank | lost | final
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem,seed⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem,ord⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,rank⟩)))))
  · obtain ⟨i, hi, hit | hit⟩ := lost
    · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hit⟩))))
    · have mark : γ ∈ (range B.steps).biUnion (regularCutMarks B) := mem_biUnion.mpr ⟨i,mem_range.mpr hi,
        mem_filter.mpr ⟨mem,good,hit⟩⟩
      exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))
  · exact Or.inr final


end
end Lower6960.Stock6971Rescue.Invoice
end Z6969Source0637

section Z6969Source0638
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.Stock6971Rescue.Invoice
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (RowCaps)
open Mid6971RescueGeometry (Model Family OnMark)

variable {u₀ deleted} {M : Model u₀ deleted} {Γ} {F : Family M Γ}
variable {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan}

structure Event (R : Run F Crt G plan) (survivors : Finset (Ideal Ambient))
    (feeBound : ℕ) (credit : Fin 4 → ℕ) where
  book : Book R
  final : book.final = survivors
  count : (paid book).card + charge book credit ≤ feeBound
  cover : ∀ γ∈Γ, γ ∈ paid book ∨ ∃ J∈survivors, OnMark F J γ

variable (R : Run F Crt G plan) {a u : ℕ}
variable (ha : 2 ≤ a) (hu : 0 < u)
variable (prime : Prime G) (slope : G.natDegree = 1) (caps : RowCaps G (graphShape a u))
variable (small : (2*a-1)*u < p) (hi : M.overhead.toNat ≤ 2579)
variable (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
variable {τ scale : ℚ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) (rankSmall : rankB plan < p)
variable {bound : ℕ} (credit : Fin 4 → ℕ)

include ha hu prime slope caps small hi roots t0 t1 rankSmall

private theorem event_of_book (B : Book R) {survivors : Finset (Ideal Ambient)}
    (final : B.final = survivors)
    (checkFee : eventFee plan B.steps B.shape B.capacity a u τ scale ≤ bound)
    (checkCredit : ∀ k, (credit k : ℚ) ≤ eventRunning plan B.steps B.shape a u τ scale k) :
    Nonempty (Event R survivors bound credit) := by
  refine ⟨B, final, ?_, ?_⟩
  · exact (paid_count B ha hu prime slope caps small hi roots t0 t1 rankSmall credit
      (fun k => by rw [eventRunning_eq B a u τ scale]; exact checkCredit k)).trans checkFee
  · intro γ mem
    rw [← final]
    exact paid_cover B mem (roots γ mem)

/-- A certificate at a real early stop prices precisely the rows preceding that stop. -/
theorem early_event {stop : ℕ} (fits : stop < plan.count)
    (checkFee : eventFee plan stop plan.cutShape plan.history a u τ scale ≤ bound)
    (checkCredit : ∀ k, (credit k : ℚ) ≤ eventRunning plan stop plan.cutShape a u τ scale k) :
    Nonempty (Event R (R.live stop) bound credit) := by
  obtain ⟨B, steps, final, shape, capacity⟩ := Book.early R stop fits
  apply event_of_book R ha hu prime slope caps small hi roots t0 t1 rankSmall credit B final
  · rwa [steps, shape, capacity]
  · rwa [steps, shape]

/-- The normal event adds the last cut from the production terminal bank. -/
theorem normal_event
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (checkFee : eventFee plan plan.count plan.normalShape plan.history a u τ scale ≤ bound)
    (checkCredit : ∀ k, (credit k : ℚ) ≤
      eventRunning plan plan.count plan.normalShape a u τ scale k) :
    Nonempty (Event R R.terminal bound credit) := by
  obtain ⟨B, steps, final, shape, capacity⟩ := Book.normal R noPole residues
  apply event_of_book R ha hu prime slope caps small hi roots t0 t1 rankSmall credit B final
  · rwa [steps, shape, capacity]
  · rwa [steps, shape]


end
end Lower6960.Stock6971Rescue.Invoice
end Z6969Source0638

section Z6969Source0639
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.Stock6971Rescue.MiddleInvoice
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet atX jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient fixedAt ODE)
open K1_14_2_2 (ODECaps RowCaps mass mass_mono weight dot)
open K1_14_3 (seed_count scalar_atX_injective)
open P1_7_4 (Mass massQ dotQ dotQ_scale_add weightedBill bill_bound ODEGuard)
open HighCore82268JointRank (fixed_fee_linear)
open Stock6971Math (lambda mu fixedFee_eq)
open Stock6971Rates (fixedFee fixed_count fixed_word endpointDegree)
open Mid6971RescueGeometry (Model Family OnMark label_injective beforeCuts)
open Research6969
open scoped BigOperators Classical

private theorem ceil_up (q : ℚ) : q ≤ (q.ceil.toNat : ℚ) := by
  have hn : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact Rat.le_ceil.trans hn

private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ) ≤ q) : a ≤ q.ceil.toNat := by
  exact_mod_cast bound.trans (ceil_up q)

def incidence : ℚ := MarkedAdaptive.price 262144 endpointDegree 179720
def seedRate (u : ℕ) : ℕ := (incidence * u).ceil.toNat + 4
def ordRate (a : ℕ) : ℕ := (incidence * (a - 1 : ℕ) + mu).ceil.toNat + 4

theorem seed_le (u : ℕ) : incidence * u ≤ (seedRate u : ℚ) :=
  (ceil_up _).trans (by exact_mod_cast Nat.le_add_right _ 4)

theorem ord_le (a : ℕ) : incidence * (a - 1 : ℕ) ≤ (ordRate a : ℚ) := by
  have h : incidence * (a - 1 : ℕ) ≤ incidence * (a - 1 : ℕ) + mu :=
    le_add_of_nonneg_right (by decide +kernel)
  exact h.trans ((ceil_up _).trans (by exact_mod_cast Nat.le_add_right _ 4))

def rankB (plan : Plan) : ℕ := plan.initialCap 2 + 2
def rankJ (plan : Plan) : ℕ := plan.initialCap 1 + 1
def pivot (plan : Plan) (τ scale : ℚ) : ℚ := min (scale * rankJ plan) (τ * rankB plan)
def rankWeight (plan : Plan) (τ scale : ℚ) : Mass :=
  ![0, 4*lambda*rankB plan*τ + mu - 4*lambda*pivot plan τ scale,
    4*lambda*rankJ plan*(1-τ) + rankB plan, 0]
def rankRound (plan : Plan) (τ scale : ℚ) : ℚ :=
  rankWeight plan τ scale 1 + 2*rankWeight plan τ scale 2 + 2*lambda*(pivot plan τ scale)^2 + 1

variable {u₀ deleted} {M : Model u₀ deleted} {Γ} {F : Family M Γ}
variable {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan}
variable (R : Run F Crt G plan)

def rankMarks : Finset K :=
  Γ.filter (fun γ => ∃ J∈R.initial.rankExit, OnMark F J γ)
def seedMarks : Finset K :=
  Γ.filter (fun γ => R.initial.seeds.Covers (M.label γ))
def ordinateMarks : Finset K :=
  Γ.filter (fun γ => atX (F.scalar γ) ∈ R.initial.ordinates)
def singularMarks (G : Jet) : Finset K :=
  Γ.filter (fun γ => ¬ regular G (M.label γ) (F.scalar γ))

theorem seed_count : (seedMarks R).card ≤ (p+1) * plan.initialCap 2 + plan.initialCap 3 := by
  have h := K1_14_3.seed_count (T := seedMarks R) (label_injective M).injOn R.initial.seeds
    (R.initial.seed_degree.trans_lt (plan.initial_small 2)) (fun _ hγ => (mem_filter.mp hγ).2)
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ R.initial.seed_degree) R.initial.seed_points)

theorem ordinate_count : (ordinateMarks R).card ≤ plan.initialCap 0 := by
  apply (card_le_card_of_injOn (fun γ => atX (F.scalar γ))
    (fun _ hγ => (mem_filter.mp hγ).2) ?_).trans R.initial.ordinate_card
  intro γ hγ δ hδ same
  exact F.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1 (scalar_atX_injective same)

theorem rank_count (hi : M.overhead.toNat ≤ 2579) {τ scale : ℚ} (htau : 0 ≤ τ) (htau' : τ ≤ 1)
    (small : rankB plan < p) :
    ((rankMarks R).card : ℚ) ≤ dotQ (rankWeight plan τ scale) (massQ R.initial.rankExit) +
      rankRound plan τ scale := by
  let S := R.initial.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E, caps, roots⟩ := R.initial.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ plan.initialCap k :=
    (mass_mono (subset_union_left : S ⊆ R.initial.rankExit ∪ R.initial.parents) k).trans
      (R.initial.fits k)
  have hBm : B ≤ mass S 2 + 2 := max_le (by omega) (by omega)
  have hJm : J ≤ mass S 1 + 1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B ≤ rankB plan := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J ≤ rankJ plan := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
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
  have guard : ODEGuard B J := ⟨le_max_left _ _, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), hJB, hB.trans_lt small⟩
  have count : (rankMarks R).card ≤ fixedFee B J :=
    fixed_count F hi guard E ocaps (filter_subset _ _)
      (fun γ hγ => roots γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
  have lin := fixed_fee_linear lambda mu τ (pivot plan τ scale)
    (by decide +kernel) (by decide +kernel) htau htau' hJB hB hJ
  have fee : (fixedFee B J : ℚ) ≤ rankWeight plan τ scale 1 * J +
      rankWeight plan τ scale 2 * B + 2*lambda*(pivot plan τ scale)^2 + 1 := by
    rw [fixedFee_eq]
    exact lin
  have pmax : pivot plan τ scale ≤ τ * rankB plan := min_le_right _ _
  have hlambda : (0 : ℚ) ≤ 4 * lambda := by decide +kernel
  have hmu : (0 : ℚ) ≤ mu := by decide +kernel
  have cj : 0 ≤ rankWeight plan τ scale 1 := by
    change 0 ≤ 4*lambda*rankB plan*τ + mu - 4*lambda*pivot plan τ scale
    have key := mul_le_mul_of_nonneg_left pmax hlambda
    linarith only [hmu, show 4*lambda*pivot plan τ scale ≤ 4*lambda*rankB plan*τ by
      calc _ ≤ _ := key
           _ = _ := by ring]
  have cB : 0 ≤ rankWeight plan τ scale 2 := by
    change 0 ≤ 4*lambda*rankJ plan*(1-τ) + rankB plan
    exact add_nonneg (mul_nonneg (mul_nonneg hlambda (Nat.cast_nonneg _)) (sub_nonneg.mpr htau'))
      (Nat.cast_nonneg _)
  have hJq : (J : ℚ) ≤ (mass S 1 : ℚ) + 1 := by exact_mod_cast hJm
  have hBq : (B : ℚ) ≤ (mass S 2 : ℚ) + 2 := by exact_mod_cast hBm
  have advanceJ := mul_le_mul_of_nonneg_left hJq cj
  have advanceB := mul_le_mul_of_nonneg_left hBq cB
  have expand : dotQ (rankWeight plan τ scale) (massQ R.initial.rankExit) =
      rankWeight plan τ scale 1 * (mass S 1 : ℚ) + rankWeight plan τ scale 2 * (mass S 2 : ℚ) := by
    simp [dotQ, rankWeight, massQ, Fin.sum_univ_succ, S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [expand, rankRound]
  linarith only [advanceJ, advanceB]

variable {R} (B : Book R)

def cutWeight (fee : Fin 3) (i : ℕ) : Mass := fun k => weight (B.shape i) fee k
def seedLimit : ℚ := weightedBill B.steps (cutWeight B 0) B.capacity
def pointLimit : ℚ := weightedBill B.steps (cutWeight B 2) (fun _ k => plan.initialCap k)

theorem costQ {i : ℕ} (hi : i < B.steps) (fee : Fin 3) :
    ((B.cut i).cost fee : ℚ) ≤ dotQ (cutWeight B fee i) (massQ (B.lost i)) := by
  exact (by simpa only [cutWeight,dotQ,dot,massQ,Book.lost,Nat.cast_sum,Nat.cast_mul] using
    ((Nat.cast_le (α := ℚ)).mpr (B.cut_cost i hi fee)))

theorem seed_bill : (∑ i∈range B.steps, ((B.cut i).cost 0 : ℚ)) ≤ seedLimit B :=
  (sum_le_sum fun _ hi => costQ B (mem_range.mp hi) 0).trans
    (bill_bound B.steps _ _ B.live B.lost (fun i hi => B.next i hi)
      (fun _ _ => subset_rfl) (fun i hi => B.bound i hi))

def pointMarks : Finset K := (range B.steps).biUnion (fun i => (B.cut i).direct)

theorem point_bill : ((pointMarks B).card : ℚ) ≤ pointLimit B := by
  calc
    _ ≤ ∑ i∈range B.steps, ((B.cut i).cost 2 : ℚ) := by
      exact_mod_cast (show (pointMarks B).card ≤ ∑ i∈range B.steps,(B.cut i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range B.steps, dotQ (cutWeight B 2 i) (massQ (B.lost i)) :=
      sum_le_sum fun i hi => costQ B (mem_range.mp hi) 2
    _ ≤ _ := bill_bound B.steps _ _ B.live B.lost (fun i hi => B.next i hi)
      (fun _ _ => subset_rfl) (fun i hi => B.initial_bound i hi)

def regularCutMarks (i : ℕ) : Finset K :=
  Γ.filter (fun γ => regular G (M.label γ) (F.scalar γ) ∧
    ∃ Q∈(B.cut i).curves, OnMark F Q γ)

def lossWeight (a u : ℕ) (i : ℕ) : Mass :=
  fun k => (seedRate u : ℚ) * cutWeight B 0 i k + (ordRate a : ℚ) * cutWeight B 1 i k

theorem curve_count {a u : ℕ} (ha : 2 ≤ a) (hu : 0 < u)
    (slope : G.natDegree = 1) (caps : RowCaps G (graphShape a u))
    (hiM : M.overhead.toNat ≤ 2579)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
    {i : ℕ} (hi : i < B.steps) :
    ((regularCutMarks B i).card : ℚ) ≤ dotQ (lossWeight B a u i) (massQ (B.lost i)) := by
  let T := regularCutMarks B i
  have sub : T ⊆ Γ := filter_subset _ _
  have deg := fixed_word F hiM sub
  have cut := regular_cut_count F sub (B.cut i)
    (fun γ hγ => (mem_filter.mp hγ).2.2) ha hu slope caps
    (fun γ hγ => roots γ (sub hγ)) (fun γ hγ => (mem_filter.mp hγ).2.1)
    (by decide : 0 < endpointDegree) (by decide) deg.degree
  have shape : (T.card : ℚ) ≤ incidence * (u : ℚ) * (B.cut i).cost 0 +
      incidence * (a - 1 : ℕ) * (B.cut i).cost 1 := by
    push_cast at cut
    unfold incidence
    linarith only [cut]
  calc
    _ ≤ (seedRate u : ℚ) * (B.cut i).cost 0 + (ordRate a : ℚ) * (B.cut i).cost 1 :=
      shape.trans (add_le_add (mul_le_mul_of_nonneg_right (seed_le _) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right (ord_le _) (Nat.cast_nonneg _)))
    _ ≤ (seedRate u : ℚ) * dotQ (cutWeight B 0 i) (massQ (B.lost i)) +
        (ordRate a : ℚ) * dotQ (cutWeight B 1 i) (massQ (B.lost i)) :=
      add_le_add (mul_le_mul_of_nonneg_left (costQ B hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (costQ B hi 1) (Nat.cast_nonneg _))
    _ = _ := by rw [dotQ_scale_add]; rfl

def lossMarks : Finset K := rankMarks R ∪ (range B.steps).biUnion (regularCutMarks B)
def paid : Finset K :=
  ((lossMarks B ∪ pointMarks B) ∪ (seedMarks R ∪ ordinateMarks R)) ∪ singularMarks (M := M) (F := F) G

def eventCut (shape : ℕ → K1_14.Shape) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => weight (shape i) fee k

def eventLossWeight (shape : ℕ → K1_14.Shape) (a u : ℕ) (i : ℕ) : Mass :=
  fun k => (seedRate u : ℚ) * eventCut shape 0 i k + (ordRate a : ℚ) * eventCut shape 1 i k

def eventRunning (plan : Plan) (steps : ℕ) (shape : ℕ → K1_14.Shape)
    (a u : ℕ) (τ scale : ℚ) : Mass :=
  P1_7_4.running (beforeCuts (rankWeight plan τ scale) (eventLossWeight shape a u)) (steps + 1)

def eventLossLimit (plan : Plan) (steps : ℕ) (shape : ℕ → K1_14.Shape)
    (capacity : ℕ → Mass) (a u : ℕ) (τ scale : ℚ) : ℚ :=
  weightedBill (steps + 1) (beforeCuts (rankWeight plan τ scale) (eventLossWeight shape a u))
    (beforeCuts (fun k => plan.initialCap k) capacity) +
    weightedBill steps (eventCut shape 0) capacity + rankRound plan τ scale

def eventFee (plan : Plan) (steps : ℕ) (shape : ℕ → K1_14.Shape)
    (capacity : ℕ → Mass) (a u : ℕ) (τ scale : ℚ) : ℕ :=
  (eventLossLimit plan steps shape capacity a u τ scale).ceil.toNat +
    (weightedBill steps (eventCut shape 2) (fun _ k => plan.initialCap k)).ceil.toNat +
    ((p+1)*plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 +
    (2*a-1)*((p+1)*u)

def lossLimit (a u : ℕ) (τ scale : ℚ) : ℚ :=
  eventLossLimit plan B.steps B.shape B.capacity a u τ scale

def fee (a u : ℕ) (τ scale : ℚ) : ℕ :=
  eventFee plan B.steps B.shape B.capacity a u τ scale

theorem eventFee_eq (a u : ℕ) (τ scale : ℚ) :
    fee B a u τ scale = eventFee plan B.steps B.shape B.capacity a u τ scale := rfl

theorem eventRunning_eq (a u : ℕ) (τ scale : ℚ) :
    P1_7_4.running (beforeCuts (rankWeight plan τ scale) (lossWeight B a u)) (B.steps+1) =
      eventRunning plan B.steps B.shape a u τ scale := rfl

def charge (credit : Fin 4 → ℕ) : ℕ := ∑ k, credit k * mass B.final k

theorem paid_count {a u : ℕ} (ha : 2 ≤ a) (hu : 0 < u)
    (prime : Prime G) (slope : G.natDegree = 1) (caps : RowCaps G (graphShape a u))
    (small : (2*a-1)*u < p) (hiM : M.overhead.toNat ≤ 2579)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
    {τ scale : ℚ} (htau : 0 ≤ τ) (htau' : τ ≤ 1) (rankSmall : rankB plan < p)
    (credit : Fin 4 → ℕ) (retained : ∀ k, (credit k : ℚ) ≤
      P1_7_4.running (beforeCuts (rankWeight plan τ scale) (lossWeight B a u)) (B.steps+1) k) :
    (paid B).card + charge B credit ≤ fee B a u τ scale := by
  have cuts := sum_le_sum (fun i (mem : i ∈ range B.steps) =>
    curve_count B ha hu slope caps hiM roots (mem_range.mp mem))
  have lossRail : ((lossMarks B).card : ℚ) ≤ ((rankMarks R).card : ℚ) +
      ∑ i∈range B.steps, ((regularCutMarks B i).card : ℚ) := by
    exact_mod_cast (show (lossMarks B).card ≤ (rankMarks R).card +
      ∑ i∈range B.steps, (regularCutMarks B i).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have subtotal := lossRail.trans (add_le_add (rank_count R hiM (scale := scale) htau htau' rankSmall) cuts)
  have joint := B.joint_bill (rankWeight plan τ scale) (lossWeight B a u)
  have creditBill : (charge B credit : ℚ) ≤
      dotQ (P1_7_4.running (beforeCuts (rankWeight plan τ scale) (lossWeight B a u))
        (B.steps+1)) (massQ B.final) := by
    unfold charge dotQ massQ
    push_cast
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (retained k) (Nat.cast_nonneg _)
  have seedNonneg : 0 ≤ seedLimit B := le_trans (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (seed_bill B)
  have loss : (lossMarks B).card + charge B credit ≤ (lossLimit B a u τ scale).ceil.toNat := by
    apply card_round
    push_cast
    change _ ≤ weightedBill (B.steps + 1)
      (beforeCuts (rankWeight plan τ scale) (lossWeight B a u))
      (beforeCuts (fun k => plan.initialCap k) B.capacity) + seedLimit B + rankRound plan τ scale
    linarith only [subtotal, joint, creditBill, seedNonneg]
  have point := card_round (point_bill B)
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
  change _ ≤ (lossLimit B a u τ scale).ceil.toNat + (pointLimit B).ceil.toNat +
    ((p+1)*plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 + (2*a-1)*((p+1)*u)
  omega

/-- Every graph mark is paid by this actual book or lies on a surviving parent. -/
theorem paid_cover {γ : K} (mem : γ ∈ Γ) (root : jetAt G (M.label γ) (F.scalar γ) = 0) :
    γ ∈ paid B ∨ ∃ J∈B.final, OnMark F J γ := by
  by_cases bad : ¬ regular G (M.label γ) (F.scalar γ)
  · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem, bad⟩))
  have good := not_not.mp bad
  rcases B.cut_marks mem root with seed | ord | rank | lost | final
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem,seed⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem,ord⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,rank⟩)))))
  · obtain ⟨i, hi, hit | hit⟩ := lost
    · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hit⟩))))
    · have mark : γ ∈ (range B.steps).biUnion (regularCutMarks B) := mem_biUnion.mpr ⟨i,mem_range.mpr hi,
        mem_filter.mpr ⟨mem,good,hit⟩⟩
      exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))
  · exact Or.inr final


end
end Lower6960.Stock6971Rescue.MiddleInvoice
end Z6969Source0639

section Z6969Source0640
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.Stock6971Rescue.MiddleInvoice
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (RowCaps)
open Mid6971RescueGeometry (Model Family OnMark)

variable {u₀ deleted} {M : Model u₀ deleted} {Γ} {F : Family M Γ}
variable {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan}

structure Event (R : Run F Crt G plan) (survivors : Finset (Ideal Ambient))
    (feeBound : ℕ) (credit : Fin 4 → ℕ) where
  book : Book R
  final : book.final = survivors
  count : (paid book).card + charge book credit ≤ feeBound
  cover : ∀ γ∈Γ, γ ∈ paid book ∨ ∃ J∈survivors, OnMark F J γ

variable (R : Run F Crt G plan) {a u : ℕ}
variable (ha : 2 ≤ a) (hu : 0 < u)
variable (prime : Prime G) (slope : G.natDegree = 1) (caps : RowCaps G (graphShape a u))
variable (small : (2*a-1)*u < p) (hi : M.overhead.toNat ≤ 2579)
variable (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
variable {τ scale : ℚ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) (rankSmall : rankB plan < p)
variable {bound : ℕ} (credit : Fin 4 → ℕ)

include ha hu prime slope caps small hi roots t0 t1 rankSmall

private theorem event_of_book (B : Book R) {survivors : Finset (Ideal Ambient)}
    (final : B.final = survivors)
    (checkFee : eventFee plan B.steps B.shape B.capacity a u τ scale ≤ bound)
    (checkCredit : ∀ k, (credit k : ℚ) ≤ eventRunning plan B.steps B.shape a u τ scale k) :
    Nonempty (Event R survivors bound credit) := by
  refine ⟨B, final, ?_, ?_⟩
  · exact (paid_count B ha hu prime slope caps small hi roots t0 t1 rankSmall credit
      (fun k => by rw [eventRunning_eq B a u τ scale]; exact checkCredit k)).trans checkFee
  · intro γ mem
    rw [← final]
    exact paid_cover B mem (roots γ mem)

/-- A certificate at a real early stop prices precisely the rows preceding that stop. -/
theorem early_event {stop : ℕ} (fits : stop < plan.count)
    (checkFee : eventFee plan stop plan.cutShape plan.history a u τ scale ≤ bound)
    (checkCredit : ∀ k, (credit k : ℚ) ≤ eventRunning plan stop plan.cutShape a u τ scale k) :
    Nonempty (Event R (R.live stop) bound credit) := by
  obtain ⟨B, steps, final, shape, capacity⟩ := Book.early R stop fits
  apply event_of_book R ha hu prime slope caps small hi roots t0 t1 rankSmall credit B final
  · rwa [steps, shape, capacity]
  · rwa [steps, shape]

/-- The normal event adds the last cut from the production terminal bank. -/
theorem normal_event
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (checkFee : eventFee plan plan.count plan.normalShape plan.history a u τ scale ≤ bound)
    (checkCredit : ∀ k, (credit k : ℚ) ≤
      eventRunning plan plan.count plan.normalShape a u τ scale k) :
    Nonempty (Event R R.terminal bound credit) := by
  obtain ⟨B, steps, final, shape, capacity⟩ := Book.normal R noPole residues
  apply event_of_book R ha hu prime slope caps small hi roots t0 t1 rankSmall credit B final
  · rwa [steps, shape, capacity]
  · rwa [steps, shape]


end
end Lower6960.Stock6971Rescue.MiddleInvoice
end Z6969Source0640

section Z6969Source0641
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.Stock6971Rescue.Invoice
noncomputable section

open Finset
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (toJet)
open K1_14_3 (Surface Parent)
open P1_7_4 (massQ massQ_mono)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open Mid6971RescueGeometry (Model Family OnMark OnSurface word)
open scoped Classical

variable {u₀ deleted} {M : Model u₀ deleted} {Γ} {F : Family M Γ}
variable {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan}
variable {R : Run F Crt G plan}

theorem Book.final_initial (B : Book R) : B.final ⊆ R.live 0 := by
  have sub (n : ℕ) (hn : n ≤ B.steps) : B.live n ⊆ B.live 0 := by
    induction n with
    | zero => exact subset_rfl
    | succ n ih => exact (B.next n (by omega)).trans (ih (by omega))
  rw [R.live_start, ← B.start]
  exact sub B.steps le_rfl

theorem Book.paid_or_regular {γ : K1.K} (B : Book R) (mem : γ∈Γ)
    (root : jetAt G (M.label γ) (F.scalar γ) = 0) :
    γ∈paid B ∨ regular G (M.label γ) (F.scalar γ) ∧
      ∃ J∈B.final, OnMark F J γ := by
  by_cases good : regular G (M.label γ) (F.scalar γ)
  · rcases paid_cover B mem root with hit | survivor
    · exact Or.inl hit
    · exact Or.inr ⟨good, survivor⟩
  · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem, good⟩))

/-- Both terminal modes yield genuine parent surfaces for all unpaid graph marks. -/
theorem Book.surfaces (B : Book R) :
    ∃ S : Finset Surface,
      (∀ q∈S, Parent q ∧ ∃ J∈B.final, q.asIdeal = J.comap toJet) ∧
      ∀ γ∈Γ, (∃ J∈B.final, OnMark F J γ) → ∃ q∈S, OnSurface F q γ := by
  let getGeom (J : B.final) := R.parent_geom (Book.final_initial B J.property)
  let surface (J : B.final) := surfaceOf J.val (getGeom J).1.prime
  let S := B.final.attach.image surface
  refine ⟨S, ?_, ?_⟩
  · intro q hq
    obtain ⟨J, _, rfl⟩ := mem_image.mp hq
    have hJ := getGeom J
    exact ⟨parent_of_dual hJ.1 hJ.2.2.1 hJ.2.1, J.val, J.property, rfl⟩
  · rintro γ _ ⟨J, hJ, on⟩
    let q : B.final := ⟨J, hJ⟩
    refine ⟨surface q, mem_image.mpr ⟨q, mem_attach _ _, rfl⟩, ?_⟩
    intro P mem
    rw [← K1_14_2.eval_toJet]
    exact RingHom.mem_ker.mp (on mem)

theorem Book.terminal_parent (B : Book R) (final : B.final = R.terminal)
    {q : Surface} {J : Ideal K1_14_2.Ambient} (mem : J∈B.final)
    (origin : q.asIdeal = J.comap toJet) :
    Mid6971RescueGeometry.SurfacePass Crt (word M) q ∧ G∈q.asIdeal := by
  have pass := (mem_filter.mp (final ▸ mem)).2
  have zero := (R.parent_geom (Book.final_initial B mem)).2.2.2.1
  refine ⟨?_, ?_⟩
  · intro s fit P inside
    rw [origin]
    exact pass s fit P inside
  · rw [origin]
    exact zero

theorem Run.mass_terminal (R : Run F Crt G plan) (k : Fin 4) :
    massQ R.terminal k ≤ plan.history (plan.count - 1) k := by
  have fits : plan.count - 1 < plan.count := by have := plan.positive; omega
  exact (massQ_mono (filter_subset _ _) k).trans (R.live_mass (plan.count-1) fits k)


end
end Lower6960.Stock6971Rescue.Invoice
end Z6969Source0641

section Z6969Source0642
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Stock6971Rescue
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient UsesSeed toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open P1_7_4 (massQ Mass)
open Mid6971RescueGeometry (Model Family OnMark OnSurface)
open Stock6971Main (Band)
open Research6966

structure EarlyPrice where
  degree : ℕ
  seed : ℕ
  stop : ℕ
  tau : ℚ
  scale : ℚ
  credit : Fin 4 → ℕ
  fee : ℕ

namespace EarlyPrice

def calculatedFee (x : EarlyPrice) (plan : Plan) : Band → ℕ
  | .middle => MiddleInvoice.eventFee plan x.stop plan.cutShape plan.history x.degree x.seed x.tau x.scale

def running (x : EarlyPrice) (plan : Plan) : Band → Mass
  | .middle => MiddleInvoice.eventRunning plan x.stop plan.cutShape x.degree x.seed x.tau x.scale

structure Valid (x : EarlyPrice) (plan : Plan) (band : Band) : Prop where
  fits : x.stop < plan.count
  degree_min : 2 ≤ x.degree
  seed_pos : 0 < x.seed
  char : (2*x.degree-1)*x.seed < p
  graph_shape : plan.primeShape = graphShape x.degree x.seed
  slope_floor : plan.slopeFloor = 1
  tau_nonneg : 0 ≤ x.tau
  tau_le_one : x.tau ≤ 1
  rank_small : Invoice.rankB plan < p
  exact_fee : x.calculatedFee plan band ≤ x.fee
  retained : ∀ k, (x.credit k : ℚ) ≤ x.running plan band k

end EarlyPrice

/-- The same early rescue producer supplies a full-credit invoice at either height band. -/
theorem early_prefix {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {plan : Plan} {first : ℕ} {band : Band} {x : EarlyPrice}
    (S : plan.Sources first band.last) (cert : x.Valid plan band)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ band.last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G plan.primeShape)
    (degree : plan.degree ≤ jetDegree G) (seed : plan.seedFloor ≤ seedDegree G)
    (physical : plan.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (roots : ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0) :
    ∃ (R : Run F Crt G plan) (B : Book R) (Q : Finset Surface),
      B.final = R.live x.stop ∧
      (Invoice.paid B).card + Invoice.charge B x.credit ≤ x.fee ∧
      (∀ k, massQ B.final k ≤ plan.history x.stop k) ∧
      (∀ q∈Q, Parent q ∧ G∈q.asIdeal ∧ ∃ J∈B.final, q.asIdeal=J.comap toJet) ∧
      ∀ γ∈Γ, γ∈Invoice.paid B ∨
        (regular G (M.label γ) (F.scalar γ) ∧ ∃ q∈Q, OnSurface F q γ) := by
  obtain ⟨R⟩ := S.run F Crt lo hi noPole residues phys prime
    (le_of_eq (cert.slope_floor.trans slope.symm)) seeded caps degree seed physical
  have geomCaps : RowCaps G (graphShape x.degree x.seed) := cert.graph_shape ▸ caps
  have bill : ∃ B : Book R, B.final = R.live x.stop ∧
      (Invoice.paid B).card + Invoice.charge B x.credit ≤ x.fee := by
    cases band
    · obtain ⟨event⟩ := MiddleInvoice.early_event R cert.degree_min cert.seed_pos prime slope geomCaps
        cert.char hi roots cert.tau_nonneg cert.tau_le_one cert.rank_small x.credit cert.fits
        cert.exact_fee cert.retained
      exact ⟨event.book, event.final, event.count⟩
  obtain ⟨B, bend, count⟩ := bill
  obtain ⟨surfaces, geom, marked⟩ := Invoice.Book.surfaces B
  refine ⟨R, B, surfaces, bend, count, ?_, ?_, ?_⟩
  · intro k
    rw [bend]
    exact R.live_mass _ cert.fits k
  · intro q mem
    obtain ⟨parent, J, live, origin⟩ := geom q mem
    have inIdeal : G∈q.asIdeal := by
      rw [origin]
      exact (R.parent_geom (Invoice.Book.final_initial B live)).2.2.2.1
    exact ⟨parent, inIdeal, J, live, origin⟩
  · intro γ mem
    rcases Invoice.Book.paid_or_regular B mem (roots γ mem) with paid | ⟨reg, survivor⟩
    · exact Or.inl paid
    · exact Or.inr ⟨reg, marked γ mem survivor⟩

end
end Lower6960.Stock6971Rescue
end Z6969Source0642

end Merged_CP_MidJoinStockRescueEngine

-- merge9 module CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a
section Merged_CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a

/- Transported from Checkpoint.MidJoinStockFreeRows0. -/
section PackedOriginalSource



set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockFreeRows
open Research6969.TransitionBanks
open Research6969.Stock6971Sources

theorem free_0_1_1128 : Free 2433 0 (bank1 1128) := by
  exact ⟨rank1 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_2_1121 : Free 2433 0 (bank2 1121) := by
  exact ⟨rank2 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_3_1102 : Free 2433 0 (bank3 1102) := by
  exact ⟨rank3 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_4_1096 : Free 2433 0 (bank4 1096) := by
  exact ⟨rank4 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_5_1094 : Free 2433 0 (bank5 1094) := by
  exact ⟨rank5 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_6_1073 : Free 2433 0 (bank6 1073) := by
  exact ⟨rank6 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_8_1238 : Free 2433 1 (bank8 1238) := by
  exact ⟨rank8 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_9_1210 : Free 2433 1 (bank9 1210) := by
  exact ⟨rank9 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_10_1206 : Free 2433 1 (bank10 1206) := by
  exact ⟨rank10 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_11_1192 : Free 2433 1 (bank11 1192) := by
  exact ⟨rank11 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_12_1187 : Free 2433 1 (bank12 1187) := by
  exact ⟨rank12 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_13_1183 : Free 2433 1 (bank13 1183) := by
  exact ⟨rank13 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_14_1349 : Free 2433 2 (bank14 1349) := by
  exact ⟨rank14 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_16_1326 : Free 2433 2 (bank16 1326) := by
  exact ⟨rank16 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_17_1319 : Free 2433 2 (bank17 1319) := by
  exact ⟨rank17 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_18_1295 : Free 2433 2 (bank18 1295) := by
  exact ⟨rank18 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_19_1276 : Free 2433 2 (bank19 1276) := by
  exact ⟨rank19 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_20_1460 : Free 2433 3 (bank20 1460) := by
  exact ⟨rank20 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_21_1459 : Free 2433 3 (bank21 1459) := by
  exact ⟨rank21 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_22_1443 : Free 2433 3 (bank22 1443) := by
  exact ⟨rank22 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_23_1429 : Free 2433 3 (bank23 1429) := by
  exact ⟨rank23 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_24_1404 : Free 2433 3 (bank24 1404) := by
  exact ⟨rank24 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_25_1577 : Free 2433 4 (bank25 1577) := by
  exact ⟨rank25 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_26_1570 : Free 2433 4 (bank26 1570) := by
  exact ⟨rank26 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_28_1523 : Free 2433 4 (bank28 1523) := by
  exact ⟨rank28 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_29_1513 : Free 2433 4 (bank29 1513) := by
  exact ⟨rank29 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_30_1501 : Free 2433 4 (bank30 1501) := by
  exact ⟨rank30 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_31_1491 : Free 2433 4 (bank31 1491) := by
  exact ⟨rank31 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_33_1472 : Free 2433 4 (bank33 1472) := by
  exact ⟨rank33 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_30_1706 : Free 2433 5 (bank30 1706) := by
  exact ⟨rank30 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.MidJoinStockFreeRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockFreeRows1. -/
section PackedOriginalSource



set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockFreeRows
open Research6969.TransitionBanks
open Research6969.Stock6971Sources

theorem free_5_31_1686 : Free 2433 5 (bank31 1686) := by
  exact ⟨rank31 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_32_1683 : Free 2433 5 (bank32 1683) := by
  exact ⟨rank32 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_33_1655 : Free 2433 5 (bank33 1655) := by
  exact ⟨rank33 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_34_1629 : Free 2433 5 (bank34 1629) := by
  exact ⟨rank34 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_35_1600 : Free 2433 5 (bank35 1600) := by
  exact ⟨rank35 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_36_1602 : Free 2433 5 (bank36 1602) := by
  exact ⟨rank36 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_37_1587 : Free 2433 5 (bank37 1587) := by
  exact ⟨rank37 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_39_1564 : Free 2433 5 (bank39 1564) := by
  exact ⟨rank39 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_6_38_1764 : Free 2433 6 (bank38 1764) := by
  exact ⟨rank38 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_6_40_1714 : Free 2433 6 (bank40 1714) := by
  exact ⟨rank40 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_6_42_1693 : Free 2433 6 (bank42 1693) := by
  exact ⟨rank42 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_6_43_1688 : Free 2433 6 (bank43 1688) := by
  exact ⟨rank43 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_7_42_1886 : Free 2433 7 (bank42 1886) := by
  exact ⟨rank42 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_7_44_1848 : Free 2433 7 (bank44 1848) := by
  exact ⟨rank44 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_7_45_1806 : Free 2433 7 (bank45 1806) := by
  exact ⟨rank45 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_7_46_1778 : Free 2433 7 (bank46 1778) := by
  exact ⟨rank46 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_8_41_2155 : Free 2433 8 (bank41 2155) := by
  exact ⟨rank41 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_8_48_1930 : Free 2433 8 (bank48 1930) := by
  exact ⟨rank48 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_8_50_1914 : Free 2433 8 (bank50 1914) := by
  exact ⟨rank50 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_9_49_2130 : Free 2433 9 (bank49 2130) := by
  exact ⟨rank49 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_9_51_2130 : Free 2433 9 (bank51 2130) := by
  exact ⟨rank51 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_9_55_1948 : Free 2433 9 (bank55 1948) := by
  exact ⟨rank55 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_42_2862 : Free 2433 10 (bank42 2862) := by
  exact ⟨rank42 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_47_2413 : Free 2433 10 (bank47 2413) := by
  exact ⟨rank47 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_52_2212 : Free 2433 10 (bank52 2212) := by
  exact ⟨rank52 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_53_2196 : Free 2433 10 (bank53 2196) := by
  exact ⟨rank53 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_54_2149 : Free 2433 10 (bank54 2149) := by
  exact ⟨rank54 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_56_2069 : Free 2433 10 (bank56 2069) := by
  exact ⟨rank56 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_58_2054 : Free 2433 10 (bank58 2054) := by
  exact ⟨rank58 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_61_2044 : Free 2433 10 (bank61 2044) := by
  exact ⟨rank61 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.MidJoinStockFreeRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockFreeRows2. -/
section PackedOriginalSource



set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockFreeRows
open Research6969.TransitionBanks
open Research6969.Stock6971Sources

theorem free_11_57_2225 : Free 2433 11 (bank57 2225) := by
  exact ⟨rank57 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_12_63_2304 : Free 2433 12 (bank63 2304) := by
  exact ⟨rank63 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_12_71_2198 : Free 2433 12 (bank71 2198) := by
  exact ⟨rank71 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_13_72_2320 : Free 2433 13 (bank72 2320) := by
  exact ⟨rank72 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_13_74_2309 : Free 2433 13 (bank74 2309) := by
  exact ⟨rank74 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_13_83_2285 : Free 2433 13 (bank83 2285) := by
  exact ⟨rank83 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_62_2724 : Free 2433 14 (bank62 2724) := by
  exact ⟨rank62 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_64_2688 : Free 2433 14 (bank64 2688) := by
  exact ⟨rank64 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_68_2518 : Free 2433 14 (bank68 2518) := by
  exact ⟨rank68 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_82_2422 : Free 2433 14 (bank82 2422) := by
  exact ⟨rank82 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_85_2394 : Free 2433 14 (bank85 2394) := by
  exact ⟨rank85 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_88_2372 : Free 2433 14 (bank88 2372) := by
  exact ⟨rank88 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_15_65_2772 : Free 2433 15 (bank65 2772) := by
  exact ⟨rank65 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_15_66_2733 : Free 2433 15 (bank66 2733) := by
  exact ⟨rank66 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_15_70_2735 : Free 2433 15 (bank70 2735) := by
  exact ⟨rank70 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_15_93_2467 : Free 2433 15 (bank93 2467) := by
  exact ⟨rank93 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_16_67_2944 : Free 2433 16 (bank67 2944) := by
  exact ⟨rank67 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_16_74_2799 : Free 2433 16 (bank74 2799) := by
  exact ⟨rank74 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_16_95_2576 : Free 2433 16 (bank95 2576) := by
  exact ⟨rank95 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_17_96_2705 : Free 2433 17 (bank96 2705) := by
  exact ⟨rank96 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_17_97_2697 : Free 2433 17 (bank97 2697) := by
  exact ⟨rank97 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_17_98_2688 : Free 2433 17 (bank98 2688) := by
  exact ⟨rank98 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_17_99_2680 : Free 2433 17 (bank99 2680) := by
  exact ⟨rank99 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_69_3442 : Free 2433 18 (bank69 3442) := by
  exact ⟨rank69 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_76_3214 : Free 2433 18 (bank76 3214) := by
  exact ⟨rank76 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_86_3038 : Free 2433 18 (bank86 3038) := by
  exact ⟨rank86 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_87_3031 : Free 2433 18 (bank87 3031) := by
  exact ⟨rank87 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_89_2959 : Free 2433 18 (bank89 2959) := by
  exact ⟨rank89 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_90_2925 : Free 2433 18 (bank90 2925) := by
  exact ⟨rank90 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_103_2789 : Free 2433 18 (bank103 2789) := by
  exact ⟨rank103 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.MidJoinStockFreeRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockFreeRows3. -/
section PackedOriginalSource



set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockFreeRows
open Research6969.TransitionBanks
open Research6969.Stock6971Sources

theorem free_18_104_2782 : Free 2433 18 (bank104 2782) := by
  exact ⟨rank104 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_105_2759 : Free 2433 18 (bank105 2759) := by
  exact ⟨rank105 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_19_106_2882 : Free 2433 19 (bank106 2882) := by
  exact ⟨rank106 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_73_3927 : Free 2433 20 (bank73 3927) := by
  exact ⟨rank73 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_75_3842 : Free 2433 20 (bank75 3842) := by
  exact ⟨rank75 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_77_3883 : Free 2433 20 (bank77 3883) := by
  exact ⟨rank77 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_81_3885 : Free 2433 20 (bank81 3885) := by
  exact ⟨rank81 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_86_3512 : Free 2433 20 (bank86 3512) := by
  exact ⟨rank86 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_87_3502 : Free 2433 20 (bank87 3502) := by
  exact ⟨rank87 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_91_3297 : Free 2433 20 (bank91 3297) := by
  exact ⟨rank91 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_109_2996 : Free 2433 20 (bank109 2996) := by
  exact ⟨rank109 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_111_2977 : Free 2433 20 (bank111 2977) := by
  exact ⟨rank111 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_112_2964 : Free 2433 20 (bank112 2964) := by
  exact ⟨rank112 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_115_2949 : Free 2433 20 (bank115 2949) := by
  exact ⟨rank115 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_116_2935 : Free 2433 20 (bank116 2935) := by
  exact ⟨rank116 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_74_4330 : Free 2433 21 (bank74 4330) := by
  exact ⟨rank74 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_83_3955 : Free 2433 21 (bank83 3955) := by
  exact ⟨rank83 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_84_3942 : Free 2433 21 (bank84 3942) := by
  exact ⟨rank84 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_89_3630 : Free 2433 21 (bank89 3630) := by
  exact ⟨rank89 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_108_3149 : Free 2433 21 (bank108 3149) := by
  exact ⟨rank108 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_110_3137 : Free 2433 21 (bank110 3137) := by
  exact ⟨rank110 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_113_3080 : Free 2433 21 (bank113 3080) := by
  exact ⟨rank113 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_114_3080 : Free 2433 21 (bank114 3080) := by
  exact ⟨rank114 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_116_3050 : Free 2433 21 (bank116 3050) := by
  exact ⟨rank116 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_118_3051 : Free 2433 21 (bank118 3051) := by
  exact ⟨rank118 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_123_3043 : Free 2433 21 (bank123 3043) := by
  exact ⟨rank123 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_127_3031 : Free 2433 21 (bank127 3031) := by
  exact ⟨rank127 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_137_3019 : Free 2433 21 (bank137 3019) := by
  exact ⟨rank137 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_23_92_3992 : Free 2433 23 (bank92 3992) := by
  exact ⟨rank92 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_23_138_3222 : Free 2433 23 (bank138 3222) := by
  exact ⟨rank138 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.MidJoinStockFreeRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockFreeRows4. -/
section PackedOriginalSource



set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockFreeRows
open Research6969.TransitionBanks
open Research6969.Stock6971Sources

theorem free_25_89_5201 : Free 2433 25 (bank89 5201) := by
  exact ⟨rank89 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_25_103_4148 : Free 2433 25 (bank103 4148) := by
  exact ⟨rank103 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_25_140_3403 : Free 2433 25 (bank140 3403) := by
  exact ⟨rank140 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_94_7943 : Free 2433 30 (bank94 7943) := by
  exact ⟨rank94 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_108_5498 : Free 2433 30 (bank108 5498) := by
  exact ⟨rank108 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_139_4010 : Free 2433 30 (bank139 4010) := by
  exact ⟨rank139 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_144_3940 : Free 2433 30 (bank144 3940) := by
  exact ⟨rank144 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_168_3916 : Free 2433 30 (bank168 3916) := by
  exact ⟨rank168 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_36_132_6342 : Free 2433 36 (bank132 6342) := by
  exact ⟨rank132 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_122_10626 : Free 2433 40 (bank122 10626) := by
  exact ⟨rank122 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_124_10359 : Free 2433 40 (bank124 10359) := by
  exact ⟨rank124 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_136_8209 : Free 2433 40 (bank136 8209) := by
  exact ⟨rank136 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_147_5174 : Free 2433 40 (bank147 5174) := by
  exact ⟨rank147 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_149_5119 : Free 2433 40 (bank149 5119) := by
  exact ⟨rank149 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_151_5065 : Free 2433 40 (bank151 5065) := by
  exact ⟨rank151 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_159_5020 : Free 2433 40 (bank159 5020) := by
  exact ⟨rank159 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_117_13588 : Free 2433 41 (bank117 13588) := by
  exact ⟨rank117 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_119_12995 : Free 2433 41 (bank119 12995) := by
  exact ⟨rank119 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_120_12477 : Free 2433 41 (bank120 12477) := by
  exact ⟨rank120 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_121_11999 : Free 2433 41 (bank121 11999) := by
  exact ⟨rank121 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_125_11583 : Free 2433 41 (bank125 11583) := by
  exact ⟨rank125 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_126_11206 : Free 2433 41 (bank126 11206) := by
  exact ⟨rank126 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_128_11074 : Free 2433 41 (bank128 11074) := by
  exact ⟨rank128 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_129_10859 : Free 2433 41 (bank129 10859) := by
  exact ⟨rank129 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_130_10521 : Free 2433 41 (bank130 10521) := by
  exact ⟨rank130 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_131_10228 : Free 2433 41 (bank131 10228) := by
  exact ⟨rank131 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_145_5985 : Free 2433 41 (bank145 5985) := by
  exact ⟨rank145 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_148_5351 : Free 2433 41 (bank148 5351) := by
  exact ⟨rank148 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_150_5281 : Free 2433 41 (bank150 5281) := by
  exact ⟨rank150 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_152_5208 : Free 2433 41 (bank152 5208) := by
  exact ⟨rank152 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.MidJoinStockFreeRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockFreeRows5. -/
section PackedOriginalSource



set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockFreeRows
open Research6969.TransitionBanks
open Research6969.Stock6971Sources

theorem free_41_153_5200 : Free 2433 41 (bank153 5200) := by
  exact ⟨rank153 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_161_5142 : Free 2433 41 (bank161 5142) := by
  exact ⟨rank161 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_164_5088 : Free 2433 41 (bank164 5088) := by
  exact ⟨rank164 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_165_5082 : Free 2433 41 (bank165 5082) := by
  exact ⟨rank165 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_166_5048 : Free 2433 41 (bank166 5048) := by
  exact ⟨rank166 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_158_18445 : Free 2433 65 (bank158 18445) := by
  exact ⟨rank158 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_160_17407 : Free 2433 65 (bank160 17407) := by
  exact ⟨rank160 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_162_16965 : Free 2433 65 (bank162 16965) := by
  exact ⟨rank162 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_167_13649 : Free 2433 65 (bank167 13649) := by
  exact ⟨rank167 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_198_7884 : Free 2433 65 (bank198 7884) := by
  exact ⟨rank198 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_199_7608 : Free 2433 65 (bank199 7608) := by
  exact ⟨rank199 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_206_7419 : Free 2433 65 (bank206 7419) := by
  exact ⟨rank206 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_75_171_27879 : Free 2433 75 (bank171 27879) := by
  exact ⟨rank171 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_75_172_23613 : Free 2433 75 (bank172 23613) := by
  exact ⟨rank172 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_75_187_16602 : Free 2433 75 (bank187 16602) := by
  exact ⟨rank187 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_75_211_8704 : Free 2433 75 (bank211 8704) := by
  exact ⟨rank211 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_75_215_8473 : Free 2433 75 (bank215 8473) := by
  exact ⟨rank215 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_169_29097 : Free 2433 76 (bank169 29097) := by
  exact ⟨rank169 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_170_28384 : Free 2433 76 (bank170 28384) := by
  exact ⟨rank170 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_173_27639 : Free 2433 76 (bank173 27639) := by
  exact ⟨rank173 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_174_26788 : Free 2433 76 (bank174 26788) := by
  exact ⟨rank174 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_175_25973 : Free 2433 76 (bank175 25973) := by
  exact ⟨rank175 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_176_24684 : Free 2433 76 (bank176 24684) := by
  exact ⟨rank176 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_177_24344 : Free 2433 76 (bank177 24344) := by
  exact ⟨rank177 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_178_23472 : Free 2433 76 (bank178 23472) := by
  exact ⟨rank178 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_179_23197 : Free 2433 76 (bank179 23197) := by
  exact ⟨rank179 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_180_21819 : Free 2433 76 (bank180 21819) := by
  exact ⟨rank180 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_181_21723 : Free 2433 76 (bank181 21723) := by
  exact ⟨rank181 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_182_21248 : Free 2433 76 (bank182 21248) := by
  exact ⟨rank182 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_183_20877 : Free 2433 76 (bank183 20877) := by
  exact ⟨rank183 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.MidJoinStockFreeRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockFreeRows6. -/
section PackedOriginalSource



set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockFreeRows
open Research6969.TransitionBanks
open Research6969.Stock6971Sources

theorem free_76_184_20384 : Free 2433 76 (bank184 20384) := by
  exact ⟨rank184 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_185_19986 : Free 2433 76 (bank185 19986) := by
  exact ⟨rank185 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_186_19684 : Free 2433 76 (bank186 19684) := by
  exact ⟨rank186 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_188_18578 : Free 2433 76 (bank188 18578) := by
  exact ⟨rank188 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_189_18034 : Free 2433 76 (bank189 18034) := by
  exact ⟨rank189 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_190_17912 : Free 2433 76 (bank190 17912) := by
  exact ⟨rank190 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_191_17509 : Free 2433 76 (bank191 17509) := by
  exact ⟨rank191 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_207_9165 : Free 2433 76 (bank207 9165) := by
  exact ⟨rank207 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_208_9103 : Free 2433 76 (bank208 9103) := by
  exact ⟨rank208 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_209_9062 : Free 2433 76 (bank209 9062) := by
  exact ⟨rank209 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_210_8954 : Free 2433 76 (bank210 8954) := by
  exact ⟨rank210 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_212_8810 : Free 2433 76 (bank212 8810) := by
  exact ⟨rank212 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_213_8827 : Free 2433 76 (bank213 8827) := by
  exact ⟨rank213 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_214_8650 : Free 2433 76 (bank214 8650) := by
  exact ⟨rank214 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

private theorem localRank216_8567 : P3_7_1.BankOK (bank216 8567) := by
  let q := bank216 8567
  refine ⟨?_,?_,by decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
        6*q.nodeRows := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem free_76_216_8567 : Free 2433 76 (bank216 8567) := by
  exact ⟨localRank216_8567, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

private theorem localRank230_11634 : P3_7_1.BankOK (bank230 11634) := by
  let q := bank230 11634
  refine ⟨?_,?_,by decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
        6*q.nodeRows := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem free_105_230_11634 : Free 2433 105 (bank230 11634) := by
  exact ⟨localRank230_11634, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.MidJoinStockFreeRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockRanks. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Ranks
open Research6969.TransitionBanks

theorem rank59 (u : ℕ) : P3_7_1.BankOK (bank59 u) := by
  let q := bank59 u
  refine ⟨?_,?_,by change 314 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*68≤225; decide)
      (by change 225+68≤314+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (225-2*68) 68=6*349597597696
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 314 68≤273591980
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank60 (u : ℕ) : P3_7_1.BankOK (bank60 u) := by
  let q := bank60 u
  refine ⟨?_,?_,by change 314 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*69≤225; decide)
      (by change 225+69≤314+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (225-2*69) 69=6*353440890880
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 314 69≤276676118
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank78 (u : ℕ) : P3_7_1.BankOK (bank78 u) := by
  let q := bank78 u
  refine ⟨?_,?_,by change 383 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*83≤275; decide)
      (by change 275+83≤383+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (275-2*83) 83=6*635228389376
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 383 83≤603020643
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank79 (u : ℕ) : P3_7_1.BankOK (bank79 u) := by
  let q := bank79 u
  refine ⟨?_,?_,by change 383 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*84≤275; decide)
      (by change 275+84≤383+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (275-2*84) 84=6*640970915840
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 383 84≤608607683
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank80 (u : ℕ) : P3_7_1.BankOK (bank80 u) := by
  let q := bank80 u
  refine ⟨?_,?_,by change 383 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*87≤275; decide)
      (by change 275+87≤383+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (275-2*87) 87=6*658033868800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 383 87≤625236061
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank100 (u : ℕ) : P3_7_1.BankOK (bank100 u) := by
  let q := bank100 u
  refine ⟨?_,?_,by change 453 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*98≤325; decide)
      (by change 325+98≤453+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (325-2*98) 98=6*1045036793856
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 453 98≤1174588250
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank101 (u : ℕ) : P3_7_1.BankOK (bank101 u) := by
  let q := bank101 u
  refine ⟨?_,?_,by change 453 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*100≤325; decide)
      (by change 325+100≤453+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (325-2*100) 100=6*1061047500800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 453 100≤1193036697
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank102 (u : ℕ) : P3_7_1.BankOK (bank102 u) := by
  let q := bank102 u
  refine ⟨?_,?_,by change 453 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*102≤325; decide)
      (by change 325+102≤453+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (325-2*102) 102=6*1076928184320
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 453 102≤1211360939
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank133 (u : ℕ) : P3_7_1.BankOK (bank133 u) := by
  let q := bank133 u
  refine ⟨?_,?_,by change 558 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*120≤400; decide)
      (by change 400+120≤558+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (400-2*120) 120=6*1935519252480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 558 120≤2682384904
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank134 (u : ℕ) : P3_7_1.BankOK (bank134 u) := by
  let q := bank134 u
  refine ⟨?_,?_,by change 558 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*123≤400; decide)
      (by change 400+123≤558+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (400-2*123) 123=6*1971918995456
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 558 123≤2734096379
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank135 (u : ℕ) : P3_7_1.BankOK (bank135 u) := by
  let q := bank135 u
  refine ⟨?_,?_,by change 558 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*126≤400; decide)
      (by change 400+126≤558+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (400-2*126) 126=6*2007957766144
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 558 126≤2785382344
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank141 (u : ℕ) : P3_7_1.BankOK (bank141 u) := by
  let q := bank141 u
  refine ⟨?_,?_,by change 655 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*141≤470; decide)
      (by change 470+141≤655+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (470-2*141) 141=6*3134317133824
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 655 141≤5085275599
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank142 (u : ℕ) : P3_7_1.BankOK (bank142 u) := by
  let q := bank142 u
  refine ⟨?_,?_,by change 655 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*144≤470; decide)
      (by change 470+144≤655+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (470-2*144) 144=6*3184589537280
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 655 144≤5168862572
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank143 (u : ℕ) : P3_7_1.BankOK (bank143 u) := by
  let q := bank143 u
  refine ⟨?_,?_,by change 655 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*148≤470; decide)
      (by change 470+148≤655+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (470-2*148) 148=6*3250957582336
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 655 148≤5279398867
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank154 (u : ℕ) : P3_7_1.BankOK (bank154 u) := by
  let q := bank154 u
  refine ⟨?_,?_,by change 772 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*170≤556; decide)
      (by change 556+170≤772+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (556-2*170) 170=6*5255817068544
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 772 170≤9968090926
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank155 (u : ℕ) : P3_7_1.BankOK (bank155 u) := by
  let q := bank155 u
  refine ⟨?_,?_,by change 781 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*169≤560; decide)
      (by change 560+169≤781+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (560-2*169) 169=6*5316921262080
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 781 169≤10299257375
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank156 (u : ℕ) : P3_7_1.BankOK (bank156 u) := by
  let q := bank156 u
  refine ⟨?_,?_,by change 781 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*172≤560; decide)
      (by change 560+172≤781+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (560-2*172) 172=6*5388141854720
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 781 172≤10440670587
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank157 (u : ℕ) : P3_7_1.BankOK (bank157 u) := by
  let q := bank157 u
  refine ⟨?_,?_,by change 781 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*176≤560; decide)
      (by change 560+176≤781+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (560-2*176) 176=6*5482316038144
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 781 176≤10627925923
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank192 (u : ℕ) : P3_7_1.BankOK (bank192 u) := by
  let q := bank192 u
  refine ⟨?_,?_,by change 962 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*208≤690; decide)
      (by change 690+208≤962+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (690-2*208) 208=6*9921631092736
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 962 208≤23645774460
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank193 (u : ℕ) : P3_7_1.BankOK (bank193 u) := by
  let q := bank193 u
  refine ⟨?_,?_,by change 962 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*212≤690; decide)
      (by change 690+212≤962+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (690-2*212) 212=6*10065769922560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 962 212≤23997864317
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank194 (u : ℕ) : P3_7_1.BankOK (bank194 u) := by
  let q := bank194 u
  refine ⟨?_,?_,by change 962 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*217≤690; decide)
      (by change 690+217≤962+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (690-2*217) 217=6*10244384358400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 962 217≤24434817260
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank195 (u : ℕ) : P3_7_1.BankOK (bank195 u) := by
  let q := bank195 u
  refine ⟨?_,?_,by change 963 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*208≤690; decide)
      (by change 690+208≤963+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (690-2*208) 208=6*9921631092736
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 963 208≤23724874690
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank196 (u : ℕ) : P3_7_1.BankOK (bank196 u) := by
  let q := bank196 u
  refine ⟨?_,?_,by change 963 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*212≤690; decide)
      (by change 690+212≤963+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (690-2*212) 212=6*10065769922560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 963 212≤24078187611
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank197 (u : ℕ) : P3_7_1.BankOK (bank197 u) := by
  let q := bank197 u
  refine ⟨?_,?_,by change 963 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*217≤690; decide)
      (by change 690+217≤963+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (690-2*217) 217=6*10244384358400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 963 217≤24516657294
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank200 (u : ℕ) : P3_7_1.BankOK (bank200 u) := by
  let q := bank200 u
  refine ⟨?_,?_,by change 1150 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*248≤825; decide)
      (by change 825+248≤1150+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (825-2*248) 248=6*16903818182656
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1150 248≤48121815022
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank201 (u : ℕ) : P3_7_1.BankOK (bank201 u) := by
  let q := bank201 u
  refine ⟨?_,?_,by change 1150 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*253≤825; decide)
      (by change 825+253≤1150+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (825-2*253) 253=6*17161575202816
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1150 253≤48873782027
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank202 (u : ℕ) : P3_7_1.BankOK (bank202 u) := by
  let q := bank202 u
  refine ⟨?_,?_,by change 1150 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*260≤825; decide)
      (by change 825+260≤1150+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (825-2*260) 260=6*17518948515840
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1150 260≤49918096074
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank203 (u : ℕ) : P3_7_1.BankOK (bank203 u) := by
  let q := bank203 u
  refine ⟨?_,?_,by change 1151 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*248≤825; decide)
      (by change 825+248≤1151+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (825-2*248) 248=6*16903818182656
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1151 248≤48256472894
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank204 (u : ℕ) : P3_7_1.BankOK (bank204 u) := by
  let q := bank204 u
  refine ⟨?_,?_,by change 1151 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*253≤825; decide)
      (by change 825+253≤1151+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (825-2*253) 253=6*17161575202816
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1151 253≤49010625289
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank205 (u : ℕ) : P3_7_1.BankOK (bank205 u) := by
  let q := bank205 u
  refine ⟨?_,?_,by change 1151 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*260≤825; decide)
      (by change 825+260≤1151+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (825-2*260) 260=6*17518948515840
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1151 260≤50057971890
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank217 (u : ℕ) : P3_7_1.BankOK (bank217 u) := by
  let q := bank217 u
  refine ⟨?_,?_,by change 1393 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*307≤1000; decide)
      (by change 1000+307≤1393+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1000-2*307) 307=6*30557599170560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1393 307≤105228376929
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank218 (u : ℕ) : P3_7_1.BankOK (bank218 u) := by
  let q := bank218 u
  refine ⟨?_,?_,by change 1394 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*307≤1000; decide)
      (by change 1000+307≤1394+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1000-2*307) 307=6*30557599170560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1394 307≤105471636407
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank219 (u : ℕ) : P3_7_1.BankOK (bank219 u) := by
  let q := bank219 u
  refine ⟨?_,?_,by change 1394 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*315≤1000; decide)
      (by change 1000+315≤1394+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1000-2*315) 315=6*31157463285760
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1394 315≤107596110457
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank220 (u : ℕ) : P3_7_1.BankOK (bank220 u) := by
  let q := bank220 u
  refine ⟨?_,?_,by change 1395 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*296≤1000; decide)
      (by change 1000+296≤1395+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1000-2*296) 296=6*29722184515584
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1395 296≤102755930405
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank221 (u : ℕ) : P3_7_1.BankOK (bank221 u) := by
  let q := bank221 u
  refine ⟨?_,?_,by change 1395 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*301≤1000; decide)
      (by change 1000+301≤1395+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1000-2*301) 301=6*30103476895744
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1395 301≤104105680031
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank222 (u : ℕ) : P3_7_1.BankOK (bank222 u) := by
  let q := bank222 u
  refine ⟨?_,?_,by change 1395 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*307≤1000; decide)
      (by change 1000+307≤1395+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1000-2*307) 307=6*30557599170560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1395 307≤105715278267
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank223 (u : ℕ) : P3_7_1.BankOK (bank223 u) := by
  let q := bank223 u
  refine ⟨?_,?_,by change 1395 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*315≤1000; decide)
      (by change 1000+315≤1395+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1000-2*315) 315=6*31157463285760
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1395 315≤107844841957
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank224 (u : ℕ) : P3_7_1.BankOK (bank224 u) := by
  let q := bank224 u
  refine ⟨?_,?_,by change 1673 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*368≤1200; decide)
      (by change 1200+368≤1673+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1200-2*368) 368=6*52718727069696
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1673 368≤218387554859
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank225 (u : ℕ) : P3_7_1.BankOK (bank225 u) := by
  let q := bank225 u
  refine ⟨?_,?_,by change 1673 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*378≤1200; decide)
      (by change 1200+378≤1673+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1200-2*378) 378=6*53798525730816
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1673 378≤222977190790
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank226 (u : ℕ) : P3_7_1.BankOK (bank226 u) := by
  let q := bank226 u
  refine ⟨?_,?_,by change 1674 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*355≤1200; decide)
      (by change 1200+355≤1674+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1200-2*355) 355=6*51296765214720
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1674 355≤212765123946
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank227 (u : ℕ) : P3_7_1.BankOK (bank227 u) := by
  let q := bank227 u
  refine ⟨?_,?_,by change 1674 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*361≤1200; decide)
      (by change 1200+361≤1674+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1200-2*361) 361=6*51955677528064
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1674 361≤215563369662
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank228 (u : ℕ) : P3_7_1.BankOK (bank228 u) := by
  let q := bank228 u
  refine ⟨?_,?_,by change 1674 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*368≤1200; decide)
      (by change 1200+368≤1674+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1200-2*368) 368=6*52718727069696
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1674 368≤218807905514
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank229 (u : ℕ) : P3_7_1.BankOK (bank229 u) := by
  let q := bank229 u
  refine ⟨?_,?_,by change 1674 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*378≤1200; decide)
      (by change 1200+378≤1674+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1200-2*378) 378=6*53798525730816
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 1674 378≤223406703910
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank231 (u : ℕ) : P3_7_1.BankOK (bank231 u) := by
  let q := bank231 u
  refine ⟨?_,?_,by change 2021 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*445≤1450; decide)
      (by change 1450+445≤2021+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1450-2*445) 445=6*92998964346880
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2021 445≤465028319332
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank232 (u : ℕ) : P3_7_1.BankOK (bank232 u) := by
  let q := bank232 u
  refine ⟨?_,?_,by change 2022 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*436≤1450; decide)
      (by change 1450+436≤2022+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1450-2*436) 436=6*91566841790464
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2022 436≤458421718666
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank233 (u : ℕ) : P3_7_1.BankOK (bank233 u) := by
  let q := bank233 u
  refine ⟨?_,?_,by change 2022 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*445≤1450; decide)
      (by change 1450+445≤2022+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1450-2*445) 445=6*92998964346880
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2022 445≤465769321795
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank234 (u : ℕ) : P3_7_1.BankOK (bank234 u) := by
  let q := bank234 u
  refine ⟨?_,?_,by change 2022 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*457≤1450; decide)
      (by change 1450+457≤2022+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1450-2*457) 457=6*94890063298560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2022 457≤475487789910
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank235 (u : ℕ) : P3_7_1.BankOK (bank235 u) := by
  let q := bank235 u
  refine ⟨?_,?_,by change 2023 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*429≤1450; decide)
      (by change 1450+429≤2023+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1450-2*429) 429=6*90444517867520
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2023 429≤453391020534
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank236 (u : ℕ) : P3_7_1.BankOK (bank236 u) := by
  let q := bank236 u
  refine ⟨?_,?_,by change 2023 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*436≤1450; decide)
      (by change 1450+436≤2023+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1450-2*436) 436=6*91566841790464
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2023 436≤459151377566
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank237 (u : ℕ) : P3_7_1.BankOK (bank237 u) := by
  let q := bank237 u
  refine ⟨?_,?_,by change 2023 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*445≤1450; decide)
      (by change 1450+445≤2023+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1450-2*445) 445=6*92998964346880
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2023 445≤466511127281
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank238 (u : ℕ) : P3_7_1.BankOK (bank238 u) := by
  let q := bank238 u
  refine ⟨?_,?_,by change 2023 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*457≤1450; decide)
      (by change 1450+457≤2023+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1450-2*457) 457=6*94890063298560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2023 457≤476245648464
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank239 (u : ℕ) : P3_7_1.BankOK (bank239 u) := by
  let q := bank239 u
  refine ⟨?_,?_,by change 2439 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*537≤1750; decide)
      (by change 1750+537≤2439+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1750-2*537) 537=6*163381988556800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2439 537≤985665319192
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank240 (u : ℕ) : P3_7_1.BankOK (bank240 u) := by
  let q := bank240 u
  refine ⟨?_,?_,by change 2440 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*537≤1750; decide)
      (by change 1750+537≤2440+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1750-2*537) 537=6*163381988556800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2440 537≤986966790957
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank241 (u : ℕ) : P3_7_1.BankOK (bank241 u) := by
  let q := bank241 u
  refine ⟨?_,?_,by change 2441 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*527≤1750; decide)
      (by change 1750+527≤2441+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1750-2*527) 527=6*161065121873920
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2441 527≤973912060302
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank242 (u : ℕ) : P3_7_1.BankOK (bank242 u) := by
  let q := bank242 u
  refine ⟨?_,?_,by change 2441 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*537≤1750; decide)
      (by change 1750+537≤2441+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1750-2*537) 537=6*163381988556800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2441 537≤988269431527
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank243 (u : ℕ) : P3_7_1.BankOK (bank243 u) := by
  let q := bank243 u
  refine ⟨?_,?_,by change 2441 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*551≤1750; decide)
      (by change 1750+551≤2441+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1750-2*551) 551=6*166595992223744
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2441 551≤1008217465165
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank244 (u : ℕ) : P3_7_1.BankOK (bank244 u) := by
  let q := bank244 u
  refine ⟨?_,?_,by change 2442 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*518≤1750; decide)
      (by change 1750+518≤2442+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1750-2*518) 518=6*158964379549696
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2442 518≤962176592398
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank245 (u : ℕ) : P3_7_1.BankOK (bank245 u) := by
  let q := bank245 u
  refine ⟨?_,?_,by change 2442 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*527≤1750; decide)
      (by change 1750+527≤2442+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1750-2*527) 527=6*161065121873920
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2442 527≤975196209190
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank246 (u : ℕ) : P3_7_1.BankOK (bank246 u) := by
  let q := bank246 u
  refine ⟨?_,?_,by change 2442 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*537≤1750; decide)
      (by change 1750+537≤2442+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (1750-2*537) 537=6*163381988556800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2442 537≤989573241440
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank247 (u : ℕ) : P3_7_1.BankOK (bank247 u) := by
  let q := bank247 u
  refine ⟨?_,?_,by change 2928 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*645≤2100; decide)
      (by change 2100+645≤2928+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2100-2*645) 645=6*282396798484480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2928 645≤2046887686018
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank248 (u : ℕ) : P3_7_1.BankOK (bank248 u) := by
  let q := bank248 u
  refine ⟨?_,?_,by change 2928 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*662≤2100; decide)
      (by change 2100+662≤2928+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2100-2*662) 662=6*288013660979200
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2928 662≤2088662039796
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank249 (u : ℕ) : P3_7_1.BankOK (bank249 u) := by
  let q := bank249 u
  refine ⟨?_,?_,by change 2929 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*645≤2100; decide)
      (by change 2100+645≤2929+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2100-2*645) 645=6*282396798484480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2929 645≤2049139102608
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank250 (u : ℕ) : P3_7_1.BankOK (bank250 u) := by
  let q := bank250 u
  refine ⟨?_,?_,by change 2929 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*662≤2100; decide)
      (by change 2100+662≤2929+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2100-2*662) 662=6*288013660979200
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2929 662≤2090961110089
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank251 (u : ℕ) : P3_7_1.BankOK (bank251 u) := by
  let q := bank251 u
  refine ⟨?_,?_,by change 2930 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*622≤2100; decide)
      (by change 2100+622≤2930+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2100-2*622) 622=6*274699477319680
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2930 622≤1994139134137
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank252 (u : ℕ) : P3_7_1.BankOK (bank252 u) := by
  let q := bank252 u
  refine ⟨?_,?_,by change 2930 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*632≤2100; decide)
      (by change 2100+632≤2930+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2100-2*632) 632=6*278060332482560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2930 632≤2019119590628
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank253 (u : ℕ) : P3_7_1.BankOK (bank253 u) := by
  let q := bank253 u
  refine ⟨?_,?_,by change 2930 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*645≤2100; decide)
      (by change 2100+645≤2930+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2100-2*645) 645=6*282396798484480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2930 645≤2051392203643
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank254 (u : ℕ) : P3_7_1.BankOK (bank254 u) := by
  let q := bank254 u
  refine ⟨?_,?_,by change 2930 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*662≤2100; decide)
      (by change 2100+662≤2930+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2100-2*662) 662=6*288013660979200
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2930 662≤2093261903519
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank255 (u : ℕ) : P3_7_1.BankOK (bank255 u) := by
  let q := bank255 u
  refine ⟨?_,?_,by change 2931 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*632≤2100; decide)
      (by change 2100+632≤2931+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2100-2*632) 632=6*278060332482560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 2931 632≤2021337557218
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank258 (u : ℕ) : P3_7_1.BankOK (bank258 u) := by
  let q := bank258 u
  refine ⟨?_,?_,by change 3623 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3623+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3623 798≤4795161706555
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank259 (u : ℕ) : P3_7_1.BankOK (bank259 u) := by
  let q := bank259 u
  refine ⟨?_,?_,by change 3623 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*819≤2600; decide)
      (by change 2600+819≤3623+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*819) 819=6*546063062138880
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3623 819≤4892906717079
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank260 (u : ℕ) : P3_7_1.BankOK (bank260 u) := by
  let q := bank260 u
  refine ⟨?_,?_,by change 3624 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3624+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3624 798≤4799424311630
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank261 (u : ℕ) : P3_7_1.BankOK (bank261 u) := by
  let q := bank261 u
  refine ⟨?_,?_,by change 3625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*783≤2600; decide)
      (by change 2600+783≤3625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*783) 783=6*527755772952576
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3625 783≤4733203574232
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank262 (u : ℕ) : P3_7_1.BankOK (bank262 u) := by
  let q := bank262 u
  refine ⟨?_,?_,by change 3625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3625 798≤4803689494279
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank263 (u : ℕ) : P3_7_1.BankOK (bank263 u) := by
  let q := bank263 u
  refine ⟨?_,?_,by change 3625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*819≤2600; decide)
      (by change 2600+819≤3625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*819) 819=6*546063062138880
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3625 819≤4901614794409
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank264 (u : ℕ) : P3_7_1.BankOK (bank264 u) := by
  let q := bank264 u
  refine ⟨?_,?_,by change 3626 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3626+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3626 798≤4807957255301
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank265 (u : ℕ) : P3_7_1.BankOK (bank265 u) := by
  let q := bank265 u
  refine ⟨?_,?_,by change 3626 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*819≤2600; decide)
      (by change 2600+819≤3626+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*819) 819=6*546063062138880
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3626 819≤4905972788959
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank266 (u : ℕ) : P3_7_1.BankOK (bank266 u) := by
  let q := bank266 u
  refine ⟨?_,?_,by change 3627 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*783≤2600; decide)
      (by change 2600+783≤3627+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*783) 783=6*527755772952576
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3627 783≤4741611634368
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank267 (u : ℕ) : P3_7_1.BankOK (bank267 u) := by
  let q := bank267 u
  refine ⟨?_,?_,by change 3627 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3627+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3627 798≤4812227595495
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank268 (u : ℕ) : P3_7_1.BankOK (bank268 u) := by
  let q := bank268 u
  refine ⟨?_,?_,by change 3627 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*819≤2600; decide)
      (by change 2600+819≤3627+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*819) 819=6*546063062138880
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3627 819≤4910333421859
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank269 (u : ℕ) : P3_7_1.BankOK (bank269 u) := by
  let q := bank269 u
  refine ⟨?_,?_,by change 3628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*770≤2600; decide)
      (by change 2600+770≤3628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*770) 770=6*521059839508480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3628 770≤4684185417862
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank270 (u : ℕ) : P3_7_1.BankOK (bank270 u) := by
  let q := bank270 u
  refine ⟨?_,?_,by change 3628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*783≤2600; decide)
      (by change 2600+783≤3628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*783) 783=6*527755772952576
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3628 783≤4745819470168
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank271 (u : ℕ) : P3_7_1.BankOK (bank271 u) := by
  let q := bank271 u
  refine ⟨?_,?_,by change 3628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 3628 798≤4816500515660
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank294 (u : ℕ) : P3_7_1.BankOK (bank294 u) := by
  let q := bank294 u
  refine ⟨?_,?_,by change 4459 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1008≤3200; decide)
      (by change 3200+1008≤4459+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*1008) 1008=6*1017717693874176
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4459 1008≤11221829825062
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank295 (u : ℕ) : P3_7_1.BankOK (bank295 u) := by
  let q := bank295 u
  refine ⟨?_,?_,by change 4461 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4461+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4461 982≤11012145571636
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank296 (u : ℕ) : P3_7_1.BankOK (bank296 u) := by
  let q := bank296 u
  refine ⟨?_,?_,by change 4462 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4462+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4462 982≤11020095796464
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank297 (u : ℕ) : P3_7_1.BankOK (bank297 u) := by
  let q := bank297 u
  refine ⟨?_,?_,by change 4463 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4463+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4463 982≤11028049925768
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank298 (u : ℕ) : P3_7_1.BankOK (bank298 u) := by
  let q := bank298 u
  refine ⟨?_,?_,by change 4463 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1008≤3200; decide)
      (by change 3200+1008≤4463+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*1008) 1008=6*1017717693874176
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4463 1008≤11254299374432
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank299 (u : ℕ) : P3_7_1.BankOK (bank299 u) := by
  let q := bank299 u
  refine ⟨?_,?_,by change 4464 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*963≤3200; decide)
      (by change 3200+963≤4464+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*963) 963=6*983050615259136
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4464 963≤10869251283552
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank300 (u : ℕ) : P3_7_1.BankOK (bank300 u) := by
  let q := bank300 u
  refine ⟨?_,?_,by change 4464 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4464+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4464 982≤11036007960531
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank301 (u : ℕ) : P3_7_1.BankOK (bank301 u) := by
  let q := bank301 u
  refine ⟨?_,?_,by change 4464 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1008≤3200; decide)
      (by change 3200+1008≤4464+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*1008) 1008=6*1017717693874176
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4464 1008≤11262426748352
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank302 (u : ℕ) : P3_7_1.BankOK (bank302 u) := by
  let q := bank302 u
  refine ⟨?_,?_,by change 4465 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*947≤3200; decide)
      (by change 3200+947≤4465+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*947) 947=6*970564165959680
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4465 947≤10735676910569
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank303 (u : ℕ) : P3_7_1.BankOK (bank303 u) := by
  let q := bank303 u
  refine ⟨?_,?_,by change 4465 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*963≤3200; decide)
      (by change 3200+963≤4465+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*963) 963=6*983050615259136
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4465 963≤10877088344236
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank304 (u : ℕ) : P3_7_1.BankOK (bank304 u) := by
  let q := bank304 u
  refine ⟨?_,?_,by change 4465 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4465+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 4465 982≤11043969901736
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank305 (u : ℕ) : P3_7_1.BankOK (bank305 u) := by
  let q := bank305 u
  refine ⟨?_,?_,by change 5504 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1244≤3950; decide)
      (by change 3950+1244≤5504+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244=6*1913299978158080
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5504 1244≤26038250013848
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank306 (u : ℕ) : P3_7_1.BankOK (bank306 u) := by
  let q := bank306 u
  refine ⟨?_,?_,by change 5507 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5507+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5507 1213≤25577387039299
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank307 (u : ℕ) : P3_7_1.BankOK (bank307 u) := by
  let q := bank307 u
  refine ⟨?_,?_,by change 5507 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1244≤3950; decide)
      (by change 3950+1244≤5507+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244=6*1913299978158080
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5507 1244≤26084011577468
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank308 (u : ℕ) : P3_7_1.BankOK (bank308 u) := by
  let q := bank308 u
  refine ⟨?_,?_,by change 5509 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5509+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5509 1213≤25607310424524
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank309 (u : ℕ) : P3_7_1.BankOK (bank309 u) := by
  let q := bank309 u
  refine ⟨?_,?_,by change 5510 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1189≤3950; decide)
      (by change 3950+1189≤5510+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189=6*1848744952463360
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5510 1189≤25226292539926
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank310 (u : ℕ) : P3_7_1.BankOK (bank310 u) := by
  let q := bank310 u
  refine ⟨?_,?_,by change 5510 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5510+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5510 1213≤25622281045803
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank311 (u : ℕ) : P3_7_1.BankOK (bank311 u) := by
  let q := bank311 u
  refine ⟨?_,?_,by change 5510 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1244≤3950; decide)
      (by change 3950+1244≤5510+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244=6*1913299978158080
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5510 1244≤26129827888718
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank312 (u : ℕ) : P3_7_1.BankOK (bank312 u) := by
  let q := bank312 u
  refine ⟨?_,?_,by change 5511 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1189≤3950; decide)
      (by change 3950+1189≤5511+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189=6*1848744952463360
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5511 1189≤25241028863276
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank313 (u : ℕ) : P3_7_1.BankOK (bank313 u) := by
  let q := bank313 u
  refine ⟨?_,?_,by change 5511 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5511+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5511 1213≤25637257621145
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank314 (u : ℕ) : P3_7_1.BankOK (bank314 u) := by
  let q := bank314 u
  refine ⟨?_,?_,by change 5512 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1169≤3950; decide)
      (by change 3950+1169≤5512+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1169) 1169=6*1824966114017280
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5512 1169≤24923274283249
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank315 (u : ℕ) : P3_7_1.BankOK (bank315 u) := by
  let q := bank315 u
  refine ⟨?_,?_,by change 5512 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1189≤3950; decide)
      (by change 3950+1189≤5512+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189=6*1848744952463360
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5512 1189≤25255771038451
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank316 (u : ℕ) : P3_7_1.BankOK (bank316 u) := by
  let q := bank316 u
  refine ⟨?_,?_,by change 5512 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5512+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 5512 1213≤25652240151764
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank317 (u : ℕ) : P3_7_1.BankOK (bank317 u) := by
  let q := bank317 u
  refine ⟨?_,?_,by change 6690 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6690+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6690 1474≤55703383755931
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank318 (u : ℕ) : P3_7_1.BankOK (bank318 u) := by
  let q := bank318 u
  refine ⟨?_,?_,by change 6690 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6690+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6690 1512≤56816483122989
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank319 (u : ℕ) : P3_7_1.BankOK (bank319 u) := by
  let q := bank319 u
  refine ⟨?_,?_,by change 6692 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6692+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6692 1474≤55757027345056
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank320 (u : ℕ) : P3_7_1.BankOK (bank320 u) := by
  let q := bank320 u
  refine ⟨?_,?_,by change 6692 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6692+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6692 1512≤56871238465897
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank321 (u : ℕ) : P3_7_1.BankOK (bank321 u) := by
  let q := bank321 u
  refine ⟨?_,?_,by change 6694 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1445≤4800; decide)
      (by change 4800+1445≤6694+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445=6*3317023033262080
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6694 1445≤54952917346103
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank322 (u : ℕ) : P3_7_1.BankOK (bank322 u) := by
  let q := bank322 u
  refine ⟨?_,?_,by change 6694 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6694+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6694 1474≤55810706074581
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank323 (u : ℕ) : P3_7_1.BankOK (bank323 u) := by
  let q := bank323 u
  refine ⟨?_,?_,by change 6694 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6694+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6694 1512≤56926029739529
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank324 (u : ℕ) : P3_7_1.BankOK (bank324 u) := by
  let q := bank324 u
  refine ⟨?_,?_,by change 6695 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6695+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6695 1474≤55837558620681
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank325 (u : ℕ) : P3_7_1.BankOK (bank325 u) := by
  let q := bank325 u
  refine ⟨?_,?_,by change 6695 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6695+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6695 1512≤56953438854149
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank326 (u : ℕ) : P3_7_1.BankOK (bank326 u) := by
  let q := bank326 u
  refine ⟨?_,?_,by change 6696 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6696+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6696 1474≤55864419956306
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank327 (u : ℕ) : P3_7_1.BankOK (bank327 u) := by
  let q := bank327 u
  refine ⟨?_,?_,by change 6696 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6696+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6696 1512≤56980856955989
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank328 (u : ℕ) : P3_7_1.BankOK (bank328 u) := by
  let q := bank328 u
  refine ⟨?_,?_,by change 6697 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1445≤4800; decide)
      (by change 4800+1445≤6697+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445=6*3317023033262080
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6697 1445≤55032215749682
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank329 (u : ℕ) : P3_7_1.BankOK (bank329 u) := by
  let q := bank329 u
  refine ⟨?_,?_,by change 6697 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6697+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6697 1474≤55891290082931
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank330 (u : ℕ) : P3_7_1.BankOK (bank330 u) := by
  let q := bank330 u
  refine ⟨?_,?_,by change 6697 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6697+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6697 1512≤57008284046562
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank331 (u : ℕ) : P3_7_1.BankOK (bank331 u) := by
  let q := bank331 u
  refine ⟨?_,?_,by change 6698 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1421≤4800; decide)
      (by change 4800+1421≤6698+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1421) 1421=6*3274891856707584
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6698 1421≤54342858960622
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank332 (u : ℕ) : P3_7_1.BankOK (bank332 u) := by
  let q := bank332 u
  refine ⟨?_,?_,by change 6698 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1445≤4800; decide)
      (by change 4800+1445≤6698+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445=6*3317023033262080
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6698 1445≤55058665830093
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank333 (u : ℕ) : P3_7_1.BankOK (bank333 u) := by
  let q := bank333 u
  refine ⟨?_,?_,by change 6698 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6698+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 6698 1474≤55918169002031
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank334 (u : ℕ) : P3_7_1.BankOK (bank334 u) := by
  let q := bank334 u
  refine ⟨?_,?_,by change 7835 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1720≤5620; decide)
      (by change 5620+1720≤7835+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5620-2*1720) 1720=6*5390441861611520
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7835 1720≤104477286568219
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank335 (u : ℕ) : P3_7_1.BankOK (bank335 u) := by
  let q := bank335 u
  refine ⟨?_,?_,by change 7946 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7946+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7946 1796≤113058766636997
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank336 (u : ℕ) : P3_7_1.BankOK (bank336 u) := by
  let q := bank336 u
  refine ⟨?_,?_,by change 7948 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7948+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7948 1750≤110890906752819
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank337 (u : ℕ) : P3_7_1.BankOK (bank337 u) := by
  let q := bank337 u
  refine ⟨?_,?_,by change 7948 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7948+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7948 1796≤113150499898987
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank338 (u : ℕ) : P3_7_1.BankOK (bank338 u) := by
  let q := bank338 u
  refine ⟨?_,?_,by change 7950 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7950+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7950 1750≤110980791054694
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank339 (u : ℕ) : P3_7_1.BankOK (bank339 u) := by
  let q := bank339 u
  refine ⟨?_,?_,by change 7950 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7950+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7950 1796≤113242283843565
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank340 (u : ℕ) : P3_7_1.BankOK (bank340 u) := by
  let q := bank340 u
  refine ⟨?_,?_,by change 7951 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7951+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7951 1750≤111025751789870
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank341 (u : ℕ) : P3_7_1.BankOK (bank341 u) := by
  let q := bank341 u
  refine ⟨?_,?_,by change 7951 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7951+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7951 1796≤113288194826317
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank342 (u : ℕ) : P3_7_1.BankOK (bank342 u) := by
  let q := bank342 u
  refine ⟨?_,?_,by change 7952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1716≤5700; decide)
      (by change 5700+1716≤7952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716=6*5553838907981824
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7952 1716≤109384694947514
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank343 (u : ℕ) : P3_7_1.BankOK (bank343 u) := by
  let q := bank343 u
  refine ⟨?_,?_,by change 7952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7952 1750≤111070724916873
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank344 (u : ℕ) : P3_7_1.BankOK (bank344 u) := by
  let q := bank344 u
  refine ⟨?_,?_,by change 7952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7952 1796≤113334118485107
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank345 (u : ℕ) : P3_7_1.BankOK (bank345 u) := by
  let q := bank345 u
  refine ⟨?_,?_,by change 7953 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1716≤5700; decide)
      (by change 5700+1716≤7953+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716=6*5553838907981824
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7953 1716≤109428971647179
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank346 (u : ℕ) : P3_7_1.BankOK (bank346 u) := by
  let q := bank346 u
  refine ⟨?_,?_,by change 7953 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7953+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7953 1750≤111115710437454
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank347 (u : ℕ) : P3_7_1.BankOK (bank347 u) := by
  let q := bank347 u
  refine ⟨?_,?_,by change 7954 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1716≤5700; decide)
      (by change 5700+1716≤7954+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716=6*5553838907981824
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7954 1716≤109473260530676
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank348 (u : ℕ) : P3_7_1.BankOK (bank348 u) := by
  let q := bank348 u
  refine ⟨?_,?_,by change 7954 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7954+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 7954 1750≤111160708353364
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank349 (u : ℕ) : P3_7_1.BankOK (bank349 u) := by
  let q := bank349 u
  refine ⟨?_,?_,by change 9621 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9621+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9621 2118≤238016971510476
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank350 (u : ℕ) : P3_7_1.BankOK (bank350 u) := by
  let q := bank350 u
  refine ⟨?_,?_,by change 9621 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2174≤6900; decide)
      (by change 6900+2174≤9621+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174=6*10196763128627200
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9621 2174≤242895948111878
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank351 (u : ℕ) : P3_7_1.BankOK (bank351 u) := by
  let q := bank351 u
  refine ⟨?_,?_,by change 9623 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9623+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9623 2118≤238176347849000
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank352 (u : ℕ) : P3_7_1.BankOK (bank352 u) := by
  let q := bank352 u
  refine ⟨?_,?_,by change 9623 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2174≤6900; decide)
      (by change 6900+2174≤9623+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174=6*10196763128627200
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9623 2174≤243058712908678
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank353 (u : ℕ) : P3_7_1.BankOK (bank353 u) := by
  let q := bank353 u
  refine ⟨?_,?_,by change 9625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9625 2118≤238335796784464
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank354 (u : ℕ) : P3_7_1.BankOK (bank354 u) := by
  let q := bank354 u
  refine ⟨?_,?_,by change 9625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2174≤6900; decide)
      (by change 6900+2174≤9625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174=6*10196763128627200
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9625 2174≤243221551977378
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank355 (u : ℕ) : P3_7_1.BankOK (bank355 u) := by
  let q := bank355 u
  refine ⟨?_,?_,by change 9626 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2077≤6900; decide)
      (by change 6900+2077≤9626+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077=6*9849424459857920
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9626 2077≤234809190715807
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank356 (u : ℕ) : P3_7_1.BankOK (bank356 u) := by
  let q := bank356 u
  refine ⟨?_,?_,by change 9626 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9626+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9626 2118≤238415548481346
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank357 (u : ℕ) : P3_7_1.BankOK (bank357 u) := by
  let q := bank357 u
  refine ⟨?_,?_,by change 9627 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9627+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9627 2118≤238495318333820
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank358 (u : ℕ) : P3_7_1.BankOK (bank358 u) := by
  let q := bank358 u
  refine ⟨?_,?_,by change 9628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2042≤6900; decide)
      (by change 6900+2042≤9628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2042) 2042=6*9722458861731840
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9628 2042≤231866079487253
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank359 (u : ℕ) : P3_7_1.BankOK (bank359 u) := by
  let q := bank359 u
  refine ⟨?_,?_,by change 9628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2077≤6900; decide)
      (by change 6900+2077≤9628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077=6*9849424459857920
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9628 2077≤234966243278304
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank360 (u : ℕ) : P3_7_1.BankOK (bank360 u) := by
  let q := bank360 u
  refine ⟨?_,?_,by change 9628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9628 2118≤238575106344005
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank361 (u : ℕ) : P3_7_1.BankOK (bank361 u) := by
  let q := bank361 u
  refine ⟨?_,?_,by change 9629 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2077≤6900; decide)
      (by change 6900+2077≤9629+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077=6*9849424459857920
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 9629 2077≤235044796335102
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank362 (u : ℕ) : P3_7_1.BankOK (bank362 u) := by
  let q := bank362 u
  refine ⟨?_,?_,by change 11575 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11575+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11575 2548≤498569901356632
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank363 (u : ℕ) : P3_7_1.BankOK (bank363 u) := by
  let q := bank363 u
  refine ⟨?_,?_,by change 11575 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2615≤8300; decide)
      (by change 8300+2615≤11575+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11575 2615≤508734991702659
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank364 (u : ℕ) : P3_7_1.BankOK (bank364 u) := by
  let q := bank364 u
  refine ⟨?_,?_,by change 11577 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2498≤8300; decide)
      (by change 8300+2498≤11577+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11577 2498≤491197457313663
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank365 (u : ℕ) : P3_7_1.BankOK (bank365 u) := by
  let q := bank365 u
  refine ⟨?_,?_,by change 11577 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11577+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11577 2548≤498847383098023
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank366 (u : ℕ) : P3_7_1.BankOK (bank366 u) := by
  let q := bank366 u
  refine ⟨?_,?_,by change 11577 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2615≤8300; decide)
      (by change 8300+2615≤11577+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11577 2615≤509018341309343
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank367 (u : ℕ) : P3_7_1.BankOK (bank367 u) := by
  let q := bank367 u
  refine ⟨?_,?_,by change 11579 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2498≤8300; decide)
      (by change 8300+2498≤11579+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11579 2498≤491470625461013
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank368 (u : ℕ) : P3_7_1.BankOK (bank368 u) := by
  let q := bank368 u
  refine ⟨?_,?_,by change 11579 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11579+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11579 2548≤499124969898998
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank369 (u : ℕ) : P3_7_1.BankOK (bank369 u) := by
  let q := bank369 u
  refine ⟨?_,?_,by change 11579 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2615≤8300; decide)
      (by change 8300+2615≤11579+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11579 2615≤509301798386539
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank370 (u : ℕ) : P3_7_1.BankOK (bank370 u) := by
  let q := bank370 u
  refine ⟨?_,?_,by change 11580 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11580+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11580 2548≤499263802703202
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank371 (u : ℕ) : P3_7_1.BankOK (bank371 u) := by
  let q := bank371 u
  refine ⟨?_,?_,by change 11581 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2498≤8300; decide)
      (by change 8300+2498≤11581+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11581 2498≤491743896877039
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank372 (u : ℕ) : P3_7_1.BankOK (bank372 u) := by
  let q := bank372 u
  refine ⟨?_,?_,by change 11581 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11581+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11581 2548≤499402661779949
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank373 (u : ℕ) : P3_7_1.BankOK (bank373 u) := by
  let q := bank373 u
  refine ⟨?_,?_,by change 11582 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2498≤8300; decide)
      (by change 8300+2498≤11582+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11582 2498≤491880571317053
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank374 (u : ℕ) : P3_7_1.BankOK (bank374 u) := by
  let q := bank374 u
  refine ⟨?_,?_,by change 11582 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11582+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 11582 2548≤499541547131788
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank375 (u : ℕ) : P3_7_1.BankOK (bank375 u) := by
  let q := bank375 u
  refine ⟨?_,?_,by change 13948 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13948+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13948 3070≤1050983571587703
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank376 (u : ℕ) : P3_7_1.BankOK (bank376 u) := by
  let q := bank376 u
  refine ⟨?_,?_,by change 13948 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3150≤10000; decide)
      (by change 10000+3150≤13948+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13948 3150≤1072221490229155
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank377 (u : ℕ) : P3_7_1.BankOK (bank377 u) := by
  let q := bank377 u
  refine ⟨?_,?_,by change 13950 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13950+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13950 3070≤1051468979452278
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank378 (u : ℕ) : P3_7_1.BankOK (bank378 u) := by
  let q := bank378 u
  refine ⟨?_,?_,by change 13950 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3150≤10000; decide)
      (by change 10000+3150≤13950+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13950 3150≤1072717072025530
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank379 (u : ℕ) : P3_7_1.BankOK (bank379 u) := by
  let q := bank379 u
  refine ⟨?_,?_,by change 13952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3010≤10000; decide)
      (by change 10000+3010≤13952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13952 3010≤1035886358306578
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank380 (u : ℕ) : P3_7_1.BankOK (bank380 u) := by
  let q := bank380 u
  refine ⟨?_,?_,by change 13952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13952 3070≤1051954539834997
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank381 (u : ℕ) : P3_7_1.BankOK (bank381 u) := by
  let q := bank381 u
  refine ⟨?_,?_,by change 13952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3150≤10000; decide)
      (by change 10000+3150≤13952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13952 3150≤1073212809809009
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank382 (u : ℕ) : P3_7_1.BankOK (bank382 u) := by
  let q := bank382 u
  refine ⟨?_,?_,by change 13953 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3010≤10000; decide)
      (by change 10000+3010≤13953+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13953 3010≤1036125345444439
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank383 (u : ℕ) : P3_7_1.BankOK (bank383 u) := by
  let q := bank383 u
  refine ⟨?_,?_,by change 13953 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13953+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13953 3070≤1052197377228338
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank384 (u : ℕ) : P3_7_1.BankOK (bank384 u) := by
  let q := bank384 u
  refine ⟨?_,?_,by change 13954 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3010≤10000; decide)
      (by change 10000+3010≤13954+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13954 3010≤1036364370066239
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank385 (u : ℕ) : P3_7_1.BankOK (bank385 u) := by
  let q := bank385 u
  refine ⟨?_,?_,by change 13954 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13954+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13954 3070≤1052440252760428
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank386 (u : ℕ) : P3_7_1.BankOK (bank386 u) := by
  let q := bank386 u
  refine ⟨?_,?_,by change 13955 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3010≤10000; decide)
      (by change 10000+3010≤13955+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13955 3010≤1036603432174989
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank387 (u : ℕ) : P3_7_1.BankOK (bank387 u) := by
  let q := bank387 u
  refine ⟨?_,?_,by change 13955 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13955+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (q.shape.m-2*q.shape.J) q.shape.J =
      6*q.nodeRows := by
      change 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480
      decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = q.nodeRows
    omega
  · change P1_7_1.groupedPoleMoment 13955 3070≤1052683166434338
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

end Checkpoint.Stock6971Ranks

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a
