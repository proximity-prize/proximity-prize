import ProximityPrize.SubmissionLower.Band2351_Pencil
import ProximityPrize.SubmissionLower.Band2351_SpreadWide
import ProximityPrize.SubmissionLower.Band2351_Wide
import ProximityPrize.SubmissionLower.Band2351_ZH2313Rescue

set_option Elab.async true
-- merged module: Band2351_WideShrink
section
set_option autoImplicit true
set_option Elab.async true
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Parametric 21-Stage Multi-Helper `Wide5` + `Band.near` + `ExactRank` Engine (`Band2351_WideShrink`)

Parameterizes `Band2351.Wide` over ANY 5-helper shape profile `prof : Profile`
(combining raw `H_k`, shrunk `H_k`, neighbor-killed `H_k`, and pencil-killed `H_k`),
priced with `Band.near` (`M.overhead ≤ 2428`) and `Koala6976.Band2351.ExactRank.bound`!
-/

section ExactRank_Local
namespace Koala6976.Band2351.ExactRank
open B2351

abbrev Term := ℚ × ℚ

def pay (cap x : ℚ) (terms : List Term) : ℚ :=
  (terms.map fun t => t.2 * min t.1 (cap-x)).sum

def active (closed : Bool) (cap x : ℚ) (t : Term) : Prop :=
  if closed then cap-x ≤ t.1 else cap-x < t.1

instance (closed : Bool) (cap x : ℚ) (t : Term) : Decidable (active closed cap x t) := by
  unfold active
  cases closed <;> infer_instance

def slope (closed : Bool) (cap x : ℚ) (terms : List Term) : ℚ :=
  (terms.map fun t => if active closed cap x t then t.2 else 0).sum

private theorem term_tangent {c x z : ℚ} {t : Term} (hw : 0 ≤ t.2) (closed : Bool) :
    t.2 * min t.1 (c-z) ≤
      t.2 * min t.1 (c-x) - (if active closed c x t then t.2 else 0) * (z-x) := by
  by_cases on : active closed c x t
  · have h : c-x ≤ t.1 := by
      cases closed
      · exact le_of_lt (by simpa [active] using on)
      · simpa [active] using on
    rw [ite_eq_left on, min_eq_right h]
    have hm := mul_le_mul_of_nonneg_left (min_le_right t.1 (c-z)) hw
    nlinarith only [hm]
  · have h : t.1 ≤ c-x := by
      cases closed
      · exact le_of_not_gt (show ¬ c - x < t.1 from on)
      · exact le_of_not_ge (show ¬ c - x ≤ t.1 from on)
    rw [ite_eq_right on, zero_mul, sub_zero, min_eq_left h]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hw

theorem pay_le_affine {xs : List Term} {c x z : ℚ} (closed : Bool)
    (weights : ∀ t ∈ xs, 0 ≤ t.2) :
    pay c z xs ≤ pay c x xs - slope closed c x xs * (z-x) := by
  induction xs with
  | nil => simp [pay,slope]
  | cons t ts ih =>
    have h0 := term_tangent (c:=c) (x:=x) (z:=z) (weights t (List.mem_cons_self)) closed
    have h1 := ih (fun u hu => weights u (List.mem_cons_of_mem t hu))
    simp only [pay,slope,List.map_cons,List.sum_cons] at *
    nlinarith only [h0,h1]

theorem pay_le_support {xs : List Term} {c x z d : ℚ}
    (weights : ∀ t ∈ xs, 0 ≤ t.2)
    (lo : slope false c x xs ≤ d) (hi : d ≤ slope true c x xs) :
    pay c z xs ≤ pay c x xs - d*(z-x) := by
  rcases le_total z x with h|h
  · have ha := pay_le_affine (c:=c) (x:=x) (z:=z) false weights
    have hb := mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr h)
    nlinarith only [ha,hb]
  · have ha := pay_le_affine (c:=c) (x:=x) (z:=z) true weights
    have hb := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h)
    nlinarith only [ha,hb]

def rank (lamCoeff muCoeff : ℚ) (x y : ℚ) : ℚ :=
  4*lamCoeff*(y+2)*(x+1) - 2*lamCoeff*(x+1)^2 + muCoeff*(x+1) + (y+2)^2 + 1

structure Vertex where
  y : ℚ
  x : ℚ
  fall : ℚ
  deriving DecidableEq

structure Frame where
  lamCoeff : ℚ
  muCoeff : ℚ
  capX : ℚ
  capY : ℚ
  xs : List Term
  ys : List Term
  deriving DecidableEq

def deriv (f : Frame) (v : Vertex) : ℚ := 4*f.lamCoeff*(v.y-v.x+1) + f.muCoeff - v.fall

def atVertex (f : Frame) (v : Vertex) : ℚ :=
  rank f.lamCoeff f.muCoeff v.x v.y + pay f.capX v.x f.xs

def support (f : Frame) (v : Vertex) : Prop :=
  slope false f.capX v.x f.xs ≤ v.fall ∧ v.fall ≤ slope true f.capX v.x f.xs ∧
    deriv f v * (-v.x) ≤ 0 ∧ deriv f v * (f.capX-v.x) ≤ 0

instance (f : Frame) (v : Vertex) : Decidable (support f v) := by unfold support; infer_instance

private theorem vertex_bound {f : Frame} {v : Vertex} {x : ℚ}
    (lam : 0 ≤ f.lamCoeff) (weights : ∀ t ∈ f.xs, 0 ≤ t.2)
    (lower : 0 ≤ x) (upper : x ≤ f.capX) (test : support f v) :
    rank f.lamCoeff f.muCoeff x v.y + pay f.capX x f.xs ≤ atVertex f v := by
  have hPay := pay_le_support (z:=x) weights test.1 test.2.1
  have hSquare := mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) lam) (sq_nonneg (x-v.x))
  have hDeriv : deriv f v * (x-v.x) ≤ 0 := by
    rcases le_total 0 (deriv f v) with h|h
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right upper _) h).trans test.2.2.2
    · have hmul := mul_le_mul_of_nonpos_left (sub_le_sub_right lower v.x) h
      rw [zero_sub] at hmul
      exact hmul.trans test.2.2.1
  unfold atVertex rank deriv at *
  nlinarith only [hPay,hSquare,hDeriv]

def middle (a b : Vertex) : ℚ := (a.y+b.y)/2

def lineY (f : Frame) (a b : Vertex) (y : ℚ) : ℚ :=
  pay f.capY (middle a b) f.ys - slope true f.capY (middle a b) f.ys * (y-middle a b)

private theorem secant_bound (lamCoeff muCoeff x y l u A B target : ℚ)
    (low : l ≤ y) (high : y ≤ u)
    (h₀ : rank lamCoeff muCoeff x l + (A+B*l) ≤ target)
    (h₁ : rank lamCoeff muCoeff x u + (A+B*u) ≤ target) :
    rank lamCoeff muCoeff x y + (A+B*y) ≤ target := by
  let coeff := 4*lamCoeff*(x+1)+4+B
  by_cases ht : 0 ≤ y+l+coeff
  · have hm := mul_nonneg (sub_nonneg.mpr high) (show 0 ≤ u+y+coeff by linarith only [low,high,ht])
    have eq : rank lamCoeff muCoeff x u + (A+B*u) - (rank lamCoeff muCoeff x y + (A+B*y)) =
        (u-y)*(u+y+coeff) := by unfold rank coeff; ring
    linarith only [hm,eq,h₁]
  · have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr low) (le_of_not_ge ht)
    have eq : rank lamCoeff muCoeff x y + (A+B*y) - (rank lamCoeff muCoeff x l + (A+B*l)) =
        (y-l)*(y+l+coeff) := by unfold rank coeff; ring
    linarith only [hm,eq,h₀]

def adjacent (f : Frame) (limit : ℚ) (a b : Vertex) : Prop :=
  a.y ≤ b.y ∧ atVertex f a + lineY f a b a.y ≤ limit ∧ atVertex f b + lineY f a b b.y ≤ limit

instance (f : Frame) (limit : ℚ) (a b : Vertex) : Decidable (adjacent f limit a b) := by
  unfold adjacent; infer_instance

private theorem segment_bound {f : Frame} {a b : Vertex} {x y limit : ℚ}
    (lam : 0 ≤ f.lamCoeff) (wx : ∀ t ∈ f.xs, 0 ≤ t.2) (wy : ∀ t ∈ f.ys, 0 ≤ t.2)
    (lx : 0 ≤ x) (ux : x ≤ f.capX) (ly : a.y ≤ y) (uy : y ≤ b.y)
    (ha : support f a) (hb : support f b) (edge : adjacent f limit a b) :
    rank f.lamCoeff f.muCoeff x y + pay f.capX x f.xs + pay f.capY y f.ys ≤ limit := by
  have h₀ := vertex_bound lam wx lx ux ha
  have h₁ := vertex_bound lam wx lx ux hb
  have hy := pay_le_affine (c:=f.capY) (x:=middle a b) (z:=y) true wy
  let D := slope true f.capY (middle a b) f.ys
  let A := pay f.capY (middle a b) f.ys + D*middle a b + pay f.capX x f.xs
  have ee (z : ℚ) : A + (-D)*z = lineY f a b z + pay f.capX x f.xs := by
    unfold A D lineY; ring
  have s₀ : rank f.lamCoeff f.muCoeff x a.y + (A+(-D)*a.y) ≤ limit := by
    rw [ee]; linarith only [h₀,edge.2.1]
  have s₁ : rank f.lamCoeff f.muCoeff x b.y + (A+(-D)*b.y) ≤ limit := by
    rw [ee]; linarith only [h₁,edge.2.2]
  have h := secant_bound f.lamCoeff f.muCoeff x y a.y b.y A (-D) limit ly uy s₀ s₁
  rw [ee] at h
  unfold lineY at h
  linarith only [h,hy]

def checkFrom (f : Frame) (limit : ℚ) (a : Vertex) : List Vertex → Prop
  | [] => a.y = f.capY ∧ atVertex f a + pay f.capY a.y f.ys ≤ limit
  | b::more => support f b ∧ adjacent f limit a b ∧ checkFrom f limit b more

instance (f : Frame) (limit : ℚ) (a : Vertex) (rest : List Vertex) :
    Decidable (checkFrom f limit a rest) := by
  induction rest generalizing a with
  | nil => unfold checkFrom; infer_instance
  | cons b bs ih =>
    haveI := ih b
    change Decidable (support f b ∧ adjacent f limit a b ∧ checkFrom f limit b bs)
    infer_instance

private theorem from_bound {f : Frame} {limit x y : ℚ} {a : Vertex} {rest : List Vertex}
    (lam : 0 ≤ f.lamCoeff) (wx : ∀ t ∈ f.xs, 0 ≤ t.2) (wy : ∀ t ∈ f.ys, 0 ≤ t.2)
    (lx : 0 ≤ x) (ux : x ≤ f.capX) (ly : a.y ≤ y) (uy : y ≤ f.capY)
    (ha : support f a) (h : checkFrom f limit a rest) :
    rank f.lamCoeff f.muCoeff x y + pay f.capX x f.xs + pay f.capY y f.ys ≤ limit := by
  induction rest generalizing a with
  | nil =>
    obtain ⟨top,check⟩ := h
    have eq : y = a.y := le_antisymm (top.symm ▸ uy) ly
    rw [eq]
    have b := vertex_bound lam wx lx ux ha
    linarith only [b,check]
  | cons b rest ih =>
    obtain ⟨hb,edge,tail⟩ := h
    rcases le_total y b.y with left|right
    · exact segment_bound lam wx wy lx ux ly left ha hb edge
    · exact ih right hb tail

def checked (f : Frame) (limit : ℚ) (first : Vertex) (rest : List Vertex) : Prop :=
  first.y = 0 ∧ support f first ∧ checkFrom f limit first rest

instance (f : Frame) (limit : ℚ) (first : Vertex) (rest : List Vertex) :
    Decidable (checked f limit first rest) := by unfold checked; infer_instance

theorem bound {f : Frame} {limit x y : ℚ} {first : Vertex} {rest : List Vertex}
    (lam : 0 ≤ f.lamCoeff) (wx : ∀ t ∈ f.xs, 0 ≤ t.2) (wy : ∀ t ∈ f.ys, 0 ≤ t.2)
    (lx : 0 ≤ x) (ux : x ≤ f.capX) (ly : 0 ≤ y) (uy : y ≤ f.capY)
    (test : checked f limit first rest) :
    rank f.lamCoeff f.muCoeff x y + pay f.capX x f.xs + pay f.capY y f.ys ≤ limit :=
  from_bound lam wx wy lx ux (test.1.symm ▸ ly) uy test.2.1 test.2.2

end Koala6976.Band2351.ExactRank

end ExactRank_Local

namespace Koala6976.Band2351.WideShrink
open B2351
noncomputable section

open Finset Polynomial
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open Koala6976.Band2351.Helper5
  (helperBank helperReserve helperCutoff helper_nonzero helper_not_two helper_cutoff_fit
   helper_common_caps)
open Koala6976.Band2351.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6976.Band2351.Wide (TerminalPass SurfacePass terminal_failure)
open B2351.Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6976.Band2351.ExactRank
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

/-- A 5-helper `Wide5` profile on `[2351, 2428]` (fixed 21 free banks from `WideData`,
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
  ∑ i : Fin 21, (Band.near.fixedFee (freeShape i).B (freeShape i).J +
    Band.near.fixedFee (prof.movingShape i).B (prof.movingShape i).J)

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
  ((Band.near.fixedFee (b + 2) (min (j + 1) (b + 2)) : ℚ) +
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
    Band.near.RateOK (prof.degreeRate i.val) (prof.heightRate i.val) ∧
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
        Band.near.fixedFee (freeShape ⟨i, hi⟩).B (freeShape ⟨i, hi⟩).J +
        Band.near.fixedFee (prof.movingShape ⟨i, hi⟩).B (prof.movingShape ⟨i, hi⟩).J
      else 0) 21 := by
  unfold Profile.fixedLimit
  let g : ℕ → ℕ := fun i =>
    if hi : i < 21 then
      Band.near.fixedFee (freeShape ⟨i, hi⟩).B (freeShape ⟨i, hi⟩).J +
      Band.near.fixedFee (prof.movingShape ⟨i, hi⟩).B (prof.movingShape ⟨i, hi⟩).J
    else 0
  have h1 : ∑ i : Fin 21, (Band.near.fixedFee (freeShape i).B (freeShape i).J +
      Band.near.fixedFee (prof.movingShape i).B (prof.movingShape i).J) =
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
  (List.range 21).map fun i => (prof.history i k, tab (i + 1) k - tab i k)

def tableFrame (prof : Profile) (tab : ℕ → Mass) : Frame :=
  ⟨Band.near.lambda, Band.near.mu, prof.initialCap 1, prof.initialCap 2,
   tableTerms prof tab 1, tableTerms prof tab 2⟩

def tableCommonLoss (prof : Profile) (tab : ℕ → Mass) : ℚ :=
  sumN (fun i => (tab (i + 1) 0 - tab i 0) * prof.history i 0 +
    (tab (i + 1) 3 - tab i 3) * prof.history i 3) 21

private theorem fixed_le_rank_near (j b : ℕ) (h : j ≤ b) :
    (Band.near.fixedFee (b + 2) (min (j + 1) (b + 2)) : ℚ) ≤
      Koala6976.Band2351.ExactRank.rank Band.near.lambda Band.near.mu j b := by
  let B := b + 2
  let J := j + 1
  have hJB : J ≤ B := by dsimp [J, B]; omega
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hJ : 1 ≤ 2 * J := by dsimp [J]; omega
  let top := Band.near.mu + 2 * Band.near.lambda * (B - 1 : ℕ)
  let edge := Band.near.lambda * (2 * J - 1 : ℕ)
  let q := mix B J top (min top edge)
  have a := Band.near.lambda_nonneg
  have z := Band.near.mu_nonneg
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
  have gain : 0 ≤ Band.near.lambda * ((B : ℚ) + (J : ℚ)) := by positivity
  change (Band.near.fixedFee B (min J B) : ℚ) ≤ _
  rw [min_eq_left hJB, Band.near.fixedFee_eq]
  change ((q.ceil.toNat + B ^ 2 : ℕ) : ℚ) ≤ _
  rw [Nat.cast_add, qc, Nat.cast_pow]
  unfold Koala6976.Band2351.ExactRank.rank at *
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
    (cert : Koala6976.Band2351.ExactRank.checked f limit first rest)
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
  have h := Koala6976.Band2351.ExactRank.bound (f := tableFrame prof tab) (x := (j : ℚ)) (y := (b : ℚ))
    Band.near.lambda_nonneg (nonneg_terms 1) (nonneg_terms 2)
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
  change Koala6976.Band2351.ExactRank.rank Band.near.lambda Band.near.mu (j : ℚ) (b : ℚ) +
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

/-- Slot constructor 1: reuse a raw helper `R_raw.out k` from `Band2351.Wide.Rows`. -/
def HelperSlot.ofRaw {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Band2351.Wide.Rows F Crt) (k : Fin 5)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    HelperSlot F R.source (helperBank k).shape (helperReserve k) :=
  ⟨evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat),
   R.out k,
   fun γ hγ _ hH => contact_at_mark F Crt noPole residues hH
     (helper_cutoff_fit k lo (hi.trans (by decide))) γ hγ⟩

/-- Slot constructor 2: shrunk helper `bankAt k U` for a known common prime `G`,
retaining `out.exception = G`. -/
theorem HelperSlot.ofShrunk {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5) (U : ℕ) (hU : U ≤ (helperBank k).shape.U) {G : Jet}
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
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
      s.m * 179672 := by
    rw [hm]
    exact helper_cutoff_fit k lo (hi.trans (by decide))
  exact contact_at_mark F Crt noPole residues hH hfit γ hγ


/-- Slot constructor 2b: any shrunk auxiliary bank `(s, rBank, cut)` with `helperReserve k ≤ rBank`
for a known common prime `G`, retaining `out.exception = G` (used for `Aux1` in slot 1 and `Aux4` in slot 4). -/
theorem HelperSlot.ofShrunkBank {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5) (s : Shape) (rBank cut : ℕ) {G : Jet}
    (hr : helperReserve k ≤ rBank)
    (hfit : cut + 2 * M.overhead.toNat * rBank < s.m * 179672)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hshr : Common (evaluated Crt (word M) s cut) G ∧
      (∃ H ∈ evaluated Crt (word M) s cut, H ≠ 0) ∧
      (∀ Q₁ Q₂,
        Common (evaluated Crt (word M) s cut) Q₁ →
        Common (evaluated Crt (word M) s cut) Q₂ →
        IsRelPrime Q₁ Q₂ → False)) :
    ∃ sl : HelperSlot F P s (helperReserve k),
      sl.out.exception = G := by
  let V := evaluated Crt (word M) s cut
  obtain ⟨out, hout⟩ := Prefix6969KnownHelper.prepare_known P freeShape copies V s
    hshr.1 nz pcaps hshr.2.1 (fun _ hH => evaluated_shape Crt (word M) hH) hshr.2.2
  refine ⟨⟨V, out, ?_⟩, hout⟩
  intro γ hγ H hH
  exact native_mono (Nat.add_le_add_right hr 1) (contact_at_mark F Crt noPole residues hH hfit γ hγ)

/-- Slot constructor 3: universal pencil annihilator (`out.exception = 1`, ZERO points stripped!)
combining `H_k` with ANY avoiding `Q ∈ evaluated Crt (word M) sQ cutQ` (`¬ G ∣ Q`) whose
reserve is at least `helperReserve k`. -/
theorem HelperSlot.ofPencil {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5) {G Q : Jet} {sQ : Shape} {cutQ rQ : ℕ}
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (known : Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) G)
    (hQmem : Q ∈ evaluated Crt (word M) sQ cutQ)
    (hQavoid : ¬ G ∣ Q)
    (hrQ : helperReserve k ≤ rQ)
    (hQfit : cutQ + 2 * M.overhead.toNat * rQ < sQ.m * 179672) :
    ∃ sl : HelperSlot F P (Band2351.Pencil.maxShape (helperBank k).shape sQ) (helperReserve k),
      sl.out.exception = 1 := by
  have hiAll : M.overhead.toNat ≤ 33911 := hi.trans (by decide)
  let V := evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)
  obtain ⟨out, hout⟩ := Band2351.Pencil.prepare_pencil P freeShape copies V
    (helperBank k).shape sQ known
    (fun _ _ c₁ c₂ cop => helper_not_two k Crt (word M) lo hiAll c₁.1 c₂.1 cop
      c₁.2.1 c₂.2.1 c₁.2.2.1 c₂.2.2.1 c₁.2.2.2 c₂.2.2.2)
    hQavoid nz pcaps
    (helper_nonzero k Crt (word M) lo hiAll)
    (fun _ hH => evaluated_shape Crt (word M) hH)
    (evaluated_shape Crt (word M) hQmem)
  refine ⟨⟨V ⊔ Submodule.span FX {Q}, out, ?_⟩, hout⟩
  intro γ hγ
  apply Band2351.Pencil.native_of_mem_sup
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

/-- Assemble `Rows prof F Crt` directly from `Band2351.Wide.rows`'s free banks `P` and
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
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ P : Fin 21 → Jet,
      (∀ i, P i ≠ 0) ∧
      (∀ i, RowCaps (P i) (freeShape i)) ∧
      (∀ i γ, γ ∈ Γ →
        Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i + 1) (P i)) := by
  have hi2428 : M.overhead.toNat ≤ 2428 := hi.trans (by decide)
  choose P inside nz using Band2351.Wide.free_rows Crt (word M) lo hi2428
  refine ⟨P, nz, fun i => evaluated_shape Crt (word M) (inside i), fun i γ mem => ?_⟩
  exact contact_at_mark F Crt noPole residues (inside i) (cutoff_fit lo hi2428 i) γ mem


/-- Slot constructor 1a: raw helper `H_k` when it has NO common prime (`exception = 1`). -/
theorem HelperSlot.ofRawUnit {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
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
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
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
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (known : Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) G)
    (havoid : ∃ Q ∈ evaluated Crt (word M) (helperBank k').shape (helperCutoff k' M.overhead.toNat),
      ¬ G ∣ Q) :
    ∃ sl : HelperSlot F P (Band2351.Pencil.maxShape (helperBank k).shape (helperBank k').shape)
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
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<179672)) (by decide : 0<1)) γ hγ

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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ Band.near.last) :
    R.fixedMarks.card≤prof.fixedLimit := by
  calc
    _ ≤ ∑ i : Fin 21, (R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation).card :=
      card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
      (Band.near.fixed_count R.family hi (free_ode_guard i) _ (R.fixedFree i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2))
      (Band.near.fixed_count R.family hi (R.valid.moving_ode_guard i) _ (R.fixedMoving i).equation_caps (filter_subset _ _)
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
    (C : CutBooks ini) (hiM : M.overhead.toNat ≤ Band.near.last) {i : ℕ} (hi : i < 21) :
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
  have count := Band.near.curve_count R.family hiM ok (C.cover i)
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
    (C : CutBooks ini) (hi : M.overhead.toNat ≤ Band.near.last) :
    C.lossMarks.card + prof.retainedCharge ini.final ≤ prof.lossCap := by
  have size (k : Fin 4) : mass ini.rankExit k ≤ prof.initialCap k :=
    (mass_mono (subset_union_left : ini.rankExit ⊆ ini.rankExit ∪ ini.parents) k).trans (ini.fits k)
  have mix : mass ini.rankExit 1 ≤ mass ini.rankExit 2 :=
    B2351.Research6969.MixedSectionCredit.mass_le _ (fun I mem => (ini.rank_geom I mem).1)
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
      (Band.near.fixedFee (mass ini.rankExit 2 + 2)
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
    (C : CutBooks ini) (hi : M.overhead.toNat ≤ Band.near.last) :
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
    (hi : M.overhead.toNat ≤ Band.near.last) (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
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
zero-loci `Γ \ R.marks` directly into a `Koala6976.Band2351.Packet530k.Packet`. -/
theorem packet_of_profile {prof : Profile} {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ Band.near.last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (zeroCap : ℕ)
    (hZero : (Γ.filter (fun γ => ∃ k : Fin 5,
      jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)).card ≤ zeroCap) :
    Nonempty (Koala6976.Band2351.Packet530k.Packet F Crt (prof.prefixCap + zeroCap)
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
    (P : Koala6976.Band2351.Packet530k.Packet F Crt fee ord seed e v)
    (he : e ≤ e') (hv : v ≤ v')
    (hbill : fee + (ord' - ord) * e + (seed' - seed) * v ≤ fee') :
    Nonempty (Koala6976.Band2351.Packet530k.Packet F Crt fee' ord' seed' e' v') := by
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

section FastCertHelpers
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open P1_7_4 (Mass dotQ)
open B2351.Research6970.Height2313.Lower6960.Prefix6969Main (Band)

/-! ### Fast Compact Certificate Helpers for `Band2351_WideProfiles0..9` -/

private def checkCurveRangeNear (a h : ℕ) : ℕ → Bool
  | 0 => true
  | g + 1 =>
    let g1 := Nat.add g 1
    (Nat.ble 2130706434 (Nat.mul a g1) ||
      Nat.ble (Nat.mul (Nat.sub 2130706434 (Nat.mul a g1))
        (Nat.sub (Nat.mul 807936347387358 g1) 403965284455624))
        (Nat.mul (Nat.mul h 1036999407) 2130706434)) &&
    checkCurveRangeNear a h g

def checkRateOKListNear : List ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | a :: as, h :: hs, n + 1 =>
    Nat.ble 2130706434 (Nat.mul 81 a) && checkCurveRangeNear a h 80 && checkRateOKListNear as hs n
  | _, _, _ + 1 => false

private theorem curveUnit_near_eq_nat (g : ℕ) (hg : 0 < g) :
    Band.near.curveUnit g =
      (((807936347387358 * g - 403965284455624 : ℕ) : ℚ) / (1036999407 : ℚ)) := by
  have h0 : Band.near.curveUnit 0 = -(403965284455624 : ℚ) / 1036999407 := by decide +kernel
  have h1 : Band.near.curveUnit 1 = (403971062931734 : ℚ) / 1036999407 := by decide +kernel
  have hlin : Band.near.curveUnit g =
      (g : ℚ) * (Band.near.curveUnit 1 - Band.near.curveUnit 0) + Band.near.curveUnit 0 := by
    change Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit g =
      (g : ℚ) * (Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 1 -
        Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 0) +
      Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 0
    unfold Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit
    push_cast; ring
  have hsub : 403965284455624 ≤ 807936347387358 * g := by omega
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
          have hnat : (2130706434 - a * (m + 1)) * (807936347387358 * (m + 1) - 403965284455624) ≤
              h * 1036999407 * 2130706434 := by
            have := Nat.le_of_ble_eq_true hle_nat
            simpa [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using this
          have hq : ((2130706434 : ℚ) - (a : ℚ) * ((m + 1 : ℕ) : ℚ)) *
              (((807936347387358 * (m + 1) - 403965284455624 : ℕ) : ℚ)) ≤
              (h : ℚ) * (1036999407 : ℚ) * (2130706434 : ℚ) := by
            have hq0 : (((2130706434 - a * (m + 1)) * (807936347387358 * (m + 1) - 403965284455624) : ℕ) : ℚ) ≤
                ((h * 1036999407 * 2130706434 : ℕ) : ℚ) := by exact_mod_cast hnat
            rw [Nat.cast_mul, Nat.cast_sub hlt', Nat.cast_mul] at hq0
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using hq0
          have hmul : (1 - (a : ℚ) * ((m + 1 : ℕ) : ℚ) / (2130706434 : ℚ)) *
              (((807936347387358 * (m + 1) - 403965284455624 : ℕ) : ℚ) / (1036999407 : ℚ)) =
              ((2130706434 : ℚ) - (a : ℚ) * ((m + 1 : ℕ) : ℚ)) *
              (((807936347387358 * (m + 1) - 403965284455624 : ℕ) : ℚ)) / ((1036999407 : ℚ) * (2130706434 : ℚ)) := by
            ring
          rw [hmul, div_le_iff₀ (by norm_num : (0 : ℚ) < 1036999407 * 2130706434)]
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
          refine ⟨?_, Nat.cast_nonneg h, checkCurveRangeNear_sound a h 80 hchk.1.2⟩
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
    (hr : checkRateOKListNear prof.degreeRates prof.heightRates 21 = true)
    (hd : (List.range 21).all (fun i =>
      decide (min sLim (dot4 (prof.cutWeight 0 i) (prof.history i)) ≤ (prof.degreeRate i : ℚ))) = true) :
    ∀ i : Fin 21,
      Band.near.RateOK (prof.degreeRate i.val) (prof.heightRate i.val) ∧
      min prof.seedLimit (dotQ (prof.cutWeight 0 i.val) (prof.history i.val)) ≤ prof.degreeRate i.val := by
  intro i
  refine ⟨checkRateOKListNear_sound 21 prof.degreeRates prof.heightRates hr i.val i.isLt, ?_⟩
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

def checkHistStepK (prof : Profile) (i : ℕ) (hi : i + 1 < 21) (k : Fin 4) (w : Option ℕ) : Bool :=
  let j : Fin 21 := ⟨i + 1, hi⟩
  match w with
  | none => decide (prof.history i k ≤ prof.history (i + 1) k)
  | some r =>
    Nat.ble r (WideData.reserve j) &&
    decide (HighCore82258_3.cornerBound (WideData.freeShape j) (prof.movingShape j) (r + 1) (WideData.reserve j + 1) true k ≤ prof.history (i + 1) k)

def checkHistSteps (prof : Profile) (wits : List (Option ℕ)) : Bool :=
  (List.range 20).all fun i =>
    if hi : i + 1 < 21 then
      checkHistStepK prof i hi 0 (wits.getD (4 * i) none) &&
      checkHistStepK prof i hi 1 (wits.getD (4 * i + 1) none) &&
      checkHistStepK prof i hi 2 (wits.getD (4 * i + 2) none) &&
      checkHistStepK prof i hi 3 (wits.getD (4 * i + 3) none)
    else false

private theorem checkHistStepK_sound (prof : Profile) (i : ℕ) (hi : i + 1 < 21) (k : Fin 4) (w : Option ℕ)
    (h : checkHistStepK prof i hi k w = true) :
    let j : Fin 21 := ⟨i + 1, hi⟩
    min (prof.history i k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (prof.movingShape j) (WideData.reserve j) true k) ≤
      prof.history (i + 1) k := by
  cases w with
  | none =>
    simp only [checkHistStepK] at h
    exact (min_le_left _ _).trans (of_decide_eq_true h)
  | some r =>
    simp only [checkHistStepK, Bool.and_eq_true] at h
    have hr : r < WideData.reserve ⟨i + 1, hi⟩ + 1 :=
      Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h.1)
    exact (min_le_right _ _).trans
      ((pairedCap_le_witness _ _ _ _ _ r hr).trans (of_decide_eq_true h.2))

theorem history_step_of_fast (prof : Profile) (wits : List (Option ℕ))
    (h : checkHistSteps prof wits = true) :
    ∀ (i : Fin 20) (k : Fin 4),
      let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
      min (prof.history i.val k)
        (HighCore82258_3.pairedCap (WideData.freeShape j) (prof.movingShape j) (WideData.reserve j) true k) ≤
        prof.history (i.val + 1) k := by
  intro i k
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have hlt : i.val + 1 < 21 := by have := i.isLt; omega
  simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at hi
  fin_cases k
  · exact checkHistStepK_sound prof i.val hlt 0 _ hi.1.1.1
  · exact checkHistStepK_sound prof i.val hlt 1 _ hi.1.1.2
  · exact checkHistStepK_sound prof i.val hlt 2 _ hi.1.2
  · exact checkHistStepK_sound prof i.val hlt 3 _ hi.2

end FastCertHelpers

end Koala6976.Band2351.WideShrink

end

-- merged module: Band2351_WideProfiles6
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.WideProfiles
open B2351
noncomputable section

open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open B2351.Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6976.Band2351.WideShrink
  (Profile running_eq_table weightedBill_eq_of_table pointwise_of_checked
   pairedCap_le_witness fixedLimit_eq_sumNat rate_spec_of_fast running_eq_table_fast history_step_of_fast)

section Prof_p_6_6_6_0_0
def p_6_6_6_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [226085939, 144982762, 122024567, 87710811, 64570594, 74427944, 74427944, 75875638, 56491361, 43440273, 73226354, 73226354, 71637394, 76878448, 72588852, 95941844, 112679472, 112679472, 134410656, 157801950, 186497715]
  heightRates := [1645918, 2662479, 3209062, 4533807, 6232497, 5377794, 5377794, 5274267, 7152767, 9359068, 5473357, 5473357, 5599728, 5204964, 5524058, 4128695, 3487341, 3487341, 2894425, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 4758434700]
  lossCap := 154058181072402383
  prefixCap := 155800637780960825
  degCap := 259
  widCap := 4946

private def p_6_6_6_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_6_6_6_0_0_seedTab (i : ℕ) : Mass := p_6_6_6_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_6_6_6_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_6_6_6_0_0.cutWeight 0) i k = p_6_6_6_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_6_6_6_0_0.cutWeight 0) p_6_6_6_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_6_6_6_0_0_seedLimit_eq : p_6_6_6_0_0.seedLimit = (1023802227796 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_6_6_6_0_0.cutWeight 0) p_6_6_6_0_0.history p_6_6_6_0_0_seedTab p_6_6_6_0_0_seedRun]
  decide +kernel

private def p_6_6_6_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_6_6_6_0_0_pointTab (i : ℕ) : Mass := p_6_6_6_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_6_6_6_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_6_6_6_0_0.cutWeight 2) i k = p_6_6_6_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_6_6_6_0_0.cutWeight 2) p_6_6_6_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_6_6_6_0_0_pointLimit_eq : p_6_6_6_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_6_6_6_0_0.cutWeight 2) (fun _ => p_6_6_6_0_0.initialMass) p_6_6_6_0_0_pointTab p_6_6_6_0_0_pointRun]
  decide +kernel

private def p_6_6_6_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1149420913876, 94732675810, 24643367351, 179405062],
  ![1149420913876, 94732675810, 24643367351, 290210211],
  ![1149420913876, 94732675810, 24643367351, 478150238],
  ![1149420913876, 94732675810, 24643367351, 675537243],
  ![1149420913876, 94732675810, 24643367351, 928642053],
  ![1149420913876, 149702401952, 24643367351, 1602582612],
  ![1149420913876, 149702401952, 24643367351, 1602582612],
  ![1507041921956, 177218725444, 24643367351, 1602582612],
  ![1507041921956, 196017507909, 24643367351, 1959858158],
  ![1507041921956, 308827238135, 24643367351, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3508271096032, 413036823960, 49586598960, 3357201780],
  ![3508271096032, 417805211888, 49586598960, 3563017410],
  ![7622387622112, 694514404440, 105152261024, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![16017986696832, 1115107474980, 220971118464, 4758434700],
  ![21603402558900, 1414661468640, 305346773250, 4758434700],
  ![93621852930000, 1626599967175, 305346773250, 4758434700]
]
private def p_6_6_6_0_0_chTab (i : ℕ) : Mass := p_6_6_6_0_0_chTabList.getD i (fun _ => 0)
private theorem p_6_6_6_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_6_6_6_0_0.chargedWeight i k = p_6_6_6_0_0_chTab i k :=
  running_eq_table_fast 21 p_6_6_6_0_0.chargedWeight p_6_6_6_0_0_chTab (by decide) (by decide +kernel)

private def p_6_6_6_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 94732675810), (95785, 0), (46260, 0), (37697, 0), (26010, 0), (15108, 54969726142), (15108, 0), (15108, 27516323492), (11689, 18798782465), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 53765806348), (7525, 4768387928), (5263, 276709192552), (5263, 138262703100), (5263, 0), (4946, 282330367440), (4946, 299553993660), (4946, 211938498535)], [(795023, 24643367351), (596992, 0), (469243, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (109108, 0), (75517, 0), (75517, 15484674641), (75517, 0), (75517, 0), (66591, 9458556968), (66591, 0), (49405, 55565662064), (49405, 40204257856), (49405, 0), (44730, 75614599584), (44730, 84375654786), (44730, 0)]⟩
private def p_6_6_6_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_6_6_6_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (61759111392076138793 / 807934273388544 : ℚ), 94732675810⟩,
  ⟨325780, 157002, (136362338731134305831 / 1036999407 : ℚ)⟩,
  ⟨492817, 163903, (265741701534482187815 / 1036999407 : ℚ)⟩,
  ⟨557643, 163903, (318116848741167941159 / 1036999407 : ℚ)⟩,
  ⟨658239, 164585, (398840793732510926375 / 1036999407 : ℚ)⟩,
  ⟨663838, 164585, (403364417729213384231 / 1036999407 : ℚ)⟩,
  ⟨685915, 164585, (421201182682812270119 / 1036999407 : ℚ)⟩,
  ⟨719506, 166847, (446512955533801965095 / 1036999407 : ℚ)⟩,
  ⟨728432, 166847, (12262826401569408347 / 28027011 : ℚ)⟩,
  ⟨745618, 166847, (467609735280523626023 / 1036999407 : ℚ)⟩,
  ⟨750293, 166847, (471386828008615069223 / 1036999407 : ℚ)⟩,
  ⟨795023, 166847, (507525728057284642343 / 1036999407 : ℚ)⟩
]
private theorem p_6_6_6_0_0_pointwise : p_6_6_6_0_0.Pointwise :=
  pointwise_of_checked p_6_6_6_0_0 p_6_6_6_0_0_chTab p_6_6_6_0_0_chRun p_6_6_6_0_0_frame p_6_6_6_0_0_v0 p_6_6_6_0_0_rest 108727972278688299
    (by decide +kernel) (by decide +kernel) (by rw [p_6_6_6_0_0_seedLimit_eq]; decide +kernel)

private theorem p_6_6_6_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_6_6_6_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_6_6_6_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_6_6_6_0_0.history (i.val + 1) k :=
  history_step_of_fast p_6_6_6_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 19, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_6_6_6_0_0_valid : p_6_6_6_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_6_6_6_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_6_6_6_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_6_6_6_0_0 _ p_6_6_6_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_6_6_6_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_6_6_6_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_6_6_6_0_0
section Prof_p_14_14_2_0_0
def p_14_14_2_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [226085939, 144982762, 126600367, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 68484220, 64194624, 90196832, 112679472, 112679472, 125793138, 157801950, 186497715]
  heightRates := [1645918, 2662479, 3081064, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5865837, 6271059, 4408360, 3487341, 3487341, 3103644, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5102390736]
  lossCap := 153820236165908865
  prefixCap := 155562692874467307
  degCap := 259
  widCap := 4946

private def p_14_14_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_14_14_2_0_0_seedTab (i : ℕ) : Mass := p_14_14_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_14_14_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_14_14_2_0_0.cutWeight 0) i k = p_14_14_2_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_14_14_2_0_0.cutWeight 0) p_14_14_2_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_14_14_2_0_0_seedLimit_eq : p_14_14_2_0_0.seedLimit = (1018457378966 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_14_14_2_0_0.cutWeight 0) p_14_14_2_0_0.history p_14_14_2_0_0_seedTab p_14_14_2_0_0_seedRun]
  decide +kernel

private def p_14_14_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_14_14_2_0_0_pointTab (i : ℕ) : Mass := p_14_14_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_14_14_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_14_14_2_0_0.cutWeight 2) i k = p_14_14_2_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_14_14_2_0_0.cutWeight 2) p_14_14_2_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_14_14_2_0_0_pointLimit_eq : p_14_14_2_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_14_14_2_0_0.cutWeight 2) (fun _ => p_14_14_2_0_0.initialMass) p_14_14_2_0_0_pointTab p_14_14_2_0_0_pointRun]
  decide +kernel

private def p_14_14_2_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1149420913876, 94732675810, 24643367351, 179405062],
  ![1149420913876, 94732675810, 24643367351, 290210211],
  ![1149420913876, 94732675810, 24643367351, 459078536],
  ![1149420913876, 94732675810, 24643367351, 609200059],
  ![1149420913876, 94732675810, 24643367351, 877219322],
  ![1260435028032, 161257472104, 24643367351, 1472244266],
  ![1260435028032, 161257472104, 24643367351, 1472244266],
  ![1260435028032, 161257472104, 24643367351, 1503454166],
  ![1260435028032, 169397855993, 24643367351, 2320875352],
  ![1260435028032, 326998453920, 24643367351, 2767347940],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3588650884],
  ![3125208895480, 424031079918, 44172321900, 3783464865],
  ![3125208895480, 432729832998, 44172321900, 4044833055],
  ![5267855776128, 602017755680, 98855727872, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![11020233647628, 992692517004, 206803918872, 5102390736],
  ![21603402558900, 1414661468640, 305346773250, 5102390736],
  ![93621852930000, 1626599967175, 305346773250, 5102390736]
]
private def p_14_14_2_0_0_chTab (i : ℕ) : Mass := p_14_14_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_14_14_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_14_14_2_0_0.chargedWeight i k = p_14_14_2_0_0_chTab i k :=
  running_eq_table_fast 21 p_14_14_2_0_0.chargedWeight p_14_14_2_0_0_chTab (by decide) (by decide +kernel)

private def p_14_14_2_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 94732675810), (95785, 0), (46260, 0), (40848, 0), (28158, 0), (16338, 66524796294), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 97032625998), (6164, 8698753080), (5263, 169287922682), (5263, 230759351860), (5263, 0), (4946, 159915409464), (4946, 421968951636), (4946, 211938498535)], [(795023, 24643367351), (596992, 0), (469243, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 9708638465), (68451, 0), (68451, 0), (58394, 9820316084), (58394, 0), (49405, 54683405972), (49405, 46500791008), (49405, 0), (44730, 61447399992), (44730, 98542854378), (44730, 0)]⟩
private def p_14_14_2_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_14_14_2_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (61759111392076138793 / 807934273388544 : ℚ), 94732675810⟩,
  ⟨325780, 155772, (137356097887402214951 / 1036999407 : ℚ)⟩,
  ⟨467487, 165152, (244267616482088076839 / 1036999407 : ℚ)⟩,
  ⟨557643, 165152, (317107738833705649703 / 1036999407 : ℚ)⟩,
  ⟨651133, 165946, (392000014239730124327 / 1036999407 : ℚ)⟩,
  ⟨653769, 165946, (394129728984382326311 / 1036999407 : ℚ)⟩,
  ⟨695915, 165946, (428180926870615901735 / 1036999407 : ℚ)⟩,
  ⟨726572, 166847, (452221819109565416999 / 1036999407 : ℚ)⟩,
  ⟨736629, 166847, (460347214097034004007 / 1036999407 : ℚ)⟩,
  ⟨745618, 166847, (467609735280523626023 / 1036999407 : ℚ)⟩,
  ⟨750293, 166847, (471386828008615069223 / 1036999407 : ℚ)⟩,
  ⟨795023, 166847, (507525728057284642343 / 1036999407 : ℚ)⟩
]
private theorem p_14_14_2_0_0_pointwise : p_14_14_2_0_0.Pointwise :=
  pointwise_of_checked p_14_14_2_0_0 p_14_14_2_0_0_chTab p_14_14_2_0_0_chRun p_14_14_2_0_0_frame p_14_14_2_0_0_v0 p_14_14_2_0_0_rest 108727972278688299
    (by decide +kernel) (by decide +kernel) (by rw [p_14_14_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_14_14_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_14_14_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_14_14_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_14_14_2_0_0.history (i.val + 1) k :=
  history_step_of_fast p_14_14_2_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_14_14_2_0_0_valid : p_14_14_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_14_14_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_14_14_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_14_14_2_0_0 _ p_14_14_2_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_14_14_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_14_14_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_14_14_2_0_0
section Prof_p_12_12_12_0_0
def p_12_12_12_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 4946, 44730, 211338],
    ![273, 4946, 44730, 211338],
    ![(479528 / 1849 : ℚ), 4946, 44730, 211338]
  ]
  degreeRates := [269724362, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63931441, 59641845, 87949496, 112679472, 112679472, 124006899, 157801950, 186497715]
  heightRates := [1346110, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6298053, 6764740, 4521762, 3487341, 3487341, 3153610, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5184534840]
  lossCap := 168247380801256375
  prefixCap := 169989837509814817
  degCap := 259
  widCap := 4946

private def p_12_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_12_12_12_0_0_seedTab (i : ℕ) : Mass := p_12_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 0) i k = p_12_12_12_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_12_12_12_0_0_seedLimit_eq : p_12_12_12_0_0.seedLimit = (1082005519442 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0.history p_12_12_12_0_0_seedTab p_12_12_12_0_0_seedRun]
  decide +kernel

private def p_12_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_12_12_12_0_0_pointTab (i : ℕ) : Mass := p_12_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 2) i k = p_12_12_12_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_12_12_12_0_0.cutWeight 2) p_12_12_12_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_12_12_12_0_0_pointLimit_eq : p_12_12_12_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_12_12_12_0_0.cutWeight 2) (fun _ => p_12_12_12_0_0.initialMass) p_12_12_12_0_0_pointTab p_12_12_12_0_0_pointRun]
  decide +kernel

private def p_12_12_12_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2183418710390, 113931466734, 29399955458, 146725990],
  ![2183418710390, 113931466734, 29399955458, 227888807],
  ![2183418710390, 113931466734, 29399955458, 386305297],
  ![2183418710390, 113931466734, 29399955458, 675537243],
  ![2183418710390, 113931466734, 29399955458, 928642053],
  ![2183418710390, 149702401952, 29399955458, 1602582612],
  ![2183418710390, 149702401952, 29399955458, 1602582612],
  ![2183418710390, 149702401952, 29399955458, 1657087062],
  ![2183418710390, 158663020996, 29399955458, 2557327488],
  ![2183418710390, 330042516830, 29399955458, 2800824986],
  ![2183418710390, 330042516830, 32922163120, 3679614500],
  ![2183418710390, 330042516830, 32922163120, 3679614500],
  ![2183418710390, 330042516830, 32922163120, 3742951792],
  ![2917447378594, 433360830405, 41235779445, 4062244185],
  ![2917447378594, 444864477295, 41235779445, 4363257300],
  ![4412602113312, 562832917784, 96392647616, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 966200618700, 203867341956, 5184534840],
  ![21603402558900, 1414661468640, 305346773250, 5184534840],
  ![93621852930000, 1626599967175, 305346773250, 5184534840]
]
private def p_12_12_12_0_0_chTab (i : ℕ) : Mass := p_12_12_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_12_12_12_0_0.chargedWeight i k = p_12_12_12_0_0_chTab i k :=
  running_eq_table_fast 21 p_12_12_12_0_0.chargedWeight p_12_12_12_0_0_chTab (by decide) (by decide +kernel)

private def p_12_12_12_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 113931466734), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 35770935218), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 103318313575), (5631, 11503646890), (5263, 117968440489), (5263, 269944189756), (5263, 0), (4946, 133423511160), (4946, 448460849940), (4946, 211938498535)], [(795023, 29399955458), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 3522207662), (68451, 0), (68451, 0), (53222, 8313616325), (53222, 0), (49405, 55156868171), (49405, 48963871264), (49405, 0), (44730, 58510823076), (44730, 101479431294), (44730, 0)]⟩
private def p_12_12_12_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_12_12_12_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (41849976588771156725 / 807934273388544 : ℚ), 113931466734⟩,
  ⟨492817, 165641, (264337511767332898343 / 1036999407 : ℚ)⟩,
  ⟨557643, 165641, (316712658974018651687 / 1036999407 : ℚ)⟩,
  ⟨658239, 166479, (397310566218713024039 / 1036999407 : ℚ)⟩,
  ⟨663838, 166479, (401834190215415481895 / 1036999407 : ℚ)⟩,
  ⟨703303, 166479, (433719316314694370855 / 1036999407 : ℚ)⟩,
  ⟨726572, 166479, (452519138922172401191 / 1036999407 : ℚ)⟩,
  ⟨741801, 166847, (464525850158999553575 / 1036999407 : ℚ)⟩,
  ⟨745618, 166847, (467609735280523626023 / 1036999407 : ℚ)⟩,
  ⟨750293, 166847, (471386828008615069223 / 1036999407 : ℚ)⟩,
  ⟨795023, 166847, (507525728057284642343 / 1036999407 : ℚ)⟩
]
private theorem p_12_12_12_0_0_pointwise : p_12_12_12_0_0.Pointwise :=
  pointwise_of_checked p_12_12_12_0_0 p_12_12_12_0_0_chTab p_12_12_12_0_0_chRun p_12_12_12_0_0_frame p_12_12_12_0_0_v0 p_12_12_12_0_0_rest 108727972278688299
    (by decide +kernel) (by decide +kernel) (by rw [p_12_12_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_12_12_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_12_12_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_12_12_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_12_12_12_0_0.history (i.val + 1) k :=
  history_step_of_fast p_12_12_12_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_12_12_12_0_0_valid : p_12_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_12_12_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_12_12_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_12_12_12_0_0 _ p_12_12_12_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_12_12_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_12_12_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_12_12_12_0_0
section Prof_p_21_5_1_0_0
def p_21_5_1_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [264043706, 181854249, 153130074, 96891412, 68246670, 80755704, 80755704, 79809194, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 71360625, 91331304, 104773404, 104773404, 130199958, 149130765, 184161120]
  heightRates := [1375190, 2090723, 2516523, 4088591, 5887378, 4940417, 4940417, 5002422, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5621740, 4351114, 3761978, 3761978, 2986806, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 4998224970]
  lossCap := 159340962099009604
  prefixCap := 161018115324164246
  degCap := 259
  widCap := 4655

private def p_21_5_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_21_5_1_0_0_seedTab (i : ℕ) : Mass := p_21_5_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_21_5_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_21_5_1_0_0.cutWeight 0) i k = p_21_5_1_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_21_5_1_0_0.cutWeight 0) p_21_5_1_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_21_5_1_0_0_seedLimit_eq : p_21_5_1_0_0.seedLimit = (1085685047671 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_21_5_1_0_0.cutWeight 0) p_21_5_1_0_0.history p_21_5_1_0_0_seedTab p_21_5_1_0_0_seedRun]
  decide +kernel

private def p_21_5_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_21_5_1_0_0_pointTab (i : ℕ) : Mass := p_21_5_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_21_5_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_21_5_1_0_0.cutWeight 2) i k = p_21_5_1_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_21_5_1_0_0.cutWeight 2) p_21_5_1_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_21_5_1_0_0_pointLimit_eq : p_21_5_1_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_21_5_1_0_0.cutWeight 2) (fun _ => p_21_5_1_0_0.initialMass) p_21_5_1_0_0_pointTab p_21_5_1_0_0_pointRun]
  decide +kernel

private def p_21_5_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 374961927],
  ![2137433800070, 111996858742, 28780763954, 609200059],
  ![2137433800070, 111996858742, 28780763954, 877219322],
  ![2137433800070, 161257472104, 28780763954, 1472244266],
  ![2137433800070, 161257472104, 28780763954, 1472244266],
  ![2137433800070, 175575886034, 28780763954, 1472244266],
  ![2137433800070, 196017507909, 28780763954, 1959858158],
  ![2137433800070, 308827238135, 28780763954, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3626022300],
  ![7256089440192, 694572886352, 100099109184, 4768820944],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![15516189394776, 1101989403972, 214048730952, 4910309064],
  ![18403482054825, 1340159375595, 288568030275, 4998224970],
  ![92448882240000, 1633171606400, 288568030275, 4998224970]
]
private def p_21_5_1_0_0_chTab (i : ℕ) : Mass := p_21_5_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_21_5_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_21_5_1_0_0.chargedWeight i k = p_21_5_1_0_0_chTab i k :=
  running_eq_table_fast 21 p_21_5_1_0_0.chargedWeight p_21_5_1_0_0_chTab (by decide) (by decide +kernel)

private def p_21_5_1_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (40848, 0), (28158, 0), (16338, 49260613362), (16338, 0), (16338, 14318413930), (11689, 20441621875), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4934, 292481683766), (4934, 93320406372), (4934, 0), (4655, 314096111248), (4655, 238169971623), (4655, 293012230805)], [(764383, 28780763954), (596992, 0), (596992, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (109108, 0), (75517, 0), (75517, 11347278038), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (46345, 51036833949), (46345, 35058581976), (46345, 0), (43183, 78891039792), (43183, 74519299323), (43183, 0)]⟩
private def p_21_5_1_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_21_5_1_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨436847, 157775, (225472641480250377767 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨620493, 158457, (373295527876511942183 / 1036999407 : ℚ)⟩,
  ⟨623129, 158457, (375425242621164144167 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 161048, (426443060248557143591 / 1036999407 : ℚ)⟩,
  ⟨697792, 161048, (433654681572823287335 / 1036999407 : ℚ)⟩,
  ⟨718038, 161048, (450012118871847749159 / 1036999407 : ℚ)⟩,
  ⟨721200, 161048, (452566807044302325287 / 1036999407 : ℚ)⟩,
  ⟨764383, 161048, (487455832772039820839 / 1036999407 : ℚ)⟩
]
private theorem p_21_5_1_0_0_pointwise : p_21_5_1_0_0.Pointwise :=
  pointwise_of_checked p_21_5_1_0_0 p_21_5_1_0_0_chTab p_21_5_1_0_0_chRun p_21_5_1_0_0_frame p_21_5_1_0_0_v0 p_21_5_1_0_0_rest 100703307299537371
    (by decide +kernel) (by decide +kernel) (by rw [p_21_5_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_21_5_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_21_5_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_21_5_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_21_5_1_0_0.history (i.val + 1) k :=
  history_step_of_fast p_21_5_1_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_21_5_1_0_0_valid : p_21_5_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_21_5_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_21_5_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_21_5_1_0_0 _ p_21_5_1_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_21_5_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_21_5_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_21_5_1_0_0
section Prof_p_29_1_1_0_0
def p_29_1_1_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [264043706, 181854249, 160127374, 110930016, 73868263, 92128262, 92128262, 83105089, 54126560, 41686630, 67995016, 67995016, 66575496, 71622354, 66917436, 89018448, 104773404, 104773404, 126730674, 149130765, 184161120]
  heightRates := [1375190, 2090723, 2400106, 3548112, 5422306, 4310898, 4310898, 4800818, 7473837, 9761160, 5910199, 5910199, 6038926, 5600924, 6007918, 4467822, 3761978, 3761978, 3077419, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5059276836]
  lossCap := 159337931264944616
  prefixCap := 161015084490099258
  degCap := 259
  widCap := 4655

private def p_29_1_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_29_1_1_0_0_seedTab (i : ℕ) : Mass := p_29_1_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_1_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_1_1_0_0.cutWeight 0) i k = p_29_1_1_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_29_1_1_0_0.cutWeight 0) p_29_1_1_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_29_1_1_0_0_seedLimit_eq : p_29_1_1_0_0.seedLimit = (1093846324734 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_1_1_0_0.cutWeight 0) p_29_1_1_0_0.history p_29_1_1_0_0_seedTab p_29_1_1_0_0_seedRun]
  decide +kernel

private def p_29_1_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_29_1_1_0_0_pointTab (i : ℕ) : Mass := p_29_1_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_1_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_1_1_0_0.cutWeight 2) i k = p_29_1_1_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_29_1_1_0_0.cutWeight 2) p_29_1_1_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_29_1_1_0_0_pointLimit_eq : p_29_1_1_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_1_1_0_0.cutWeight 2) (fun _ => p_29_1_1_0_0.initialMass) p_29_1_1_0_0_pointTab p_29_1_1_0_0_pointRun]
  decide +kernel

private def p_29_1_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 357615794],
  ![2137433800070, 111996858742, 28780763954, 528668688],
  ![2137433800070, 111996858742, 28780763954, 807923594],
  ![2137433800070, 177732275084, 28780763954, 1284647604],
  ![2137433800070, 177732275084, 28780763954, 1284647604],
  ![2137433800070, 177732275084, 28780763954, 1315424132],
  ![2137433800070, 184306628528, 28780763954, 2047831338],
  ![2137433800070, 318638267050, 28780763954, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3109770988326, 406700353338, 46196418330, 3612595980],
  ![3109770988326, 406700353338, 46196418330, 3875107110],
  ![6318173365248, 657158605632, 97564219008, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![13492254476736, 1053801098436, 208345228056, 5059276836],
  ![18403482054825, 1340159375595, 288568030275, 5059276836],
  ![92448882240000, 1633171606400, 288568030275, 5059276836]
]
private def p_29_1_1_0_0_chTab (i : ℕ) : Mass := p_29_1_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_1_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_1_1_0_0.chargedWeight i k = p_29_1_1_0_0_chTab i k :=
  running_eq_table_fast 21 p_29_1_1_0_0.chargedWeight p_29_1_1_0_0_chTab (by decide) (by decide +kernel)

private def p_29_1_1_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (45666, 0), (31443, 0), (18219, 65735416342), (18219, 0), (18219, 0), (10936, 6574353444), (7704, 134331638522), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 65231750090), (6977, 0), (4934, 250458252294), (4934, 130734687092), (4934, 0), (4655, 265907805712), (4655, 286358277159), (4655, 293012230805)], [(764383, 28780763954), (596992, 0), (596992, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (109108, 0), (70870, 0), (70870, 8480504814), (70870, 0), (70870, 0), (61642, 8935149562), (61642, 0), (46345, 51367800678), (46345, 37593472152), (46345, 0), (43183, 73187536896), (43183, 80222802219), (43183, 0)]⟩
private def p_29_1_1_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_29_1_1_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨398113, 158278, (193771724395304076839 / 1036999407 : ℚ)⟩,
  ⟨527003, 158278, (297906372892353512999 / 1036999407 : ℚ)⟩,
  ⟨603935, 159005, (592215822398562617 / 1708401 : ℚ)⟩,
  ⟨607731, 159005, (362541922697710421543 / 1036999407 : ℚ)⟩,
  ⟨655275, 159005, (400954349791695357479 / 1036999407 : ℚ)⟩,
  ⟨693513, 161048, (430197530816993707559 / 1036999407 : ℚ)⟩,
  ⟨702741, 161048, (437653148291823191591 / 1036999407 : ℚ)⟩,
  ⟨718038, 161048, (450012118871847749159 / 1036999407 : ℚ)⟩,
  ⟨721200, 161048, (452566807044302325287 / 1036999407 : ℚ)⟩,
  ⟨764383, 161048, (487455832772039820839 / 1036999407 : ℚ)⟩
]
private theorem p_29_1_1_0_0_pointwise : p_29_1_1_0_0.Pointwise :=
  pointwise_of_checked p_29_1_1_0_0 p_29_1_1_0_0_chTab p_29_1_1_0_0_chRun p_29_1_1_0_0_frame p_29_1_1_0_0_v0 p_29_1_1_0_0_rest 100703307299537371
    (by decide +kernel) (by decide +kernel) (by rw [p_29_1_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_1_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_1_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_1_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_1_1_0_0.history (i.val + 1) k :=
  history_step_of_fast p_29_1_1_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_29_1_1_0_0_valid : p_29_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_1_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_1_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_29_1_1_0_0 _ p_29_1_1_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_29_1_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_1_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_1_1_0_0
section Prof_p_26_10_2_0_0
def p_26_10_2_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 46260, 392432, 2305594],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4934, 46345, 239725],
    ![273, 4934, 46345, 239725],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [226085939, 144982762, 138323767, 119026048, 77665318, 99810478, 99810478, 83133156, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 62966397, 85586292, 104773404, 104773404, 121582440, 149130765, 184161120]
  heightRates := [1645918, 2662479, 2808574, 3292939, 5150584, 3965309, 3965309, 4799150, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6397035, 4653386, 3761978, 3761978, 3221429, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5296029276]
  lossCap := 153917800046982680
  prefixCap := 155660256755541122
  degCap := 259
  widCap := 4655

private def p_26_10_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_26_10_2_0_0_seedTab (i : ℕ) : Mass := p_26_10_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_26_10_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_26_10_2_0_0.cutWeight 0) i k = p_26_10_2_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_26_10_2_0_0.cutWeight 0) p_26_10_2_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_26_10_2_0_0_seedLimit_eq : p_26_10_2_0_0.seedLimit = (1043492361663 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_26_10_2_0_0.cutWeight 0) p_26_10_2_0_0.history p_26_10_2_0_0_seedTab p_26_10_2_0_0_seedRun]
  decide +kernel

private def p_26_10_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_26_10_2_0_0_pointTab (i : ℕ) : Mass := p_26_10_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_26_10_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_26_10_2_0_0.cutWeight 2) i k = p_26_10_2_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_26_10_2_0_0.cutWeight 2) p_26_10_2_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_26_10_2_0_0_pointLimit_eq : p_26_10_2_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_26_10_2_0_0.cutWeight 2) (fun _ => p_26_10_2_0_0.initialMass) p_26_10_2_0_0_pointTab p_26_10_2_0_0_pointRun]
  decide +kernel

private def p_26_10_2_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1149420913876, 94732675810, 24643367351, 179405062],
  ![1149420913876, 94732675810, 24643367351, 290210211],
  ![1467891815404, 101871269895, 24643367351, 418477526],
  ![1467891815404, 101871269895, 24643367351, 490647911],
  ![1467891815404, 101871269895, 24643367351, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1314967100],
  ![2118377585072, 188162236292, 29743522444, 2320875352],
  ![2118377585072, 326998453920, 29743522444, 2767347940],
  ![2118377585072, 326998453920, 34352005816, 3521327440],
  ![2118377585072, 326998453920, 34352005816, 3521327440],
  ![2118377585072, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4126087575],
  ![4998581797968, 598715991384, 93802576032, 5100111056],
  ![8619707947080, 787893292724, 135157691160, 5100111056],
  ![8619707947080, 787893292724, 135157691160, 5100111056],
  ![10651351238640, 978883890174, 199881531360, 5296029276],
  ![18403482054825, 1340159375595, 288568030275, 5296029276],
  ![92448882240000, 1633171606400, 288568030275, 5296029276]
]
private def p_26_10_2_0_0_chTab (i : ℕ) : Mass := p_26_10_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_26_10_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_26_10_2_0_0.chargedWeight i k = p_26_10_2_0_0_chTab i k :=
  running_eq_table_fast 21 p_26_10_2_0_0.chargedWeight p_26_10_2_0_0_chTab (by decide) (by decide +kernel)

private def p_26_10_2_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 94732675810), (95785, 0), (46260, 7138594085), (46260, 0), (33662, 0), (19490, 86290966397), (19490, 0), (19490, 0), (9818, 0), (6958, 138836217628), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4934, 186332927532), (4934, 189177301340), (4934, 0), (4655, 190990597450), (4655, 361275485421), (4655, 293012230805)], [(795023, 24643367351), (596992, 0), (469243, 0), (392432, 0), (237380, 0), (171633, 5100155093), (171633, 0), (167053, 0), (99108, 0), (68451, 0), (68451, 4608483372), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (46345, 50154577857), (46345, 41355115128), (46345, 0), (43183, 64723840200), (43183, 88686498915), (43183, 0)]⟩
private def p_26_10_2_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_26_10_2_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (61759111392076138793 / 807934273388544 : ℚ), 94732675810⟩,
  ⟨325780, 152620, (139902706717122905639 / 1036999407 : ℚ)⟩,
  ⟨402591, (130143747540332065259 / 807934273388544 : ℚ), 188162236292⟩,
  ⟨557643, 165152, (317107738833705649703 / 1036999407 : ℚ)⟩,
  ⟨623390, 165946, (369585493693111748135 / 1036999407 : ℚ)⟩,
  ⟨627970, 165946, (373285832665231279655 / 1036999407 : ℚ)⟩,
  ⟨695915, (134613395130984088595 / 807934273388544 : ℚ), 412383063852⟩,
  ⟨726572, 167176, (451956008733620586023 / 1036999407 : ℚ)⟩,
  ⟨736629, 167176, (460081403721089173031 / 1036999407 : ℚ)⟩,
  ⟨748678, 167176, (469816203781147739687 / 1036999407 : ℚ)⟩,
  ⟨751840, 167176, (472370891953602315815 / 1036999407 : ℚ)⟩,
  ⟨795023, 167176, (507259917681339811367 / 1036999407 : ℚ)⟩
]
private theorem p_26_10_2_0_0_pointwise : p_26_10_2_0_0.Pointwise :=
  pointwise_of_checked p_26_10_2_0_0 p_26_10_2_0_0_chTab p_26_10_2_0_0_chRun p_26_10_2_0_0_frame p_26_10_2_0_0_v0 p_26_10_2_0_0_rest 107338832132652338
    (by decide +kernel) (by decide +kernel) (by rw [p_26_10_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_26_10_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_26_10_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_26_10_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_26_10_2_0_0.history (i.val + 1) k :=
  history_step_of_fast p_26_10_2_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, none, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_26_10_2_0_0_valid : p_26_10_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_26_10_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_10_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_26_10_2_0_0 _ p_26_10_2_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_26_10_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_26_10_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_26_10_2_0_0
section Prof_p_19_17_1_0_0
def p_19_17_1_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [250942034, 170784317, 158794835, 120412429, 77665318, 99810478, 99810478, 89888280, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 69428058, 86441568, 95116842, 95116842, 122733192, 134496756, 180024055]
  heightRates := [1442261, 2224300, 2422276, 3254158, 5150584, 3965309, 3965309, 4423930, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5780246, 4602566, 4163538, 4163538, 3189240, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 152306588587627130
  prefixCap := 153983741812781772
  degCap := 259
  widCap := 4198

private def p_19_17_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_19_17_1_0_0_seedTab (i : ℕ) : Mass := p_19_17_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_17_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_17_1_0_0.cutWeight 0) i k = p_19_17_1_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_19_17_1_0_0.cutWeight 0) p_19_17_1_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_19_17_1_0_0_seedLimit_eq : p_19_17_1_0_0.seedLimit = (1080882032229 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_17_1_0_0.cutWeight 0) p_19_17_1_0_0.history p_19_17_1_0_0_seedTab p_19_17_1_0_0_seedRun]
  decide +kernel

private def p_19_17_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_19_17_1_0_0_pointTab (i : ℕ) : Mass := p_19_17_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_17_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_17_1_0_0.cutWeight 2) i k = p_19_17_1_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_19_17_1_0_0.cutWeight 2) p_19_17_1_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_19_17_1_0_0_pointLimit_eq : p_19_17_1_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_17_1_0_0.cutWeight 2) (fun _ => p_19_17_1_0_0.initialMass) p_19_17_1_0_0_pointTab p_19_17_1_0_0_pointRun]
  decide +kernel

private def p_19_17_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1804524166494, 106231155839, 27352681706, 157206449],
  ![1804524166494, 106231155839, 27352681706, 242448700],
  ![1804524166494, 108437301947, 27352681706, 360919124],
  ![1804524166494, 108437301947, 27352681706, 484869542],
  ![1804524166494, 108437301947, 27352681706, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1212156820],
  ![2118377585072, 196017507909, 29743522444, 1959858158],
  ![2118377585072, 308827238135, 29743522444, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3728258670],
  ![6867609694464, 695871453328, 94739958528, 5044412336],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![14626359957024, 1083329299440, 201773367648, 5370964020],
  ![14626359957024, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_19_17_1_0_0_chTab (i : ℕ) : Mass := p_19_17_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_17_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_17_1_0_0.chargedWeight i k = p_19_17_1_0_0_chTab i k :=
  running_eq_table_fast 21 p_19_17_1_0_0.chargedWeight p_19_17_1_0_0_chTab (by decide) (by decide +kernel)

private def p_19_17_1_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 106231155839), (116329, 0), (56327, 2206146108), (48921, 0), (33662, 0), (19490, 79724934345), (19490, 0), (19490, 0), (11689, 7855271617), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4416, 293780250742), (4416, 22018947500), (4416, 0), (4198, 365438898612), (4198, 133363702620), (4198, 428114170415)], [(764383, 27352681706), (596992, 0), (571432, 0), (392432, 0), (237380, 0), (171633, 2390840738), (171633, 0), (167053, 0), (109108, 0), (75517, 0), (75517, 10384519548), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (43689, 45677683293), (43689, 27960767652), (43689, 0), (40234, 79072641468), (40234, 58477855212), (40234, 0)]⟩
private def p_19_17_1_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_19_17_1_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (12540044141988403915 / 403967136694272 : ℚ), 106231155839⟩,
  ⟨192951, (22865444155893996235 / 403967136694272 : ℚ), 106231155839⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨592750, 157775, (351432018504344552999 / 1036999407 : ℚ)⟩,
  ⟨597330, 157775, (355132357476464084519 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 161566, (426024550294941877799 / 1036999407 : ℚ)⟩,
  ⟨697792, 161566, (433236171619208021543 / 1036999407 : ℚ)⟩,
  ⟨720694, 161566, (451739482348352456231 / 1036999407 : ℚ)⟩,
  ⟨724149, 161566, (454530895262909875751 / 1036999407 : ℚ)⟩,
  ⟨764383, 161566, (487037322818424555047 / 1036999407 : ℚ)⟩
]
private theorem p_19_17_1_0_0_pointwise : p_19_17_1_0_0.Pointwise :=
  pointwise_of_checked p_19_17_1_0_0 p_19_17_1_0_0_chTab p_19_17_1_0_0_chRun p_19_17_1_0_0_frame p_19_17_1_0_0_v0 p_19_17_1_0_0_rest 98518752266003526
    (by decide +kernel) (by decide +kernel) (by rw [p_19_17_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_17_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_17_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_17_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_17_1_0_0.history (i.val + 1) k :=
  history_step_of_fast p_19_17_1_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_19_17_1_0_0_valid : p_19_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_17_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_19_17_1_0_0 _ p_19_17_1_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_19_17_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_17_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_17_1_0_0
section Prof_p_21_20_4_0_0
def p_21_20_4_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [267128762, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 75875638, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 69428058, 86441568, 95116842, 95116842, 122733192, 134496756, 180024055]
  heightRates := [1359397, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 5274267, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5780246, 4602566, 4163538, 4163538, 3189240, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 160595180392702293
  prefixCap := 162307798695005735
  degCap := 259
  widCap := 4198

private def p_21_20_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_21_20_4_0_0_seedTab (i : ℕ) : Mass := p_21_20_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_21_20_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_21_20_4_0_0.cutWeight 0) i k = p_21_20_4_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_21_20_4_0_0.cutWeight 0) p_21_20_4_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_21_20_4_0_0_seedLimit_eq : p_21_20_4_0_0.seedLimit = (1077128789656 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_21_20_4_0_0.cutWeight 0) p_21_20_4_0_0.history p_21_20_4_0_0_seedTab p_21_20_4_0_0_seedRun]
  decide +kernel

private def p_21_20_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_21_20_4_0_0_pointTab (i : ℕ) : Mass := p_21_20_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_21_20_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_21_20_4_0_0.cutWeight 2) i k = p_21_20_4_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_21_20_4_0_0.cutWeight 2) p_21_20_4_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_21_20_4_0_0_pointLimit_eq : p_21_20_4_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_21_20_4_0_0.cutWeight 2) (fun _ => p_21_20_4_0_0.initialMass) p_21_20_4_0_0_pointTab p_21_20_4_0_0_pointRun]
  decide +kernel

private def p_21_20_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2162407328390, 113047505799, 29117035058, 148174273],
  ![2162407328390, 113047505799, 29117035058, 227888807],
  ![2162407328390, 113047505799, 29117035058, 386305297],
  ![2162407328390, 113047505799, 29117035058, 675537243],
  ![2162407328390, 113047505799, 29117035058, 928642053],
  ![2162407328390, 149702401952, 29117035058, 1602582612],
  ![2162407328390, 149702401952, 29117035058, 1602582612],
  ![2162407328390, 177218725444, 29117035058, 1602582612],
  ![2162407328390, 196017507909, 29117035058, 1959858158],
  ![2162407328390, 308827238135, 29117035058, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3728258670],
  ![6867609694464, 695871453328, 94739958528, 5044412336],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![14626359957024, 1083329299440, 201773367648, 5370964020],
  ![14626359957024, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_21_20_4_0_0_chTab (i : ℕ) : Mass := p_21_20_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_21_20_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_21_20_4_0_0.chargedWeight i k = p_21_20_4_0_0_chTab i k :=
  running_eq_table_fast 21 p_21_20_4_0_0.chargedWeight p_21_20_4_0_0_chTab (by decide) (by decide +kernel)

private def p_21_20_4_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 113047505799), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 36654896153), (15108, 0), (15108, 27516323492), (11689, 18798782465), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4416, 293780250742), (4416, 22018947500), (4416, 0), (4198, 365438898612), (4198, 133363702620), (4198, 428114170415)], [(781023, 29117035058), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (109108, 0), (75517, 0), (75517, 11011006934), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (43689, 45677683293), (43689, 27960767652), (43689, 0), (40234, 79072641468), (40234, 58477855212), (40234, 0)]⟩
private def p_21_20_4_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_21_20_4_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (15727781863368853135 / 403967136694272 : ℚ), 113047505799⟩,
  ⟨478817, 161103, (256692837672530495015 / 1036999407 : ℚ)⟩,
  ⟨543643, 161103, (309067984879216248359 / 1036999407 : ℚ)⟩,
  ⟨644239, 161785, (389791929870559233575 / 1036999407 : ℚ)⟩,
  ⟨649838, 161785, (394315553867261691431 / 1036999407 : ℚ)⟩,
  ⟨671915, 161785, (412152318820860577319 / 1036999407 : ℚ)⟩,
  ⟨705506, 164894, (436779771342290175527 / 1036999407 : ℚ)⟩,
  ⟨714432, 164894, (443991392666556319271 / 1036999407 : ℚ)⟩,
  ⟨737334, 164894, (462494703395700753959 / 1036999407 : ℚ)⟩,
  ⟨740789, 164894, (465286116310258173479 / 1036999407 : ℚ)⟩,
  ⟨781023, 164894, (497792543865772852775 / 1036999407 : ℚ)⟩
]
private theorem p_21_20_4_0_0_pointwise : p_21_20_4_0_0.Pointwise :=
  pointwise_of_checked p_21_20_4_0_0 p_21_20_4_0_0_chTab p_21_20_4_0_0_chRun p_21_20_4_0_0_frame p_21_20_4_0_0_v0 p_21_20_4_0_0_rest 102110926590446804
    (by decide +kernel) (by decide +kernel) (by rw [p_21_20_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_21_20_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_21_20_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_21_20_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_21_20_4_0_0.history (i.val + 1) k :=
  history_step_of_fast p_21_20_4_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_21_20_4_0_0_valid : p_21_20_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_21_20_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_21_20_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_21_20_4_0_0 _ p_21_20_4_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_21_20_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_21_20_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_21_20_4_0_0
section Prof_p_25_24_0_0_0
def p_25_24_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [267128762, 181854249, 164853474, 120412429, 77665318, 99810478, 99810478, 83133156, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1359397, 2090723, 2321476, 3254158, 5150584, 3965309, 3965309, 4799150, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 160656214056542020
  prefixCap := 162368832358845462
  degCap := 259
  widCap := 4198

private def p_25_24_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_25_24_0_0_0_seedTab (i : ℕ) : Mass := p_25_24_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_25_24_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_25_24_0_0_0.cutWeight 0) i k = p_25_24_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_25_24_0_0_0.cutWeight 0) p_25_24_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_25_24_0_0_0_seedLimit_eq : p_25_24_0_0_0.seedLimit = (1097946077988 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_25_24_0_0_0.cutWeight 0) p_25_24_0_0_0.history p_25_24_0_0_0_seedTab p_25_24_0_0_0_seedRun]
  decide +kernel

private def p_25_24_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def p_25_24_0_0_0_pointTab (i : ℕ) : Mass := p_25_24_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_25_24_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_25_24_0_0_0.cutWeight 2) i k = p_25_24_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_25_24_0_0_0.cutWeight 2) p_25_24_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_25_24_0_0_0_pointLimit_eq : p_25_24_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_25_24_0_0_0.cutWeight 2) (fun _ => p_25_24_0_0_0.initialMass) p_25_24_0_0_0_pointTab p_25_24_0_0_0_pointRun]
  decide +kernel

private def p_25_24_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2162407328390, 113047505799, 29117035058, 148174273],
  ![2162407328390, 113047505799, 29117035058, 227888807],
  ![2162407328390, 113047505799, 29117035058, 345899924],
  ![2162407328390, 113047505799, 29117035058, 484869542],
  ![2162407328390, 113047505799, 29117035058, 767437016],
  ![2162407328390, 188162236292, 29743522444, 1181662082],
  ![2162407328390, 188162236292, 29743522444, 1181662082],
  ![2162407328390, 188162236292, 29743522444, 1314967100],
  ![2162407328390, 188162236292, 29743522444, 2320875352],
  ![2162407328390, 326998453920, 29743522444, 2767347940],
  ![2162407328390, 326998453920, 34352005816, 3521327440],
  ![2162407328390, 326998453920, 34352005816, 3521327440],
  ![2162407328390, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def p_25_24_0_0_0_chTab (i : ℕ) : Mass := p_25_24_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_25_24_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_25_24_0_0_0.chargedWeight i k = p_25_24_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_25_24_0_0_0.chargedWeight p_25_24_0_0_0_chTab (by decide) (by decide +kernel)

private def p_25_24_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 113047505799), (125143, 0), (60646, 0), (48921, 0), (33662, 0), (19490, 75114730493), (19490, 0), (19490, 0), (9818, 0), (6958, 138836217628), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(781023, 29117035058), (596992, 0), (596992, 0), (392432, 0), (237380, 0), (171633, 626487386), (171633, 0), (167053, 0), (99108, 0), (68451, 0), (68451, 4608483372), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def p_25_24_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_25_24_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (15727781863368853135 / 403967136694272 : ℚ), 113047505799⟩,
  ⟨388591, 149820, (192912082328418666023 / 1036999407 : ℚ)⟩,
  ⟨543643, 162352, (308058874971753956903 / 1036999407 : ℚ)⟩,
  ⟨609390, 163146, (360536629831160055335 / 1036999407 : ℚ)⟩,
  ⟨613970, 163146, (364236968803279586855 / 1036999407 : ℚ)⟩,
  ⟨681915, 163146, (419132063008664208935 / 1036999407 : ℚ)⟩,
  ⟨712572, 164894, (442488634918053627431 / 1036999407 : ℚ)⟩,
  ⟨722629, 164894, (450614029905522214439 / 1036999407 : ℚ)⟩,
  ⟨737334, 164894, (462494703395700753959 / 1036999407 : ℚ)⟩,
  ⟨740789, 164894, (465286116310258173479 / 1036999407 : ℚ)⟩,
  ⟨781023, 164894, (497792543865772852775 / 1036999407 : ℚ)⟩
]
private theorem p_25_24_0_0_0_pointwise : p_25_24_0_0_0.Pointwise :=
  pointwise_of_checked p_25_24_0_0_0 p_25_24_0_0_0_chTab p_25_24_0_0_0_chRun p_25_24_0_0_0_frame p_25_24_0_0_0_v0 p_25_24_0_0_0_rest 102110926590446804
    (by decide +kernel) (by decide +kernel) (by rw [p_25_24_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_25_24_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_25_24_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_25_24_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_25_24_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_25_24_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_25_24_0_0_0_valid : p_25_24_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_25_24_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_25_24_0_0_0 _ p_25_24_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_25_24_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_25_24_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_25_24_0_0_0
section Prof_p_31_31_3_0_0
def p_31_31_3_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [220405283, 144982762, 126600367, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1692654, 2662479, 3081064, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 142293318537863520
  prefixCap := 143970471763018162
  degCap := 259
  widCap := 4198

private def p_31_31_3_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_31_31_3_0_0_seedTab (i : ℕ) : Mass := p_31_31_3_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_31_3_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_31_3_0_0.cutWeight 0) i k = p_31_31_3_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_31_31_3_0_0.cutWeight 0) p_31_31_3_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_31_31_3_0_0_seedLimit_eq : p_31_31_3_0_0.seedLimit = (987780063841 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_31_31_3_0_0.cutWeight 0) p_31_31_3_0_0.history p_31_31_3_0_0_seedTab p_31_31_3_0_0_seedRun]
  decide +kernel

private def p_31_31_3_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def p_31_31_3_0_0_pointTab (i : ℕ) : Mass := p_31_31_3_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_31_3_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_31_3_0_0.cutWeight 2) i k = p_31_31_3_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_31_31_3_0_0.cutWeight 2) p_31_31_3_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_31_31_3_0_0_pointLimit_eq : p_31_31_3_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_31_31_3_0_0.cutWeight 2) (fun _ => p_31_31_3_0_0.initialMass) p_31_31_3_0_0_pointTab p_31_31_3_0_0_pointRun]
  decide +kernel

private def p_31_31_3_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1120540458772, 92800271042, 24024175847, 184499286],
  ![1120540458772, 92800271042, 24024175847, 290210211],
  ![1120540458772, 92800271042, 24024175847, 459078536],
  ![1120540458772, 92800271042, 24024175847, 609200059],
  ![1120540458772, 92800271042, 24024175847, 877219322],
  ![1260435028032, 161257472104, 24065199792, 1472244266],
  ![1260435028032, 161257472104, 24065199792, 1472244266],
  ![1260435028032, 161257472104, 24065199792, 1503454166],
  ![1260435028032, 169397855993, 24065199792, 2320875352],
  ![1260435028032, 326998453920, 24065199792, 2767347940],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def p_31_31_3_0_0_chTab (i : ℕ) : Mass := p_31_31_3_0_0_chTabList.getD i (fun _ => 0)
private theorem p_31_31_3_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_31_31_3_0_0.chargedWeight i k = p_31_31_3_0_0_chTab i k :=
  running_eq_table_fast 21 p_31_31_3_0_0.chargedWeight p_31_31_3_0_0_chTab (by decide) (by decide +kernel)

private def p_31_31_3_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 92800271042), (95785, 0), (46260, 0), (40848, 0), (28158, 0), (16338, 68457201062), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(764383, 24024175847), (596992, 0), (469243, 0), (327536, 0), (237380, 0), (143890, 41023945), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 10286806024), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def p_31_31_3_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_31_31_3_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (39007907853951123209 / 807934273388544 : ℚ), 92800271042⟩,
  ⟨295140, 149644, (117552012978102224423 / 1036999407 : ℚ)⟩,
  ⟨436847, 159024, (224463531572788086311 / 1036999407 : ℚ)⟩,
  ⟨527003, 159024, (297303653924405659175 / 1036999407 : ℚ)⟩,
  ⟨620493, 159818, (372195929330430133799 / 1036999407 : ℚ)⟩,
  ⟨623129, 159818, (374325644075082335783 / 1036999407 : ℚ)⟩,
  ⟨665275, 159818, (408376841961315911207 / 1036999407 : ℚ)⟩,
  ⟨695932, 161566, (431733413870705329703 / 1036999407 : ℚ)⟩,
  ⟨705989, 161566, (439858808858173916711 / 1036999407 : ℚ)⟩,
  ⟨720694, 161566, (451739482348352456231 / 1036999407 : ℚ)⟩,
  ⟨724149, 161566, (454530895262909875751 / 1036999407 : ℚ)⟩,
  ⟨764383, 161566, (487037322818424555047 / 1036999407 : ℚ)⟩
]
private theorem p_31_31_3_0_0_pointwise : p_31_31_3_0_0.Pointwise :=
  pointwise_of_checked p_31_31_3_0_0 p_31_31_3_0_0_chTab p_31_31_3_0_0_chRun p_31_31_3_0_0_frame p_31_31_3_0_0_v0 p_31_31_3_0_0_rest 98518752266003526
    (by decide +kernel) (by decide +kernel) (by rw [p_31_31_3_0_0_seedLimit_eq]; decide +kernel)

private theorem p_31_31_3_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_31_31_3_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_31_31_3_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_31_31_3_0_0.history (i.val + 1) k :=
  history_step_of_fast p_31_31_3_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_31_31_3_0_0_valid : p_31_31_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_31_31_3_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_3_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_31_31_3_0_0 _ p_31_31_3_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_31_31_3_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_31_31_3_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_31_31_3_0_0
section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [254027090, 170784317, 158794835, 120412429, 77665318, 99810478, 99810478, 89888280, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 68162430, 82527148, 87954612, 87954612, 118111686, 125229006, 177461700]
  heightRates := [1426468, 2224300, 2422276, 3254158, 5150584, 3965309, 3965309, 4423930, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5895018, 4835159, 4521504, 4521504, 3318516, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 154669894431291811
  prefixCap := 156382512733595253
  degCap := 259
  widCap := 3899

private def p_19_16_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := p_19_16_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = (1078933088232 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]
  decide +kernel

private def p_19_16_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := p_19_16_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]
  decide +kernel

private def p_19_16_16_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1826708804190, 107296079768, 27688952810, 155485012],
  ![1826708804190, 107296079768, 27688952810, 242448700],
  ![1826708804190, 108437301947, 27688952810, 360919124],
  ![1826708804190, 108437301947, 27688952810, 484869542],
  ![1826708804190, 108437301947, 27688952810, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1212156820],
  ![2118377585072, 196017507909, 29743522444, 1959858158],
  ![2118377585072, 308827238135, 29743522444, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3802286610],
  ![6556616854304, 699397417592, 90449754208, 5299334264],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![14075605843992, 1072254149532, 194175611784, 5832740160],
  ![14075605843992, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_19_16_16_0_0_chTab (i : ℕ) : Mass := p_19_16_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_16_16_0_0.chargedWeight i k = p_19_16_16_0_0_chTab i k :=
  running_eq_table_fast 21 p_19_16_16_0_0.chargedWeight p_19_16_16_0_0_chTab (by decide) (by decide +kernel)

private def p_19_16_16_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 107296079768), (116329, 0), (56327, 1141222179), (48921, 0), (33662, 0), (19490, 79724934345), (19490, 0), (19490, 0), (11689, 7855271617), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4077, 297306215006), (4077, 0), (4077, 0), (3899, 372856731940), (3899, 60759763062), (3899, 518999755906)], [(781023, 27688952810), (596992, 0), (571432, 0), (392432, 0), (237380, 0), (171633, 2054569634), (171633, 0), (167053, 0), (109108, 0), (75517, 0), (75517, 10384519548), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (41299, 41387478973), (41299, 23011695272), (41299, 0), (38465, 80714162304), (38465, 48142514826), (38465, 0)]⟩
private def p_19_16_16_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_19_16_16_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (37419789110289069887 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨209591, (58070589138100254527 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨388591, 149820, (192912082328418666023 / 1036999407 : ℚ)⟩,
  ⟨543643, 161103, (309067984879216248359 / 1036999407 : ℚ)⟩,
  ⟨609390, 161103, (362187239551692850727 / 1036999407 : ℚ)⟩,
  ⟨613970, 161103, (365887578523812382247 / 1036999407 : ℚ)⟩,
  ⟨671915, 161785, (412152318820860577319 / 1036999407 : ℚ)⟩,
  ⟨705506, 165233, (11797456260097607003 / 28027011 : ℚ)⟩,
  ⟨714432, 165233, (443717502947877602855 / 1036999407 : ℚ)⟩,
  ⟨739724, 165233, (464151776590420657703 / 1036999407 : ℚ)⟩,
  ⟨742558, 165233, (466441462321203791399 / 1036999407 : ℚ)⟩,
  ⟨781023, 165233, (13446450112083625307 / 28027011 : ℚ)⟩
]
private theorem p_19_16_16_0_0_pointwise : p_19_16_16_0_0.Pointwise :=
  pointwise_of_checked p_19_16_16_0_0 p_19_16_16_0_0_chTab p_19_16_16_0_0_chRun p_19_16_16_0_0_frame p_19_16_16_0_0_v0 p_19_16_16_0_0_rest 100844833503445260
    (by decide +kernel) (by decide +kernel) (by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_16_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_16_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_16_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_16_16_0_0.history (i.val + 1) k :=
  history_step_of_fast p_19_16_16_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_16_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_19_16_16_0_0 _ p_19_16_16_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_19_16_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_16_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_16_16_0_0
section Prof_p_31_31_23_0_0
def p_31_31_23_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [220405283, 144982762, 122024567, 87710811, 64570594, 74427944, 74427944, 69120514, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 59768202, 76782136, 87954612, 87954612, 109494168, 125229006, 177461700]
  heightRates := [1692654, 2662479, 3209062, 4533807, 6232497, 5377794, 5377794, 5808135, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6750186, 5211620, 4521504, 4521504, 3597990, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 140552718379328674
  prefixCap := 142229871604483316
  degCap := 259
  widCap := 3899

private def p_31_31_23_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![14601, 1042, 298, 0],
  ![14601, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_31_31_23_0_0_seedTab (i : ℕ) : Mass := p_31_31_23_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 0) i k = p_31_31_23_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_31_31_23_0_0_seedLimit_eq : p_31_31_23_0_0.seedLimit = (969250281594 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0.history p_31_31_23_0_0_seedTab p_31_31_23_0_0_seedRun]
  decide +kernel

private def p_31_31_23_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 14601, 1340],
  ![0, 0, 14601, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def p_31_31_23_0_0_pointTab (i : ℕ) : Mass := p_31_31_23_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 2) i k = p_31_31_23_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_31_31_23_0_0.cutWeight 2) p_31_31_23_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_31_31_23_0_0_pointLimit_eq : p_31_31_23_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_31_31_23_0_0.cutWeight 2) (fun _ => p_31_31_23_0_0.initialMass) p_31_31_23_0_0_pointTab p_31_31_23_0_0_pointRun]
  decide +kernel

private def p_31_31_23_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1120540458772, 92800271042, 24024175847, 184499286],
  ![1120540458772, 92800271042, 24024175847, 290210211],
  ![1120540458772, 92800271042, 24024175847, 478150238],
  ![1120540458772, 92800271042, 24024175847, 675537243],
  ![1120540458772, 92800271042, 24024175847, 928642053],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1120540458772, 150814670005, 24024175847, 1602582612],
  ![1120540458772, 169397855993, 24024175847, 2320875352],
  ![1151494969610, 326998453920, 24024175847, 2767347940],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4353869970],
  ![4484383870944, 597687214000, 84153221056, 5711935520],
  ![5175249370080, 667646053752, 113461449480, 5832740160],
  ![5175249370080, 667646053752, 113461449480, 5832740160],
  ![9592346081808, 942607094580, 180008412192, 5915095560],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_31_31_23_0_0_chTab (i : ℕ) : Mass := p_31_31_23_0_0_chTabList.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_31_31_23_0_0.chargedWeight i k = p_31_31_23_0_0_chTab i k :=
  running_eq_table_fast 21 p_31_31_23_0_0.chargedWeight p_31_31_23_0_0_chTab (by decide) (by decide +kernel)

private def p_31_31_23_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 92800271042), (95785, 0), (46260, 0), (37697, 0), (26010, 0), (15108, 56902130910), (15108, 0), (15108, 1112268053), (9818, 18583185988), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4077, 185304150148), (4077, 69958839752), (4077, 0), (3899, 274961040828), (3899, 190406818014), (3899, 518999755906)], [(764383, 24024175847), (596992, 0), (469243, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (99108, 0), (68451, 0), (68451, 10327829969), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (41299, 40505222881), (41299, 29308228424), (41299, 0), (38465, 66546962712), (38465, 62309714418), (38465, 0)]⟩
private def p_31_31_23_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_31_31_23_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (39007907853951123209 / 807934273388544 : ℚ), 92800271042⟩,
  ⟨295140, 150874, (116558253821834315303 / 1036999407 : ℚ)⟩,
  ⟨462177, 159024, (244928506717719905831 / 1036999407 : ℚ)⟩,
  ⟨527003, 159024, (297303653924405659175 / 1036999407 : ℚ)⟩,
  ⟨627599, 159818, (377937110277129127463 / 1036999407 : ℚ)⟩,
  ⟨633198, 159818, (382460734273831585319 / 1036999407 : ℚ)⟩,
  ⟨665275, 159818, (408376841961315911207 / 1036999407 : ℚ)⟩,
  ⟨695932, 161905, (431459524152026613287 / 1036999407 : ℚ)⟩,
  ⟨705989, 161905, (11880673490256627035 / 28027011 : ℚ)⟩,
  ⟨723084, 161905, (453396555543072359975 / 1036999407 : ℚ)⟩,
  ⟨725918, 161905, (455686241273855493671 / 1036999407 : ℚ)⟩,
  ⟨764383, 161905, (486763433099745838631 / 1036999407 : ℚ)⟩
]
private theorem p_31_31_23_0_0_pointwise : p_31_31_23_0_0.Pointwise :=
  pointwise_of_checked p_31_31_23_0_0 p_31_31_23_0_0_chTab p_31_31_23_0_0_chRun p_31_31_23_0_0_frame p_31_31_23_0_0_v0 p_31_31_23_0_0_rest 97238904656779687
    (by decide +kernel) (by decide +kernel) (by rw [p_31_31_23_0_0_seedLimit_eq]; decide +kernel)

private theorem p_31_31_23_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_31_31_23_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_31_31_23_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_31_31_23_0_0.history (i.val + 1) k :=
  history_step_of_fast p_31_31_23_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_31_31_23_0_0_valid : p_31_31_23_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_31_31_23_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_23_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_31_31_23_0_0 _ p_31_31_23_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_31_31_23_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_31_31_23_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_31_31_23_0_0
section Prof_pk1_30_30_30
def pk1_30_30_30 : Profile where
  helperShape := ![⟨354, 491, 109, 5084⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14961, 169370, 779145, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [225687869, 144982762, 122024567, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 55215423, 74534800, 87954612, 87954612, 107707929, 125229006, 177461700]
  heightRates := [1649193, 2662479, 3209062, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7318558, 5369295, 4521504, 4521504, 3660040, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 144768233123567963
  prefixCap := 146476855991023934
  degCap := 259
  widCap := 3899

private def pk1_30_30_30_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def pk1_30_30_30_seedTab (i : ℕ) : Mass := pk1_30_30_30_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_30_30_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30.cutWeight 0) i k = pk1_30_30_30_seedTab i k :=
  running_eq_table_fast 21 (pk1_30_30_30.cutWeight 0) pk1_30_30_30_seedTab (by decide) (by decide +kernel)
private theorem pk1_30_30_30_seedLimit_eq : pk1_30_30_30.seedLimit = (975221055753 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_30_30.cutWeight 0) pk1_30_30_30.history pk1_30_30_30_seedTab pk1_30_30_30_seedRun]
  decide +kernel

private def pk1_30_30_30_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def pk1_30_30_30_pointTab (i : ℕ) : Mass := pk1_30_30_30_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_30_30_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30.cutWeight 2) i k = pk1_30_30_30_pointTab i k :=
  running_eq_table_fast 21 (pk1_30_30_30.cutWeight 2) pk1_30_30_30_pointTab (by decide) (by decide +kernel)
private theorem pk1_30_30_30_pointLimit_eq : pk1_30_30_30.pointLimit = 425532456384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_30_30.cutWeight 2) (fun _ => pk1_30_30_30.initialMass) pk1_30_30_30_pointTab pk1_30_30_30_pointRun]
  decide +kernel

private def pk1_30_30_30_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1147397125996, 94597263170, 24599977721, 179762037],
  ![1147397125996, 94597263170, 24599977721, 290210211],
  ![1147397125996, 94597263170, 24599977721, 478150238],
  ![1147397125996, 94597263170, 24599977721, 675537243],
  ![1147397125996, 94597263170, 24599977721, 928642053],
  ![1147397125996, 149702401952, 24599977721, 1602582612],
  ![1147397125996, 149702401952, 24599977721, 1602582612],
  ![1147397125996, 149702401952, 24599977721, 1657087062],
  ![1147397125996, 158663020996, 24599977721, 2557327488],
  ![1147397125996, 330042516830, 24599977721, 2800824986],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4720469910],
  ![3739559985600, 554111204740, 81690140800, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![8731127848527, 913860255690, 177071835276, 6017105760],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def pk1_30_30_30_chTab (i : ℕ) : Mass := pk1_30_30_30_chTabList.getD i (fun _ => 0)
private theorem pk1_30_30_30_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_30_30_30.chargedWeight i k = pk1_30_30_30_chTab i k :=
  running_eq_table_fast 21 pk1_30_30_30.chargedWeight pk1_30_30_30_chTab (by decide) (by decide +kernel)

private def pk1_30_30_30_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169370, 779145, [(169370, 94597263170), (95785, 0), (46260, 0), (37697, 0), (26010, 0), (15108, 55105138782), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4077, 132936277882), (4077, 113534849012), (4077, 0), (3899, 246214201938), (3899, 219153656904), (3899, 518999755906)], [(779145, 24599977721), (596992, 0), (469243, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 8322185399), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (41299, 40978685080), (41299, 31771308680), (41299, 0), (38465, 63610385796), (38465, 65246291334), (38465, 0)]⟩
private def pk1_30_30_30_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def pk1_30_30_30_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨182153, (49071153826593141641 / 807934273388544 : ℚ), 94597263170⟩,
  ⟨309902, 154262, (125747698247355614759 / 1036999407 : ℚ)⟩,
  ⟨476939, 162901, (253722871283554207271 / 1036999407 : ℚ)⟩,
  ⟨541765, 162901, (306098018490239960615 / 1036999407 : ℚ)⟩,
  ⟨642361, 163739, (386695925734934332967 / 1036999407 : ℚ)⟩,
  ⟨647960, 163739, (391219549731636790823 / 1036999407 : ℚ)⟩,
  ⟨687425, 163739, (423104675830915679783 / 1036999407 : ℚ)⟩,
  ⟨710694, 165293, (440648968577547912743 / 1036999407 : ℚ)⟩,
  ⟨725923, 165293, (452952999626982049319 / 1036999407 : ℚ)⟩,
  ⟨737846, 165293, (462585999968593659431 / 1036999407 : ℚ)⟩,
  ⟨740680, 165293, (464875685699376793127 / 1036999407 : ℚ)⟩,
  ⟨779145, 165293, (495952877525267138087 / 1036999407 : ℚ)⟩
]
private theorem pk1_30_30_30_pointwise : pk1_30_30_30.Pointwise :=
  pointwise_of_checked pk1_30_30_30 pk1_30_30_30_chTab pk1_30_30_30_chRun pk1_30_30_30_frame pk1_30_30_30_v0 pk1_30_30_30_rest 100624313233958522
    (by decide +kernel) (by decide +kernel) (by rw [pk1_30_30_30_seedLimit_eq]; decide +kernel)

private theorem pk1_30_30_30_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_30_30_30.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_30_30_30.movingShape j) (WideData.reserve j) true k) ≤
      pk1_30_30_30.history (i.val + 1) k :=
  history_step_of_fast pk1_30_30_30 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem pk1_30_30_30_valid : pk1_30_30_30.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_30_30_30_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk1_30_30_30 _ pk1_30_30_30_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk1_30_30_30_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_30_30_30_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_30_30_30
section Prof_pk1_30_30_0
def pk1_30_30_0 : Profile where
  helperShape := ![⟨354, 491, 109, 5918⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14961, 172666, 795625, 4115809],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [241220735, 155195700, 134703453, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1521399, 2482157, 2888002, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 154209460840849082
  prefixCap := 155953207775096653
  degCap := 259
  widCap := 4198

private def pk1_30_30_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def pk1_30_30_0_seedTab (i : ℕ) : Mass := pk1_30_30_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_30_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0.cutWeight 0) i k = pk1_30_30_0_seedTab i k :=
  running_eq_table_fast 21 (pk1_30_30_0.cutWeight 0) pk1_30_30_0_seedTab (by decide) (by decide +kernel)
private theorem pk1_30_30_0_seedLimit_eq : pk1_30_30_0.seedLimit = (1023845505914 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_30_0.cutWeight 0) pk1_30_30_0.history pk1_30_30_0_seedTab pk1_30_30_0_seedRun]
  decide +kernel

private def pk1_30_30_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def pk1_30_30_0_pointTab (i : ℕ) : Mass := pk1_30_30_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_30_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0.cutWeight 2) i k = pk1_30_30_0_pointTab i k :=
  running_eq_table_fast 21 (pk1_30_30_0.cutWeight 2) pk1_30_30_0_pointTab (by decide) (by decide +kernel)
private theorem pk1_30_30_0_pointLimit_eq : pk1_30_30_0.pointLimit = 435557016256 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_30_0.cutWeight 2) (fun _ => pk1_30_30_0.initialMass) pk1_30_30_0_pointTab pk1_30_30_0_pointRun]
  decide +kernel

private def pk1_30_30_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1427544309730, 101149960052, 26293060115, 165832491],
  ![1427544309730, 101149960052, 26293060115, 270555113],
  ![1427544309730, 101149960052, 26293060115, 430312298],
  ![1427544309730, 101149960052, 26293060115, 609200059],
  ![1427544309730, 101149960052, 26293060115, 877219322],
  ![1427544309730, 161257472104, 26293060115, 1472244266],
  ![1427544309730, 161257472104, 26293060115, 1472244266],
  ![1427544309730, 161257472104, 26293060115, 1503454166],
  ![1427544309730, 169397855993, 26293060115, 2320875352],
  ![1427544309730, 326998453920, 26293060115, 2767347940],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def pk1_30_30_0_chTab (i : ℕ) : Mass := pk1_30_30_0_chTabList.getD i (fun _ => 0)
private theorem pk1_30_30_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_30_30_0.chargedWeight i k = pk1_30_30_0_chTab i k :=
  running_eq_table_fast 21 pk1_30_30_0.chargedWeight pk1_30_30_0_chTab (by decide) (by decide +kernel)

private def pk1_30_30_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172666, 795625, [(172666, 101149960052), (103917, 0), (50245, 0), (40848, 0), (28158, 0), (16338, 60107512052), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(795625, 26293060115), (596992, 0), (509692, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 8058945701), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def pk1_30_30_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def pk1_30_30_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198633, (55590767871151597787 / 807934273388544 : ℚ), 101149960052⟩,
  ⟨285933, (126123429937971488987 / 807934273388544 : ℚ), 101149960052⟩,
  ⟨468089, 165708, (244304781458663949863 / 1036999407 : ℚ)⟩,
  ⟨558245, 165708, (317144903810281522727 / 1036999407 : ℚ)⟩,
  ⟨651735, 166502, (392037179216305997351 / 1036999407 : ℚ)⟩,
  ⟨654371, 166502, (394166893960958199335 / 1036999407 : ℚ)⟩,
  ⟨696517, (135099771563563992083 / 807934273388544 : ℚ), 412383063852⟩,
  ⟨727174, 168250, (451574663756581193255 / 1036999407 : ℚ)⟩,
  ⟨737231, 168250, (459700058744049780263 / 1036999407 : ℚ)⟩,
  ⟨751936, 168250, (471580732234228319783 / 1036999407 : ℚ)⟩,
  ⟨755391, 168250, (474372145148785739303 / 1036999407 : ℚ)⟩,
  ⟨795625, 168250, (506878572704300418599 / 1036999407 : ℚ)⟩
]
private theorem pk1_30_30_0_pointwise : pk1_30_30_0.Pointwise :=
  pointwise_of_checked pk1_30_30_0 pk1_30_30_0_chTab pk1_30_30_0_chRun pk1_30_30_0_frame pk1_30_30_0_v0 pk1_30_30_0_rest 105526460751830981
    (by decide +kernel) (by decide +kernel) (by rw [pk1_30_30_0_seedLimit_eq]; decide +kernel)

private theorem pk1_30_30_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_30_30_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_30_30_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_30_30_0.history (i.val + 1) k :=
  history_step_of_fast pk1_30_30_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem pk1_30_30_0_valid : pk1_30_30_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_30_30_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk1_30_30_0 _ pk1_30_30_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk1_30_30_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_30_30_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_30_30_0
section Prof_p_7_7_7_0_0
def p_7_7_7_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [220405283, 144982762, 122024567, 87710811, 64570594, 74427944, 74427944, 75875638, 56491361, 43440273, 73226354, 73226354, 71637394, 76878448, 72588852, 95941844, 112679472, 112679472, 134410656, 157801950, 186497715]
  heightRates := [1692654, 2662479, 3209062, 4533807, 6232497, 5377794, 5377794, 5274267, 7152767, 9359068, 5473357, 5473357, 5599728, 5204964, 5524058, 4128695, 3487341, 3487341, 2894425, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 4758434700]
  lossCap := 147000851709010203
  prefixCap := 148678004934164845
  degCap := 259
  widCap := 4946

private def p_7_7_7_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_7_7_7_0_0_seedTab (i : ℕ) : Mass := p_7_7_7_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_7_7_7_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_7_7_7_0_0.cutWeight 0) i k = p_7_7_7_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_7_7_7_0_0.cutWeight 0) p_7_7_7_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_7_7_7_0_0_seedLimit_eq : p_7_7_7_0_0.seedLimit = (1013298694852 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_7_7_7_0_0.cutWeight 0) p_7_7_7_0_0.history p_7_7_7_0_0_seedTab p_7_7_7_0_0_seedRun]
  decide +kernel

private def p_7_7_7_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_7_7_7_0_0_pointTab (i : ℕ) : Mass := p_7_7_7_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_7_7_7_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_7_7_7_0_0.cutWeight 2) i k = p_7_7_7_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_7_7_7_0_0.cutWeight 2) p_7_7_7_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_7_7_7_0_0_pointLimit_eq : p_7_7_7_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_7_7_7_0_0.cutWeight 2) (fun _ => p_7_7_7_0_0.initialMass) p_7_7_7_0_0_pointTab p_7_7_7_0_0_pointRun]
  decide +kernel

private def p_7_7_7_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1120540458772, 92800271042, 24024175847, 184499286],
  ![1120540458772, 92800271042, 24024175847, 290210211],
  ![1120540458772, 92800271042, 24024175847, 478150238],
  ![1120540458772, 92800271042, 24024175847, 675537243],
  ![1120540458772, 92800271042, 24024175847, 928642053],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1507041921956, 177218725444, 24024175847, 1602582612],
  ![1507041921956, 196017507909, 24024175847, 1959858158],
  ![1507041921956, 308827238135, 24024175847, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3508271096032, 413036823960, 49586598960, 3357201780],
  ![3508271096032, 417805211888, 49586598960, 3563017410],
  ![7622387622112, 694514404440, 105152261024, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![16017986696832, 1115107474980, 220971118464, 4758434700],
  ![21603402558900, 1414661468640, 305346773250, 4758434700],
  ![93621852930000, 1626599967175, 305346773250, 4758434700]
]
private def p_7_7_7_0_0_chTab (i : ℕ) : Mass := p_7_7_7_0_0_chTabList.getD i (fun _ => 0)
private theorem p_7_7_7_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_7_7_7_0_0.chargedWeight i k = p_7_7_7_0_0_chTab i k :=
  running_eq_table_fast 21 p_7_7_7_0_0.chargedWeight p_7_7_7_0_0_chTab (by decide) (by decide +kernel)

private def p_7_7_7_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 92800271042), (95785, 0), (46260, 0), (37697, 0), (26010, 0), (15108, 56902130910), (15108, 0), (15108, 27516323492), (11689, 18798782465), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 53765806348), (7525, 4768387928), (5263, 276709192552), (5263, 138262703100), (5263, 0), (4946, 282330367440), (4946, 299553993660), (4946, 211938498535)], [(764383, 24024175847), (596992, 0), (469243, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (109108, 0), (75517, 0), (75517, 16103866145), (75517, 0), (75517, 0), (66591, 9458556968), (66591, 0), (49405, 55565662064), (49405, 40204257856), (49405, 0), (44730, 75614599584), (44730, 84375654786), (44730, 0)]⟩
private def p_7_7_7_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_7_7_7_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (39007907853951123209 / 807934273388544 : ℚ), 92800271042⟩,
  ⟨295140, 150874, (116558253821834315303 / 1036999407 : ℚ)⟩,
  ⟨462177, 157775, (245937616625182197287 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨627599, 158457, (379036708823210935847 / 1036999407 : ℚ)⟩,
  ⟨633198, 158457, (383560332819913393703 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 158457, (428536417950906861095 / 1036999407 : ℚ)⟩,
  ⟨697792, 160719, (433920491948768118311 / 1036999407 : ℚ)⟩,
  ⟨714978, 160719, (12102855415438476635 / 28027011 : ℚ)⟩,
  ⟨719653, 160719, (451582743099315078695 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_7_7_7_0_0_pointwise : p_7_7_7_0_0.Pointwise :=
  pointwise_of_checked p_7_7_7_0_0 p_7_7_7_0_0_chTab p_7_7_7_0_0_chRun p_7_7_7_0_0_frame p_7_7_7_0_0_v0 p_7_7_7_0_0_rest 102113340286204999
    (by decide +kernel) (by decide +kernel) (by rw [p_7_7_7_0_0_seedLimit_eq]; decide +kernel)

private theorem p_7_7_7_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_7_7_7_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_7_7_7_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_7_7_7_0_0.history (i.val + 1) k :=
  history_step_of_fast p_7_7_7_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 19, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_7_7_7_0_0_valid : p_7_7_7_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_7_7_7_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_7_7_7_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_7_7_7_0_0 _ p_7_7_7_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_7_7_7_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_7_7_7_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_7_7_7_0_0
end
end Koala6976.Band2351.WideProfiles

end

-- merged module: Band2351_WideProfiles5
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.WideProfiles
open B2351
noncomputable section

open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open B2351.Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6976.Band2351.WideShrink
  (Profile running_eq_table weightedBill_eq_of_table pointwise_of_checked
   pairedCap_le_witness fixedLimit_eq_sumNat rate_spec_of_fast running_eq_table_fast history_step_of_fast)

section Prof_p_7_7_4_0_0
def p_7_7_4_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [232492445, 155195700, 130127653, 87710811, 64570594, 74427944, 74427944, 75875638, 56491361, 43440273, 73226354, 73226354, 71637394, 76878448, 72588852, 95941844, 112679472, 112679472, 134410656, 157801950, 186497715]
  heightRates := [1593210, 2482157, 2988392, 4533807, 6232497, 5377794, 5377794, 5274267, 7152767, 9359068, 5473357, 5473357, 5599728, 5204964, 5524058, 4128695, 3487341, 3487341, 2894425, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 4758434700]
  lossCap := 150389997586417421
  prefixCap := 152067150811572063
  degCap := 259
  widCap := 4946

private def p_7_7_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_7_7_4_0_0_seedTab (i : ℕ) : Mass := p_7_7_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_7_7_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_7_7_4_0_0.cutWeight 0) i k = p_7_7_4_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_7_7_4_0_0.cutWeight 0) p_7_7_4_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_7_7_4_0_0_seedLimit_eq : p_7_7_4_0_0.seedLimit = (1033225528715 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_7_7_4_0_0.cutWeight 0) p_7_7_4_0_0.history p_7_7_4_0_0_seedTab p_7_7_4_0_0_seedRun]
  decide +kernel

private def p_7_7_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_7_7_4_0_0_pointTab (i : ℕ) : Mass := p_7_7_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_7_7_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_7_7_4_0_0.cutWeight 2) i k = p_7_7_4_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_7_7_4_0_0.cutWeight 2) p_7_7_4_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_7_7_4_0_0_pointLimit_eq : p_7_7_4_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_7_7_4_0_0.cutWeight 2) (fun _ => p_7_7_4_0_0.initialMass) p_7_7_4_0_0_pointTab p_7_7_4_0_0_pointRun]
  decide +kernel

private def p_7_7_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1375890289510, 98240730770, 25341676505, 173659890],
  ![1375890289510, 98240730770, 25341676505, 270555113],
  ![1375890289510, 98240730770, 25341676505, 445270408],
  ![1375890289510, 98240730770, 25341676505, 675537243],
  ![1375890289510, 98240730770, 25341676505, 928642053],
  ![1375890289510, 149702401952, 25341676505, 1602582612],
  ![1375890289510, 149702401952, 25341676505, 1602582612],
  ![1507041921956, 177218725444, 25341676505, 1602582612],
  ![1507041921956, 196017507909, 25341676505, 1959858158],
  ![1507041921956, 308827238135, 25341676505, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3508271096032, 413036823960, 49586598960, 3357201780],
  ![3508271096032, 417805211888, 49586598960, 3563017410],
  ![7622387622112, 694514404440, 105152261024, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![16017986696832, 1115107474980, 220971118464, 4758434700],
  ![21603402558900, 1414661468640, 305346773250, 4758434700],
  ![93621852930000, 1626599967175, 305346773250, 4758434700]
]
private def p_7_7_4_0_0_chTab (i : ℕ) : Mass := p_7_7_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_7_7_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_7_7_4_0_0.chargedWeight i k = p_7_7_4_0_0_chTab i k :=
  running_eq_table_fast 21 p_7_7_4_0_0.chargedWeight p_7_7_4_0_0_chTab (by decide) (by decide +kernel)

private def p_7_7_4_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 98240730770), (103917, 0), (50245, 0), (37697, 0), (26010, 0), (15108, 51461671182), (15108, 0), (15108, 27516323492), (11689, 18798782465), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 53765806348), (7525, 4768387928), (5263, 276709192552), (5263, 138262703100), (5263, 0), (4946, 282330367440), (4946, 299553993660), (4946, 211938498535)], [(764383, 25341676505), (596992, 0), (509692, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (109108, 0), (75517, 0), (75517, 14786365487), (75517, 0), (75517, 0), (66591, 9458556968), (66591, 0), (49405, 55565662064), (49405, 40204257856), (49405, 0), (44730, 75614599584), (44730, 84375654786), (44730, 0)]⟩
private def p_7_7_4_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_7_7_4_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (33366154342207741913 / 807934273388544 : ℚ), 98240730770⟩,
  ⟨254691, (103898816409027633113 / 807934273388544 : ℚ), 98240730770⟩,
  ⟨462177, 157775, (245937616625182197287 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨627599, 158457, (379036708823210935847 / 1036999407 : ℚ)⟩,
  ⟨633198, 158457, (383560332819913393703 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 158457, (428536417950906861095 / 1036999407 : ℚ)⟩,
  ⟨697792, 160719, (433920491948768118311 / 1036999407 : ℚ)⟩,
  ⟨714978, 160719, (12102855415438476635 / 28027011 : ℚ)⟩,
  ⟨719653, 160719, (451582743099315078695 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_7_7_4_0_0_pointwise : p_7_7_4_0_0.Pointwise :=
  pointwise_of_checked p_7_7_4_0_0 p_7_7_4_0_0_chTab p_7_7_4_0_0_chRun p_7_7_4_0_0_frame p_7_7_4_0_0_v0 p_7_7_4_0_0_rest 102113340286204999
    (by decide +kernel) (by decide +kernel) (by rw [p_7_7_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_7_7_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_7_7_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_7_7_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_7_7_4_0_0.history (i.val + 1) k :=
  history_step_of_fast p_7_7_4_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 19, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_7_7_4_0_0_valid : p_7_7_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_7_7_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_7_7_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_7_7_4_0_0 _ p_7_7_4_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_7_7_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_7_7_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_7_7_4_0_0
section Prof_p_13_13_1_0_0
def p_13_13_1_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [264043706, 181854249, 153130074, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 68484220, 64194624, 90196832, 112679472, 112679472, 125793138, 157801950, 186497715]
  heightRates := [1375190, 2090723, 2516523, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5865837, 6271059, 4408360, 3487341, 3487341, 3103644, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5102390736]
  lossCap := 161038097006556959
  prefixCap := 162715250231711601
  degCap := 259
  widCap := 4946

private def p_13_13_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_13_13_1_0_0_seedTab (i : ℕ) : Mass := p_13_13_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_13_13_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_13_1_0_0.cutWeight 0) i k = p_13_13_1_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_13_13_1_0_0.cutWeight 0) p_13_13_1_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_13_13_1_0_0_seedLimit_eq : p_13_13_1_0_0.seedLimit = (1080070875611 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_13_13_1_0_0.cutWeight 0) p_13_13_1_0_0.history p_13_13_1_0_0_seedTab p_13_13_1_0_0_seedRun]
  decide +kernel

private def p_13_13_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_13_13_1_0_0_pointTab (i : ℕ) : Mass := p_13_13_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_13_13_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_13_1_0_0.cutWeight 2) i k = p_13_13_1_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_13_13_1_0_0.cutWeight 2) p_13_13_1_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_13_13_1_0_0_pointLimit_eq : p_13_13_1_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_13_13_1_0_0.cutWeight 2) (fun _ => p_13_13_1_0_0.initialMass) p_13_13_1_0_0_pointTab p_13_13_1_0_0_pointRun]
  decide +kernel

private def p_13_13_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 374961927],
  ![2137433800070, 111996858742, 28780763954, 609200059],
  ![2137433800070, 111996858742, 28780763954, 877219322],
  ![2137433800070, 161257472104, 28780763954, 1472244266],
  ![2137433800070, 161257472104, 28780763954, 1472244266],
  ![2137433800070, 161257472104, 28780763954, 1503454166],
  ![2137433800070, 169397855993, 28780763954, 2320875352],
  ![2137433800070, 326998453920, 28780763954, 2767347940],
  ![2137433800070, 326998453920, 34352005816, 3521327440],
  ![2137433800070, 326998453920, 34352005816, 3521327440],
  ![2137433800070, 326998453920, 34352005816, 3588650884],
  ![3125208895480, 424031079918, 44172321900, 3783464865],
  ![3125208895480, 432729832998, 44172321900, 4044833055],
  ![5267855776128, 602017755680, 98855727872, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![11020233647628, 992692517004, 206803918872, 5102390736],
  ![21603402558900, 1414661468640, 305346773250, 5102390736],
  ![93621852930000, 1626599967175, 305346773250, 5102390736]
]
private def p_13_13_1_0_0_chTab (i : ℕ) : Mass := p_13_13_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_13_13_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_13_13_1_0_0.chargedWeight i k = p_13_13_1_0_0_chTab i k :=
  running_eq_table_fast 21 p_13_13_1_0_0.chargedWeight p_13_13_1_0_0_chTab (by decide) (by decide +kernel)

private def p_13_13_1_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (40848, 0), (28158, 0), (16338, 49260613362), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 97032625998), (6164, 8698753080), (5263, 169287922682), (5263, 230759351860), (5263, 0), (4946, 159915409464), (4946, 421968951636), (4946, 211938498535)], [(764383, 28780763954), (596992, 0), (596992, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 5571241862), (68451, 0), (68451, 0), (58394, 9820316084), (58394, 0), (49405, 54683405972), (49405, 46500791008), (49405, 0), (44730, 61447399992), (44730, 98542854378), (44730, 0)]⟩
private def p_13_13_1_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_13_13_1_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨436847, 159024, (224463531572788086311 / 1036999407 : ℚ)⟩,
  ⟨527003, 159024, (297303653924405659175 / 1036999407 : ℚ)⟩,
  ⟨620493, 159818, (372195929330430133799 / 1036999407 : ℚ)⟩,
  ⟨623129, 159818, (374325644075082335783 / 1036999407 : ℚ)⟩,
  ⟨665275, 159818, (408376841961315911207 / 1036999407 : ℚ)⟩,
  ⟨695932, 159818, (433145682980588504615 / 1036999407 : ℚ)⟩,
  ⟨705989, 159818, (441271077968057091623 / 1036999407 : ℚ)⟩,
  ⟨714978, 159818, (448533599151546713639 / 1036999407 : ℚ)⟩,
  ⟨719653, 160719, (451582743099315078695 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_13_13_1_0_0_pointwise : p_13_13_1_0_0.Pointwise :=
  pointwise_of_checked p_13_13_1_0_0 p_13_13_1_0_0_chTab p_13_13_1_0_0_chRun p_13_13_1_0_0_frame p_13_13_1_0_0_v0 p_13_13_1_0_0_rest 102113836362534311
    (by decide +kernel) (by decide +kernel) (by rw [p_13_13_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_13_13_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_13_13_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_13_13_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_13_13_1_0_0.history (i.val + 1) k :=
  history_step_of_fast p_13_13_1_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_13_13_1_0_0_valid : p_13_13_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_13_13_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_13_13_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_13_13_1_0_0 _ p_13_13_1_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_13_13_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_13_13_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_13_13_1_0_0
section Prof_p_14_14_8_0_0
def p_14_14_8_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 4946, 44730, 211338],
    ![273, 4946, 44730, 211338],
    ![(479528 / 1849 : ℚ), 4946, 44730, 211338]
  ]
  degreeRates := [238173101, 155195700, 134703453, 96891412, 68246670, 80755704, 80755704, 70411598, 43555276, 39844399, 60076940, 60076940, 59073500, 63931441, 59641845, 87949496, 112679472, 112679472, 124006899, 157801950, 186497715]
  heightRates := [1546473, 2482157, 2888002, 4088591, 5887378, 4940417, 4940417, 5697216, 9333312, 10221989, 6714625, 6714625, 6830204, 6298053, 6764740, 4521762, 3487341, 3487341, 3153610, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5184534840]
  lossCap := 157307838224507441
  prefixCap := 159050294933065883
  degCap := 259
  widCap := 4946

private def p_14_14_8_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_14_14_8_0_0_seedTab (i : ℕ) : Mass := p_14_14_8_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_14_14_8_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_14_14_8_0_0.cutWeight 0) i k = p_14_14_8_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_14_14_8_0_0.cutWeight 0) p_14_14_8_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_14_14_8_0_0_seedLimit_eq : p_14_14_8_0_0.seedLimit = (1036257077004 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_14_14_8_0_0.cutWeight 0) p_14_14_8_0_0.history p_14_14_8_0_0_seedTab p_14_14_8_0_0_seedRun]
  decide +kernel

private def p_14_14_8_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_14_14_8_0_0_pointTab (i : ℕ) : Mass := p_14_14_8_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_14_14_8_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_14_14_8_0_0.cutWeight 2) i k = p_14_14_8_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_14_14_8_0_0.cutWeight 2) p_14_14_8_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_14_14_8_0_0_pointLimit_eq : p_14_14_8_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_14_14_8_0_0.cutWeight 2) (fun _ => p_14_14_8_0_0.initialMass) p_14_14_8_0_0_pointTab p_14_14_8_0_0_pointRun]
  decide +kernel

private def p_14_14_8_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1409508411718, 100134151796, 25960868009, 168565557],
  ![1409508411718, 100134151796, 25960868009, 270555113],
  ![1409508411718, 100134151796, 25960868009, 430312298],
  ![1409508411718, 100134151796, 25960868009, 609200059],
  ![1409508411718, 100134151796, 25960868009, 877219322],
  ![1409508411718, 161257472104, 25960868009, 1472244266],
  ![1409508411718, 161257472104, 25960868009, 1472244266],
  ![1409508411718, 161257472104, 25960868009, 1561037184],
  ![1409508411718, 161257472104, 25960868009, 2557327488],
  ![1409508411718, 330042516830, 25960868009, 2800824986],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3742951792],
  ![2917447378594, 433360830405, 41235779445, 4062244185],
  ![2917447378594, 444864477295, 41235779445, 4363257300],
  ![4412602113312, 562832917784, 96392647616, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 966200618700, 203867341956, 5184534840],
  ![21603402558900, 1414661468640, 305346773250, 5184534840],
  ![93621852930000, 1626599967175, 305346773250, 5184534840]
]
private def p_14_14_8_0_0_chTab (i : ℕ) : Mass := p_14_14_8_0_0_chTabList.getD i (fun _ => 0)
private theorem p_14_14_8_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_14_14_8_0_0.chargedWeight i k = p_14_14_8_0_0_chTab i k :=
  running_eq_table_fast 21 p_14_14_8_0_0.chargedWeight p_14_14_8_0_0_chTab (by decide) (by decide +kernel)

private def p_14_14_8_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 100134151796), (103917, 0), (50245, 0), (40848, 0), (28158, 0), (16338, 61123320308), (16338, 0), (16338, 0), (9087, 0), (6469, 168785044726), (6469, 0), (6469, 0), (6469, 0), (5631, 103318313575), (5631, 11503646890), (5263, 117968440489), (5263, 269944189756), (5263, 0), (4946, 133423511160), (4946, 448460849940), (4946, 211938498535)], [(795023, 25960868009), (596992, 0), (509692, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (91720, 0), (68451, 0), (68451, 6961295111), (68451, 0), (68451, 0), (53222, 8313616325), (53222, 0), (49405, 55156868171), (49405, 48963871264), (49405, 0), (44730, 58510823076), (44730, 101479431294), (44730, 0)]⟩
private def p_14_14_8_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_14_14_8_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (56157783997669398491 / 807934273388544 : ℚ), 100134151796⟩,
  ⟨285331, 155772, (104675964463108998695 / 1036999407 : ℚ)⟩,
  ⟨467487, 165641, (243872536622401078823 / 1036999407 : ℚ)⟩,
  ⟨557643, 165641, (316712658974018651687 / 1036999407 : ℚ)⟩,
  ⟨651133, 166479, (391569385272014030375 / 1036999407 : ℚ)⟩,
  ⟨653769, 166479, (393699100016666232359 / 1036999407 : ℚ)⟩,
  ⟨703303, 166479, (433719316314694370855 / 1036999407 : ℚ)⟩,
  ⟨726572, 166479, (452519138922172401191 / 1036999407 : ℚ)⟩,
  ⟨741801, 166847, (464525850158999553575 / 1036999407 : ℚ)⟩,
  ⟨745618, 166847, (467609735280523626023 / 1036999407 : ℚ)⟩,
  ⟨750293, 166847, (471386828008615069223 / 1036999407 : ℚ)⟩,
  ⟨795023, 166847, (507525728057284642343 / 1036999407 : ℚ)⟩
]
private theorem p_14_14_8_0_0_pointwise : p_14_14_8_0_0.Pointwise :=
  pointwise_of_checked p_14_14_8_0_0 p_14_14_8_0_0_chTab p_14_14_8_0_0_chRun p_14_14_8_0_0_frame p_14_14_8_0_0_v0 p_14_14_8_0_0_rest 108727972278688299
    (by decide +kernel) (by decide +kernel) (by rw [p_14_14_8_0_0_seedLimit_eq]; decide +kernel)

private theorem p_14_14_8_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_14_14_8_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_14_14_8_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_14_14_8_0_0.history (i.val + 1) k :=
  history_step_of_fast p_14_14_8_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_14_14_8_0_0_valid : p_14_14_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_14_14_8_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_14_14_8_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_14_14_8_0_0 _ p_14_14_8_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_14_14_8_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_14_14_8_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_14_14_8_0_0
section Prof_p_23_2_0_0_0
def p_23_2_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [235577501, 155195700, 141700753, 110930016, 73868263, 92128262, 92128262, 85824601, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 71360625, 91331304, 104773404, 104773404, 130199958, 149130765, 184161120]
  heightRates := [1567828, 2482157, 2734484, 3548112, 5422306, 4310898, 4310898, 4639226, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5621740, 4351114, 3761978, 3761978, 2986806, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 4998224970]
  lossCap := 152789116258244998
  prefixCap := 154501734560548440
  degCap := 259
  widCap := 4655

private def p_23_2_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_23_2_0_0_0_seedTab (i : ℕ) : Mass := p_23_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_23_2_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_23_2_0_0_0.cutWeight 0) i k = p_23_2_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_23_2_0_0_0.cutWeight 0) p_23_2_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_23_2_0_0_0_seedLimit_eq : p_23_2_0_0_0.seedLimit = (1054693021228 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_23_2_0_0_0.cutWeight 0) p_23_2_0_0_0.history p_23_2_0_0_0_seedTab p_23_2_0_0_0_seedRun]
  decide +kernel

private def p_23_2_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_23_2_0_0_0_pointTab (i : ℕ) : Mass := p_23_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_23_2_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_23_2_0_0_0.cutWeight 2) i k = p_23_2_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_23_2_0_0_0.cutWeight 2) p_23_2_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_23_2_0_0_0_pointLimit_eq : p_23_2_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_23_2_0_0_0.cutWeight 2) (fun _ => p_23_2_0_0_0.initialMass) p_23_2_0_0_0_pointTab p_23_2_0_0_0_pointRun]
  decide +kernel

private def p_23_2_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1394147650918, 99269011486, 25677947609, 170893252],
  ![1394147650918, 99269011486, 25677947609, 270555113],
  ![1394147650918, 99749000633, 25677947609, 407438116],
  ![1394147650918, 99749000633, 25677947609, 528668688],
  ![1394147650918, 99749000633, 25677947609, 807923594],
  ![1746751847520, 177732275084, 27454222076, 1284647604],
  ![1746751847520, 177732275084, 27454222076, 1284647604],
  ![1746751847520, 177732275084, 27454222076, 1284647604],
  ![1746751847520, 196017507909, 27454222076, 1959858158],
  ![1746751847520, 308827238135, 27454222076, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3626022300],
  ![7256089440192, 694572886352, 100099109184, 4768820944],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![15516189394776, 1101989403972, 214048730952, 4910309064],
  ![18403482054825, 1340159375595, 288568030275, 4998224970],
  ![92448882240000, 1633171606400, 288568030275, 4998224970]
]
private def p_23_2_0_0_0_chTab (i : ℕ) : Mass := p_23_2_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_23_2_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_23_2_0_0_0.chargedWeight i k = p_23_2_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_23_2_0_0_0.chargedWeight p_23_2_0_0_0_chTab (by decide) (by decide +kernel)

private def p_23_2_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 99269011486), (103917, 0), (50245, 479989147), (45666, 0), (31443, 0), (18219, 77983274451), (18219, 0), (18219, 0), (11689, 18285232825), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4934, 292481683766), (4934, 93320406372), (4934, 0), (4655, 314096111248), (4655, 238169971623), (4655, 293012230805)], [(781023, 25677947609), (596992, 0), (509692, 0), (366270, 0), (237380, 0), (160448, 1776274467), (160448, 0), (156652, 0), (109108, 0), (75517, 0), (75517, 12673819916), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (46345, 51036833949), (46345, 35058581976), (46345, 0), (43183, 78891039792), (43183, 74519299323), (43183, 0)]⟩
private def p_23_2_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_23_2_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (45743854158671578661 / 807934273388544 : ℚ), 99269011486⟩,
  ⟨271331, (7236172985292877127 / 50495892086784 : ℚ), 99749000633⟩,
  ⟨414753, 161103, (204933336382166812199 / 1036999407 : ℚ)⟩,
  ⟨543643, 161103, (309067984879216248359 / 1036999407 : ℚ)⟩,
  ⟨620575, 161103, (371223984399543715367 / 1036999407 : ℚ)⟩,
  ⟨624371, 161785, (373739891726875641383 / 1036999407 : ℚ)⟩,
  ⟨671915, 161785, (412152318820860577319 / 1036999407 : ℚ)⟩,
  ⟨705506, 164376, (437198281295905441319 / 1036999407 : ℚ)⟩,
  ⟨714432, 164376, (444409902620171585063 / 1036999407 : ℚ)⟩,
  ⟨734678, 164376, (460767339919196046887 / 1036999407 : ℚ)⟩,
  ⟨737840, 164376, (463322028091650623015 / 1036999407 : ℚ)⟩,
  ⟨781023, 164376, (498211053819388118567 / 1036999407 : ℚ)⟩
]
private theorem p_23_2_0_0_0_pointwise : p_23_2_0_0_0.Pointwise :=
  pointwise_of_checked p_23_2_0_0_0 p_23_2_0_0_0_chTab p_23_2_0_0_0_chRun p_23_2_0_0_0_frame p_23_2_0_0_0_v0 p_23_2_0_0_0_rest 104274263960587700
    (by decide +kernel) (by decide +kernel) (by rw [p_23_2_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_23_2_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_23_2_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_23_2_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_23_2_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_23_2_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_23_2_0_0_0_valid : p_23_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_23_2_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_2_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_23_2_0_0_0 _ p_23_2_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_23_2_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_23_2_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_23_2_0_0_0
section Prof_p_29_1_0_0_0
def p_29_1_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [264043706, 181854249, 160127374, 110930016, 73868263, 92128262, 92128262, 83105089, 54126560, 41686630, 67995016, 67995016, 66575496, 71622354, 66917436, 89018448, 104773404, 104773404, 126730674, 149130765, 184161120]
  heightRates := [1375190, 2090723, 2400106, 3548112, 5422306, 4310898, 4310898, 4800818, 7473837, 9761160, 5910199, 5910199, 6038926, 5600924, 6007918, 4467822, 3761978, 3761978, 3077419, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5059276836]
  lossCap := 159337931264944616
  prefixCap := 161015084490099258
  degCap := 259
  widCap := 4655

private def p_29_1_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_29_1_0_0_0_seedTab (i : ℕ) : Mass := p_29_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_1_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_1_0_0_0.cutWeight 0) i k = p_29_1_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_29_1_0_0_0.cutWeight 0) p_29_1_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_29_1_0_0_0_seedLimit_eq : p_29_1_0_0_0.seedLimit = (1093846324734 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_1_0_0_0.cutWeight 0) p_29_1_0_0_0.history p_29_1_0_0_0_seedTab p_29_1_0_0_0_seedRun]
  decide +kernel

private def p_29_1_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_29_1_0_0_0_pointTab (i : ℕ) : Mass := p_29_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_1_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_1_0_0_0.cutWeight 2) i k = p_29_1_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_29_1_0_0_0.cutWeight 2) p_29_1_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_29_1_0_0_0_pointLimit_eq : p_29_1_0_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_1_0_0_0.cutWeight 2) (fun _ => p_29_1_0_0_0.initialMass) p_29_1_0_0_0_pointTab p_29_1_0_0_0_pointRun]
  decide +kernel

private def p_29_1_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 357615794],
  ![2137433800070, 111996858742, 28780763954, 528668688],
  ![2137433800070, 111996858742, 28780763954, 807923594],
  ![2137433800070, 177732275084, 28780763954, 1284647604],
  ![2137433800070, 177732275084, 28780763954, 1284647604],
  ![2137433800070, 177732275084, 28780763954, 1315424132],
  ![2137433800070, 184306628528, 28780763954, 2047831338],
  ![2137433800070, 318638267050, 28780763954, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3109770988326, 406700353338, 46196418330, 3612595980],
  ![3109770988326, 406700353338, 46196418330, 3875107110],
  ![6318173365248, 657158605632, 97564219008, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![13492254476736, 1053801098436, 208345228056, 5059276836],
  ![18403482054825, 1340159375595, 288568030275, 5059276836],
  ![92448882240000, 1633171606400, 288568030275, 5059276836]
]
private def p_29_1_0_0_0_chTab (i : ℕ) : Mass := p_29_1_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_1_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_1_0_0_0.chargedWeight i k = p_29_1_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_29_1_0_0_0.chargedWeight p_29_1_0_0_0_chTab (by decide) (by decide +kernel)

private def p_29_1_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (45666, 0), (31443, 0), (18219, 65735416342), (18219, 0), (18219, 0), (10936, 6574353444), (7704, 134331638522), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 65231750090), (6977, 0), (4934, 250458252294), (4934, 130734687092), (4934, 0), (4655, 265907805712), (4655, 286358277159), (4655, 293012230805)], [(764383, 28780763954), (596992, 0), (596992, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (109108, 0), (70870, 0), (70870, 8480504814), (70870, 0), (70870, 0), (61642, 8935149562), (61642, 0), (46345, 51367800678), (46345, 37593472152), (46345, 0), (43183, 73187536896), (43183, 80222802219), (43183, 0)]⟩
private def p_29_1_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_29_1_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨398113, 158278, (193771724395304076839 / 1036999407 : ℚ)⟩,
  ⟨527003, 158278, (297906372892353512999 / 1036999407 : ℚ)⟩,
  ⟨603935, 159005, (592215822398562617 / 1708401 : ℚ)⟩,
  ⟨607731, 159005, (362541922697710421543 / 1036999407 : ℚ)⟩,
  ⟨655275, 159005, (400954349791695357479 / 1036999407 : ℚ)⟩,
  ⟨693513, 161048, (430197530816993707559 / 1036999407 : ℚ)⟩,
  ⟨702741, 161048, (437653148291823191591 / 1036999407 : ℚ)⟩,
  ⟨718038, 161048, (450012118871847749159 / 1036999407 : ℚ)⟩,
  ⟨721200, 161048, (452566807044302325287 / 1036999407 : ℚ)⟩,
  ⟨764383, 161048, (487455832772039820839 / 1036999407 : ℚ)⟩
]
private theorem p_29_1_0_0_0_pointwise : p_29_1_0_0_0.Pointwise :=
  pointwise_of_checked p_29_1_0_0_0 p_29_1_0_0_0_chTab p_29_1_0_0_0_chRun p_29_1_0_0_0_frame p_29_1_0_0_0_v0 p_29_1_0_0_0_rest 100703307299537371
    (by decide +kernel) (by decide +kernel) (by rw [p_29_1_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_1_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_1_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_1_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_1_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_29_1_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_29_1_0_0_0_valid : p_29_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_1_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_1_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_29_1_0_0_0 _ p_29_1_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_29_1_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_1_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_1_0_0_0
section Prof_p_27_8_0_0_0
def p_27_8_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4934, 46345, 239725],
    ![273, 4934, 46345, 239725],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [254027090, 170784317, 158794835, 120412429, 77665318, 99810478, 99810478, 83133156, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 62966397, 85586292, 104773404, 104773404, 121582440, 149130765, 184161120]
  heightRates := [1426468, 2224300, 2422276, 3254158, 5150584, 3965309, 3965309, 4799150, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6397035, 4653386, 3761978, 3761978, 3221429, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5296029276]
  lossCap := 158874009293895561
  prefixCap := 160586627596199003
  degCap := 259
  widCap := 4655

private def p_27_8_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_27_8_0_0_0_seedTab (i : ℕ) : Mass := p_27_8_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 0) i k = p_27_8_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_27_8_0_0_0_seedLimit_eq : p_27_8_0_0_0.seedLimit = (1089035633514 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0.history p_27_8_0_0_0_seedTab p_27_8_0_0_0_seedRun]
  decide +kernel

private def p_27_8_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_27_8_0_0_0_pointTab (i : ℕ) : Mass := p_27_8_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 2) i k = p_27_8_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_27_8_0_0_0.cutWeight 2) p_27_8_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_27_8_0_0_0_pointLimit_eq : p_27_8_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_27_8_0_0_0.cutWeight 2) (fun _ => p_27_8_0_0_0.initialMass) p_27_8_0_0_0_pointTab p_27_8_0_0_0_pointRun]
  decide +kernel

private def p_27_8_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1826708804190, 107296079768, 27688952810, 155485012],
  ![1826708804190, 107296079768, 27688952810, 242448700],
  ![1826708804190, 108437301947, 27688952810, 360919124],
  ![1826708804190, 108437301947, 27688952810, 484869542],
  ![1826708804190, 108437301947, 27688952810, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1314967100],
  ![2118377585072, 188162236292, 29743522444, 2320875352],
  ![2118377585072, 326998453920, 29743522444, 2767347940],
  ![2118377585072, 326998453920, 34352005816, 3521327440],
  ![2118377585072, 326998453920, 34352005816, 3521327440],
  ![2118377585072, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4126087575],
  ![4998581797968, 598715991384, 93802576032, 5100111056],
  ![8619707947080, 787893292724, 135157691160, 5100111056],
  ![8619707947080, 787893292724, 135157691160, 5100111056],
  ![10651351238640, 978883890174, 199881531360, 5296029276],
  ![18403482054825, 1340159375595, 288568030275, 5296029276],
  ![92448882240000, 1633171606400, 288568030275, 5296029276]
]
private def p_27_8_0_0_0_chTab (i : ℕ) : Mass := p_27_8_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_27_8_0_0_0.chargedWeight i k = p_27_8_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_27_8_0_0_0.chargedWeight p_27_8_0_0_0_chTab (by decide) (by decide +kernel)

private def p_27_8_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 107296079768), (116329, 0), (56327, 1141222179), (48921, 0), (33662, 0), (19490, 79724934345), (19490, 0), (19490, 0), (9818, 0), (6958, 138836217628), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4934, 186332927532), (4934, 189177301340), (4934, 0), (4655, 190990597450), (4655, 361275485421), (4655, 293012230805)], [(781023, 27688952810), (596992, 0), (571432, 0), (392432, 0), (237380, 0), (171633, 2054569634), (171633, 0), (167053, 0), (99108, 0), (68451, 0), (68451, 4608483372), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (46345, 50154577857), (46345, 41355115128), (46345, 0), (43183, 64723840200), (43183, 88686498915), (43183, 0)]⟩
private def p_27_8_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_27_8_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (37419789110289069887 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨209591, (58070589138100254527 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨388591, 149820, (192912082328418666023 / 1036999407 : ℚ)⟩,
  ⟨543643, 162352, (308058874971753956903 / 1036999407 : ℚ)⟩,
  ⟨609390, 163146, (360536629831160055335 / 1036999407 : ℚ)⟩,
  ⟨613970, 163146, (364236968803279586855 / 1036999407 : ℚ)⟩,
  ⟨681915, 163146, (419132063008664208935 / 1036999407 : ℚ)⟩,
  ⟨712572, 164376, (442907144871668893223 / 1036999407 : ℚ)⟩,
  ⟨722629, 164376, (451032539859137480231 / 1036999407 : ℚ)⟩,
  ⟨734678, 164376, (460767339919196046887 / 1036999407 : ℚ)⟩,
  ⟨737840, 164376, (463322028091650623015 / 1036999407 : ℚ)⟩,
  ⟨781023, 164376, (498211053819388118567 / 1036999407 : ℚ)⟩
]
private theorem p_27_8_0_0_0_pointwise : p_27_8_0_0_0.Pointwise :=
  pointwise_of_checked p_27_8_0_0_0 p_27_8_0_0_0_chTab p_27_8_0_0_0_chRun p_27_8_0_0_0_frame p_27_8_0_0_0_v0 p_27_8_0_0_0_rest 104274263960587700
    (by decide +kernel) (by decide +kernel) (by rw [p_27_8_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_27_8_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_27_8_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_27_8_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_27_8_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_27_8_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_27_8_0_0_0_valid : p_27_8_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_27_8_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_27_8_0_0_0 _ p_27_8_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_27_8_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_27_8_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_27_8_0_0_0
section Prof_p_31_15_15_0_0
def p_31_15_15_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4934, 46345, 211338],
    ![273, 4934, 46345, 211338],
    ![273, 4934, 46345, 211338],
    ![273, 4655, 43183, 211338],
    ![273, 4655, 43183, 211338],
    ![(479528 / 1849 : ℚ), 4655, 43183, 211338]
  ]
  degreeRates := [220405283, 144982762, 122024567, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 58413618, 83338956, 104773404, 104773404, 119796201, 149130765, 184161120]
  heightRates := [1692654, 2662479, 3209062, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 6906210, 4786922, 3761978, 3761978, 3271396, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5378175024]
  lossCap := 144798105551697532
  prefixCap := 146475258776852174
  degCap := 259
  widCap := 4655

private def p_31_15_15_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_31_15_15_0_0_seedTab (i : ℕ) : Mass := p_31_15_15_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 0) i k = p_31_15_15_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_31_15_15_0_0_seedLimit_eq : p_31_15_15_0_0.seedLimit = (984794429235 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0.history p_31_15_15_0_0_seedTab p_31_15_15_0_0_seedRun]
  decide +kernel

private def p_31_15_15_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_31_15_15_0_0_pointTab (i : ℕ) : Mass := p_31_15_15_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 2) i k = p_31_15_15_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_31_15_15_0_0.cutWeight 2) p_31_15_15_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_31_15_15_0_0_pointLimit_eq : p_31_15_15_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_31_15_15_0_0.cutWeight 2) (fun _ => p_31_15_15_0_0.initialMass) p_31_15_15_0_0_pointTab p_31_15_15_0_0_pointRun]
  decide +kernel

private def p_31_15_15_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1120540458772, 92800271042, 24024175847, 184499286],
  ![1120540458772, 92800271042, 24024175847, 290210211],
  ![1120540458772, 92800271042, 24024175847, 478150238],
  ![1120540458772, 92800271042, 24024175847, 675537243],
  ![1120540458772, 92800271042, 24024175847, 928642053],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1120540458772, 149702401952, 24024175847, 1657087062],
  ![1120540458772, 158663020996, 24024175847, 2557327488],
  ![1138155257435, 330042516830, 24024175847, 2800824986],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4454505450],
  ![4181282100432, 558524262504, 91339495776, 5246466512],
  ![8619707947080, 787893292724, 135157691160, 5246466512],
  ![8619707947080, 787893292724, 135157691160, 5246466512],
  ![9711039441663, 951621405678, 196944954444, 5378175024],
  ![18403482054825, 1340159375595, 288568030275, 5378175024],
  ![92448882240000, 1633171606400, 288568030275, 5378175024]
]
private def p_31_15_15_0_0_chTab (i : ℕ) : Mass := p_31_15_15_0_0_chTabList.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_31_15_15_0_0.chargedWeight i k = p_31_15_15_0_0_chTab i k :=
  running_eq_table_fast 21 p_31_15_15_0_0.chargedWeight p_31_15_15_0_0_chTab (by decide) (by decide +kernel)

private def p_31_15_15_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 92800271042), (95785, 0), (46260, 0), (37697, 0), (26010, 0), (15108, 56902130910), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4934, 137349335646), (4934, 229369030220), (4934, 0), (4655, 163728112954), (4655, 388537969917), (4655, 293012230805)], [(764383, 24024175847), (596992, 0), (469243, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 8897987273), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (46345, 50628040056), (46345, 43818195384), (46345, 0), (43183, 61787263284), (43183, 91623075831), (43183, 0)]⟩
private def p_31_15_15_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_31_15_15_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (39007907853951123209 / 807934273388544 : ℚ), 92800271042⟩,
  ⟨295140, 150874, (116558253821834315303 / 1036999407 : ℚ)⟩,
  ⟨462177, 159513, (244533426858032907815 / 1036999407 : ℚ)⟩,
  ⟨527003, 159513, (296908574064718661159 / 1036999407 : ℚ)⟩,
  ⟨627599, 160351, (377506481309413033511 / 1036999407 : ℚ)⟩,
  ⟨633198, 160351, (382030105306115491367 / 1036999407 : ℚ)⟩,
  ⟨672663, 160351, (413915231405394380327 / 1036999407 : ℚ)⟩,
  ⟨695932, 160351, (432715054012872410663 / 1036999407 : ℚ)⟩,
  ⟨711161, 161048, (444455954873754732071 / 1036999407 : ℚ)⟩,
  ⟨718038, 161048, (450012118871847749159 / 1036999407 : ℚ)⟩,
  ⟨721200, 161048, (452566807044302325287 / 1036999407 : ℚ)⟩,
  ⟨764383, 161048, (487455832772039820839 / 1036999407 : ℚ)⟩
]
private theorem p_31_15_15_0_0_pointwise : p_31_15_15_0_0.Pointwise :=
  pointwise_of_checked p_31_15_15_0_0 p_31_15_15_0_0_chTab p_31_15_15_0_0_chRun p_31_15_15_0_0_frame p_31_15_15_0_0_v0 p_31_15_15_0_0_rest 100703307299537371
    (by decide +kernel) (by decide +kernel) (by rw [p_31_15_15_0_0_seedLimit_eq]; decide +kernel)

private theorem p_31_15_15_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_31_15_15_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_31_15_15_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_31_15_15_0_0.history (i.val + 1) k :=
  history_step_of_fast p_31_15_15_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_31_15_15_0_0_valid : p_31_15_15_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_31_15_15_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_15_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_31_15_15_0_0 _ p_31_15_15_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_31_15_15_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_31_15_15_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_31_15_15_0_0
section Prof_p_22_22_0_0_0
def p_22_22_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [238173101, 155195700, 134703453, 96891412, 68246670, 80755704, 80755704, 79809194, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 69428058, 86441568, 95116842, 95116842, 122733192, 134496756, 180024055]
  heightRates := [1546473, 2482157, 2888002, 4088591, 5887378, 4940417, 4940417, 5002422, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5780246, 4602566, 4163538, 4163538, 3189240, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 153243041743767263
  prefixCap := 154985498452325705
  degCap := 259
  widCap := 4198

private def p_22_22_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_22_22_0_0_0_seedTab (i : ℕ) : Mass := p_22_22_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_22_22_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_22_22_0_0_0.cutWeight 0) i k = p_22_22_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_22_22_0_0_0.cutWeight 0) p_22_22_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_22_22_0_0_0_seedLimit_eq : p_22_22_0_0_0.seedLimit = (1033091219522 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_22_22_0_0_0.cutWeight 0) p_22_22_0_0_0.history p_22_22_0_0_0_seedTab p_22_22_0_0_0_seedRun]
  decide +kernel

private def p_22_22_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_22_22_0_0_0_pointTab (i : ℕ) : Mass := p_22_22_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_22_22_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_22_22_0_0_0.cutWeight 2) i k = p_22_22_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_22_22_0_0_0.cutWeight 2) p_22_22_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_22_22_0_0_0_pointLimit_eq : p_22_22_0_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_22_22_0_0_0.cutWeight 2) (fun _ => p_22_22_0_0_0.initialMass) p_22_22_0_0_0_pointTab p_22_22_0_0_0_pointRun]
  decide +kernel

private def p_22_22_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1409508411718, 100134151796, 25960868009, 168565557],
  ![1409508411718, 100134151796, 25960868009, 270555113],
  ![1409508411718, 100134151796, 25960868009, 430312298],
  ![1409508411718, 100134151796, 25960868009, 609200059],
  ![1409508411718, 100134151796, 25960868009, 877219322],
  ![1409508411718, 161257472104, 25960868009, 1472244266],
  ![1409508411718, 161257472104, 25960868009, 1472244266],
  ![1585170211228, 175575886034, 25960868009, 1472244266],
  ![1585170211228, 196017507909, 25960868009, 1959858158],
  ![1585170211228, 308827238135, 25960868009, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3728258670],
  ![6867609694464, 695871453328, 94739958528, 5044412336],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![14626359957024, 1083329299440, 201773367648, 5370964020],
  ![14626359957024, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_22_22_0_0_0_chTab (i : ℕ) : Mass := p_22_22_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_22_22_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_22_22_0_0_0.chargedWeight i k = p_22_22_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_22_22_0_0_0.chargedWeight p_22_22_0_0_0_chTab (by decide) (by decide +kernel)

private def p_22_22_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 100134151796), (103917, 0), (50245, 0), (40848, 0), (28158, 0), (16338, 61123320308), (16338, 0), (16338, 14318413930), (11689, 20441621875), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4416, 293780250742), (4416, 22018947500), (4416, 0), (4198, 365438898612), (4198, 133363702620), (4198, 428114170415)], [(795023, 25960868009), (596992, 0), (509692, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (109108, 0), (75517, 0), (75517, 14167173983), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (43689, 45677683293), (43689, 27960767652), (43689, 0), (40234, 79072641468), (40234, 58477855212), (40234, 0)]⟩
private def p_22_22_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_22_22_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (56157783997669398491 / 807934273388544 : ℚ), 100134151796⟩,
  ⟨285331, 155772, (104675964463108998695 / 1036999407 : ℚ)⟩,
  ⟨467487, 163903, (6629100713231091035 / 28027011 : ℚ)⟩,
  ⟨557643, 163903, (318116848741167941159 / 1036999407 : ℚ)⟩,
  ⟨651133, 164585, (393099612785811932711 / 1036999407 : ℚ)⟩,
  ⟨653769, 164585, (395229327530464134695 / 1036999407 : ℚ)⟩,
  ⟨685915, 167694, (11315927433158034779 / 28027011 : ℚ)⟩,
  ⟨719506, 167694, (445828635204241868327 / 1036999407 : ℚ)⟩,
  ⟨728432, 167694, (453040256528508012071 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_22_22_0_0_0_pointwise : p_22_22_0_0_0.Pointwise :=
  pointwise_of_checked p_22_22_0_0_0 p_22_22_0_0_0_chTab p_22_22_0_0_0_chRun p_22_22_0_0_0_frame p_22_22_0_0_0_v0 p_22_22_0_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_22_22_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_22_22_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_22_22_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_22_22_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_22_22_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_22_22_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_22_22_0_0_0_valid : p_22_22_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_22_22_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_22_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_22_22_0_0_0 _ p_22_22_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_22_22_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_22_22_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_22_22_0_0_0
section Prof_p_28_20_4_0_0
def p_28_20_4_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [269724362, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 73156126, 54126560, 41686630, 67995016, 67995016, 66575496, 71622354, 64984869, 84128712, 95116842, 95116842, 119263908, 134496756, 180024055]
  heightRates := [1346110, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 5478942, 7473837, 9761160, 5910199, 5910199, 6038926, 5600924, 6190006, 4739995, 4163538, 4163538, 3286285, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 163931195682593168
  prefixCap := 165673652391151610
  degCap := 259
  widCap := 4198

private def p_28_20_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![17744, 1042, 298, 0],
  ![17744, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![70976, 4566, 1290, 0],
  ![70976, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![106464, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_28_20_4_0_0_seedTab (i : ℕ) : Mass := p_28_20_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_20_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_20_4_0_0.cutWeight 0) i k = p_28_20_4_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_28_20_4_0_0.cutWeight 0) p_28_20_4_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_28_20_4_0_0_seedLimit_eq : p_28_20_4_0_0.seedLimit = (1074088846981 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_20_4_0_0.cutWeight 0) p_28_20_4_0_0.history p_28_20_4_0_0_seedTab p_28_20_4_0_0_seedRun]
  decide +kernel

private def p_28_20_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 17744, 1340],
  ![0, 0, 17744, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 70976, 5856],
  ![0, 0, 70976, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 106464, 8784],
  ![0, 0, 502000, 8784]
]
private def p_28_20_4_0_0_pointTab (i : ℕ) : Mass := p_28_20_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_20_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_20_4_0_0.cutWeight 2) i k = p_28_20_4_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_28_20_4_0_0.cutWeight 2) p_28_20_4_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_28_20_4_0_0_pointLimit_eq : p_28_20_4_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_20_4_0_0.cutWeight 2) (fun _ => p_28_20_4_0_0.initialMass) p_28_20_4_0_0_pointTab p_28_20_4_0_0_pointRun]
  decide +kernel

private def p_28_20_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2183418710390, 113931466734, 29399955458, 146725990],
  ![2183418710390, 113931466734, 29399955458, 227888807],
  ![2183418710390, 113931466734, 29399955458, 386305297],
  ![2183418710390, 113931466734, 29399955458, 675537243],
  ![2183418710390, 113931466734, 29399955458, 928642053],
  ![2183418710390, 149702401952, 29399955458, 1602582612],
  ![2183418710390, 149702401952, 29399955458, 1602582612],
  ![2183418710390, 167082447178, 29399955458, 1602582612],
  ![2183418710390, 184306628528, 29399955458, 2047831338],
  ![2183418710390, 318638267050, 29399955458, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3109770988326, 406700353338, 46196418330, 3612595980],
  ![3109770988326, 406700353338, 46196418330, 3992553870],
  ![5971119462912, 657797564960, 92205068352, 5195034520],
  ![6478598342304, 717890400828, 122700726180, 5370964020],
  ![6478598342304, 717890400828, 122700726180, 5370964020],
  ![12697312701312, 1033253239080, 196069864752, 5402652540],
  ![13741264567008, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_28_20_4_0_0_chTab (i : ℕ) : Mass := p_28_20_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_20_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_20_4_0_0.chargedWeight i k = p_28_20_4_0_0_chTab i k :=
  running_eq_table_fast 21 p_28_20_4_0_0.chargedWeight p_28_20_4_0_0_chTab (by decide) (by decide +kernel)

private def p_28_20_4_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 113931466734), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 35770935218), (15108, 0), (15108, 17380045226), (10936, 17224181350), (7704, 134331638522), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 65231750090), (6977, 0), (4416, 251097211622), (4416, 60092835868), (4416, 0), (4198, 315362838252), (4198, 183439762980), (4198, 428114170415)], [(795023, 29399955458), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (109108, 0), (70870, 0), (70870, 7861313310), (70870, 0), (70870, 0), (61642, 8935149562), (61642, 0), (43689, 46008650022), (43689, 30495657828), (43689, 0), (40234, 73369138572), (40234, 64181358108), (40234, 0)]⟩
private def p_28_20_4_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_28_20_4_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (41849976588771156725 / 807934273388544 : ℚ), 113931466734⟩,
  ⟨492817, 164406, (7171224610674804059 / 28027011 : ℚ)⟩,
  ⟨557643, 164406, (317710457801653503527 / 1036999407 : ℚ)⟩,
  ⟨658239, 165133, (398398045750694004263 / 1036999407 : ℚ)⟩,
  ⟨663838, 165133, (402921669747396462119 / 1036999407 : ℚ)⟩,
  ⟨685915, 165133, (420758434700995348007 / 1036999407 : ℚ)⟩,
  ⟨724153, 167694, (449583105772678432295 / 1036999407 : ℚ)⟩,
  ⟨733381, 167694, (457038723247507916327 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_28_20_4_0_0_pointwise : p_28_20_4_0_0.Pointwise :=
  pointwise_of_checked p_28_20_4_0_0 p_28_20_4_0_0_chTab p_28_20_4_0_0_chRun p_28_20_4_0_0_frame p_28_20_4_0_0_v0 p_28_20_4_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_28_20_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_20_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_20_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_20_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_20_4_0_0.history (i.val + 1) k :=
  history_step_of_fast p_28_20_4_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_28_20_4_0_0_valid : p_28_20_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_20_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_20_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_28_20_4_0_0 _ p_28_20_4_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_28_20_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_20_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_20_4_0_0
section Prof_p_30_30_0_0_0
def p_30_30_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [238173101, 155195700, 134703453, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1546473, 2482157, 2888002, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 152986470542763586
  prefixCap := 154728927251322028
  degCap := 259
  widCap := 4198

private def p_30_30_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_30_30_0_0_0_seedTab (i : ℕ) : Mass := p_30_30_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_30_30_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_30_30_0_0_0.cutWeight 0) i k = p_30_30_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_30_30_0_0_0.cutWeight 0) p_30_30_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_30_30_0_0_0_seedLimit_eq : p_30_30_0_0_0.seedLimit = (1018210430648 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_30_30_0_0_0.cutWeight 0) p_30_30_0_0_0.history p_30_30_0_0_0_seedTab p_30_30_0_0_0_seedRun]
  decide +kernel

private def p_30_30_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def p_30_30_0_0_0_pointTab (i : ℕ) : Mass := p_30_30_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_30_30_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_30_30_0_0_0.cutWeight 2) i k = p_30_30_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_30_30_0_0_0.cutWeight 2) p_30_30_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_30_30_0_0_0_pointLimit_eq : p_30_30_0_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_30_30_0_0_0.cutWeight 2) (fun _ => p_30_30_0_0_0.initialMass) p_30_30_0_0_0_pointTab p_30_30_0_0_0_pointRun]
  decide +kernel

private def p_30_30_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1409508411718, 100134151796, 25960868009, 168565557],
  ![1409508411718, 100134151796, 25960868009, 270555113],
  ![1409508411718, 100134151796, 25960868009, 430312298],
  ![1409508411718, 100134151796, 25960868009, 609200059],
  ![1409508411718, 100134151796, 25960868009, 877219322],
  ![1409508411718, 161257472104, 25960868009, 1472244266],
  ![1409508411718, 161257472104, 25960868009, 1472244266],
  ![1409508411718, 161257472104, 25960868009, 1503454166],
  ![1409508411718, 169397855993, 25960868009, 2320875352],
  ![1409508411718, 326998453920, 25960868009, 2767347940],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def p_30_30_0_0_0_chTab (i : ℕ) : Mass := p_30_30_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_30_30_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_30_30_0_0_0.chargedWeight i k = p_30_30_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_30_30_0_0_0.chargedWeight p_30_30_0_0_0_chTab (by decide) (by decide +kernel)

private def p_30_30_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 100134151796), (103917, 0), (50245, 0), (40848, 0), (28158, 0), (16338, 61123320308), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(795023, 25960868009), (596992, 0), (509692, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 8391137807), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def p_30_30_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_30_30_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (56157783997669398491 / 807934273388544 : ℚ), 100134151796⟩,
  ⟨285331, 155772, (104675964463108998695 / 1036999407 : ℚ)⟩,
  ⟨467487, 165152, (244267616482088076839 / 1036999407 : ℚ)⟩,
  ⟨557643, 165152, (317107738833705649703 / 1036999407 : ℚ)⟩,
  ⟨651133, 165946, (392000014239730124327 / 1036999407 : ℚ)⟩,
  ⟨653769, 165946, (394129728984382326311 / 1036999407 : ℚ)⟩,
  ⟨695915, (134613395130984088595 / 807934273388544 : ℚ), 412383063852⟩,
  ⟨726572, 167694, (451537498780005320231 / 1036999407 : ℚ)⟩,
  ⟨736629, 167694, (459662893767473907239 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_30_30_0_0_0_pointwise : p_30_30_0_0_0.Pointwise :=
  pointwise_of_checked p_30_30_0_0_0 p_30_30_0_0_0_chTab p_30_30_0_0_0_chRun p_30_30_0_0_0_frame p_30_30_0_0_0_v0 p_30_30_0_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_30_30_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_30_30_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_30_30_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_30_30_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_30_30_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_30_30_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_30_30_0_0_0_valid : p_30_30_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_30_30_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_30_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_30_30_0_0_0 _ p_30_30_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_30_30_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_30_30_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_30_30_0_0_0
section Prof_p_17_17_16_0_0
def p_17_17_16_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [264043706, 181854249, 164853474, 120412429, 77665318, 99810478, 99810478, 89888280, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 68162430, 82527148, 87954612, 87954612, 118111686, 125229006, 177461700]
  heightRates := [1375190, 2090723, 2321476, 3254158, 5150584, 3965309, 3965309, 4423930, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5895018, 4835159, 4521504, 4521504, 3318516, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 155187000445745271
  prefixCap := 156864153670899913
  degCap := 259
  widCap := 3899

private def p_17_17_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_17_17_16_0_0_seedTab (i : ℕ) : Mass := p_17_17_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 0) i k = p_17_17_16_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_17_17_16_0_0_seedLimit_eq : p_17_17_16_0_0.seedLimit = (1093475763525 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0.history p_17_17_16_0_0_seedTab p_17_17_16_0_0_seedRun]
  decide +kernel

private def p_17_17_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_17_17_16_0_0_pointTab (i : ℕ) : Mass := p_17_17_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 2) i k = p_17_17_16_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_17_17_16_0_0.cutWeight 2) p_17_17_16_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_17_17_16_0_0_pointLimit_eq : p_17_17_16_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_16_0_0.cutWeight 2) (fun _ => p_17_17_16_0_0.initialMass) p_17_17_16_0_0_pointTab p_17_17_16_0_0_pointRun]
  decide +kernel

private def p_17_17_16_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 345899924],
  ![2137433800070, 111996858742, 28780763954, 484869542],
  ![2137433800070, 111996858742, 28780763954, 767437016],
  ![2137433800070, 188162236292, 29743522444, 1181662082],
  ![2137433800070, 188162236292, 29743522444, 1181662082],
  ![2137433800070, 188162236292, 29743522444, 1212156820],
  ![2137433800070, 196017507909, 29743522444, 1959858158],
  ![2137433800070, 308827238135, 29743522444, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3802286610],
  ![6556616854304, 699397417592, 90449754208, 5299334264],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![14075605843992, 1072254149532, 194175611784, 5832740160],
  ![14075605843992, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_17_17_16_0_0_chTab (i : ℕ) : Mass := p_17_17_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_17_16_0_0.chargedWeight i k = p_17_17_16_0_0_chTab i k :=
  running_eq_table_fast 21 p_17_17_16_0_0.chargedWeight p_17_17_16_0_0_chTab (by decide) (by decide +kernel)

private def p_17_17_16_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (48921, 0), (33662, 0), (19490, 76165377550), (19490, 0), (19490, 0), (11689, 7855271617), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4077, 297306215006), (4077, 0), (4077, 0), (3899, 372856731940), (3899, 60759763062), (3899, 518999755906)], [(764383, 28780763954), (596992, 0), (596992, 0), (392432, 0), (237380, 0), (171633, 962758490), (171633, 0), (167053, 0), (109108, 0), (75517, 0), (75517, 10384519548), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (41299, 41387478973), (41299, 23011695272), (41299, 0), (38465, 80714162304), (38465, 48142514826), (38465, 0)]⟩
private def p_17_17_16_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_17_17_16_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨592750, 157775, (351432018504344552999 / 1036999407 : ℚ)⟩,
  ⟨597330, 157775, (355132357476464084519 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 161905, (425750660576263161383 / 1036999407 : ℚ)⟩,
  ⟨697792, 161905, (432962281900529305127 / 1036999407 : ℚ)⟩,
  ⟨723084, 161905, (453396555543072359975 / 1036999407 : ℚ)⟩,
  ⟨725918, 161905, (455686241273855493671 / 1036999407 : ℚ)⟩,
  ⟨764383, 161905, (486763433099745838631 / 1036999407 : ℚ)⟩
]
private theorem p_17_17_16_0_0_pointwise : p_17_17_16_0_0.Pointwise :=
  pointwise_of_checked p_17_17_16_0_0 p_17_17_16_0_0_chTab p_17_17_16_0_0_chRun p_17_17_16_0_0_frame p_17_17_16_0_0_v0 p_17_17_16_0_0_rest 97244556399543207
    (by decide +kernel) (by decide +kernel) (by rw [p_17_17_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_17_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_17_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_17_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_17_16_0_0.history (i.val + 1) k :=
  history_step_of_fast p_17_17_16_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_17_17_16_0_0_valid : p_17_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_17_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_17_17_16_0_0 _ p_17_17_16_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_17_17_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_17_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_17_16_0_0
section Prof_p_28_16_16_0_0
def p_28_16_16_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [269724362, 181854249, 160127374, 110930016, 73868263, 92128262, 92128262, 83105089, 54126560, 41686630, 67995016, 67995016, 66575496, 71622354, 63719241, 80214292, 87954612, 87954612, 114642402, 125229006, 177461700]
  heightRates := [1346110, 2090723, 2400106, 3548112, 5422306, 4310898, 4310898, 4800818, 7473837, 9761160, 5910199, 5910199, 6038926, 5600924, 6319818, 4974426, 4521504, 4521504, 3419153, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 162451376971398833
  prefixCap := 164193833679957275
  degCap := 259
  widCap := 3899

private def p_28_16_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![70976, 4566, 1290, 0],
  ![70976, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![106464, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_28_16_16_0_0_seedTab (i : ℕ) : Mass := p_28_16_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_16_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_16_16_0_0.cutWeight 0) i k = p_28_16_16_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_28_16_16_0_0.cutWeight 0) p_28_16_16_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_28_16_16_0_0_seedLimit_eq : p_28_16_16_0_0.seedLimit = (1085468615478 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_16_16_0_0.cutWeight 0) p_28_16_16_0_0.history p_28_16_16_0_0_seedTab p_28_16_16_0_0_seedRun]
  decide +kernel

private def p_28_16_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 70976, 5856],
  ![0, 0, 70976, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 106464, 8784],
  ![0, 0, 502000, 8784]
]
private def p_28_16_16_0_0_pointTab (i : ℕ) : Mass := p_28_16_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_16_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_16_16_0_0.cutWeight 2) i k = p_28_16_16_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_28_16_16_0_0.cutWeight 2) p_28_16_16_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_28_16_16_0_0_pointLimit_eq : p_28_16_16_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_16_16_0_0.cutWeight 2) (fun _ => p_28_16_16_0_0.initialMass) p_28_16_16_0_0_pointTab p_28_16_16_0_0_pointRun]
  decide +kernel

private def p_28_16_16_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2183418710390, 113931466734, 29399955458, 146725990],
  ![2183418710390, 113931466734, 29399955458, 227888807],
  ![2183418710390, 113931466734, 29399955458, 357615794],
  ![2183418710390, 113931466734, 29399955458, 528668688],
  ![2183418710390, 113931466734, 29399955458, 807923594],
  ![2183418710390, 177732275084, 29399955458, 1284647604],
  ![2183418710390, 177732275084, 29399955458, 1284647604],
  ![2183418710390, 177732275084, 29399955458, 1315424132],
  ![2183418710390, 184306628528, 29399955458, 2047831338],
  ![2183418710390, 318638267050, 29399955458, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3109770988326, 406700353338, 46196418330, 3612595980],
  ![3109770988326, 406700353338, 46196418330, 4076282610],
  ![5693289588992, 659483455216, 87914864032, 5451970896],
  ![5693289588992, 667646053752, 113461449480, 5832740160],
  ![5693289588992, 667646053752, 113461449480, 5832740160],
  ![12205288686528, 1020917668452, 188472108888, 5832740160],
  ![12205288686528, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_28_16_16_0_0_chTab (i : ℕ) : Mass := p_28_16_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_16_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_16_16_0_0.chargedWeight i k = p_28_16_16_0_0_chTab i k :=
  running_eq_table_fast 21 p_28_16_16_0_0.chargedWeight p_28_16_16_0_0_chTab (by decide) (by decide +kernel)

private def p_28_16_16_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 113931466734), (125143, 0), (60646, 0), (45666, 0), (31443, 0), (18219, 63800808350), (18219, 0), (18219, 0), (10936, 6574353444), (7704, 134331638522), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 65231750090), (6977, 0), (4077, 252783101878), (4077, 8162598536), (4077, 0), (3899, 353271614700), (3899, 112096244142), (3899, 518999755906)], [(795023, 29399955458), (596992, 0), (596992, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (109108, 0), (70870, 0), (70870, 7861313310), (70870, 0), (70870, 0), (61642, 8935149562), (61642, 0), (41299, 41718445702), (41299, 25546585448), (41299, 0), (38465, 75010659408), (38465, 53846017722), (38465, 0)]⟩
private def p_28_16_16_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_28_16_16_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (41849976588771156725 / 807934273388544 : ℚ), 113931466734⟩,
  ⟨428753, 164406, (213575809304604067367 / 1036999407 : ℚ)⟩,
  ⟨557643, 164406, (317710457801653503527 / 1036999407 : ℚ)⟩,
  ⟨634575, 165133, (379279089105227499047 / 1036999407 : ℚ)⟩,
  ⟨638371, 165133, (382346007607010412071 / 1036999407 : ℚ)⟩,
  ⟨685915, 165133, (420758434700995348007 / 1036999407 : ℚ)⟩,
  ⟨724153, 168033, (449309216053999715879 / 1036999407 : ℚ)⟩,
  ⟨733381, 168033, (456764833528829199911 / 1036999407 : ℚ)⟩,
  ⟨753724, 168033, (473200640452372350503 / 1036999407 : ℚ)⟩,
  ⟨756558, 168033, (475490326183155484199 / 1036999407 : ℚ)⟩,
  ⟨795023, 168033, (506567518009045829159 / 1036999407 : ℚ)⟩
]
private theorem p_28_16_16_0_0_pointwise : p_28_16_16_0_0.Pointwise :=
  pointwise_of_checked p_28_16_16_0_0 p_28_16_16_0_0_chTab p_28_16_16_0_0_chRun p_28_16_16_0_0_frame p_28_16_16_0_0_v0 p_28_16_16_0_0_rest 103928418574568742
    (by decide +kernel) (by decide +kernel) (by rw [p_28_16_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_16_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_16_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_16_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_16_16_0_0.history (i.val + 1) k :=
  history_step_of_fast p_28_16_16_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_28_16_16_0_0_valid : p_28_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_16_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_16_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_28_16_16_0_0 _ p_28_16_16_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_28_16_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_16_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_16_16_0_0
section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [220405283, 144982762, 122024567, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 55215423, 74534800, 87954612, 87954612, 107707929, 125229006, 177461700]
  heightRates := [1692654, 2662479, 3209062, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7318558, 5369295, 4521504, 4521504, 3660040, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 140474492041370660
  prefixCap := 142151645266525302
  degCap := 259
  widCap := 3899

private def p_31_31_31_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := p_31_31_31_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (965453554239 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]
  decide +kernel

private def p_31_31_31_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := p_31_31_31_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]
  decide +kernel

private def p_31_31_31_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1120540458772, 92800271042, 24024175847, 184499286],
  ![1120540458772, 92800271042, 24024175847, 290210211],
  ![1120540458772, 92800271042, 24024175847, 478150238],
  ![1120540458772, 92800271042, 24024175847, 675537243],
  ![1120540458772, 92800271042, 24024175847, 928642053],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1120540458772, 149702401952, 24024175847, 1657087062],
  ![1120540458772, 158663020996, 24024175847, 2557327488],
  ![1138155257435, 330042516830, 24024175847, 2800824986],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4720469910],
  ![3739559985600, 554111204740, 81690140800, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![8731127848527, 913860255690, 177071835276, 6017105760],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_31_31_31_0_0_chTab (i : ℕ) : Mass := p_31_31_31_0_0_chTabList.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_31_31_31_0_0.chargedWeight i k = p_31_31_31_0_0_chTab i k :=
  running_eq_table_fast 21 p_31_31_31_0_0.chargedWeight p_31_31_31_0_0_chTab (by decide) (by decide +kernel)

private def p_31_31_31_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 92800271042), (95785, 0), (46260, 0), (37697, 0), (26010, 0), (15108, 56902130910), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4077, 132936277882), (4077, 113534849012), (4077, 0), (3899, 246214201938), (3899, 219153656904), (3899, 518999755906)], [(764383, 24024175847), (596992, 0), (469243, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 8897987273), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (41299, 40978685080), (41299, 31771308680), (41299, 0), (38465, 63610385796), (38465, 65246291334), (38465, 0)]⟩
private def p_31_31_31_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_31_31_31_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (39007907853951123209 / 807934273388544 : ℚ), 92800271042⟩,
  ⟨295140, 150874, (116558253821834315303 / 1036999407 : ℚ)⟩,
  ⟨462177, 159513, (244533426858032907815 / 1036999407 : ℚ)⟩,
  ⟨527003, 159513, (296908574064718661159 / 1036999407 : ℚ)⟩,
  ⟨627599, 160351, (377506481309413033511 / 1036999407 : ℚ)⟩,
  ⟨633198, 160351, (382030105306115491367 / 1036999407 : ℚ)⟩,
  ⟨672663, 160351, (413915231405394380327 / 1036999407 : ℚ)⟩,
  ⟨695932, 160351, (432715054012872410663 / 1036999407 : ℚ)⟩,
  ⟨711161, 161905, (443763555201460749863 / 1036999407 : ℚ)⟩,
  ⟨723084, 161905, (453396555543072359975 / 1036999407 : ℚ)⟩,
  ⟨725918, 161905, (455686241273855493671 / 1036999407 : ℚ)⟩,
  ⟨764383, 161905, (486763433099745838631 / 1036999407 : ℚ)⟩
]
private theorem p_31_31_31_0_0_pointwise : p_31_31_31_0_0.Pointwise :=
  pointwise_of_checked p_31_31_31_0_0 p_31_31_31_0_0_chTab p_31_31_31_0_0_chRun p_31_31_31_0_0_frame p_31_31_31_0_0_v0 p_31_31_31_0_0_rest 97238904656779687
    (by decide +kernel) (by decide +kernel) (by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel)

private theorem p_31_31_31_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_31_31_31_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_31_31_31_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_31_31_31_0_0.history (i.val + 1) k :=
  history_step_of_fast p_31_31_31_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_31_31_31_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_31_31_31_0_0 _ p_31_31_31_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_31_31_31_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_31_31_31_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_31_31_31_0_0
section Prof_pk1_28_28_0
def pk1_28_28_0 : Profile where
  helperShape := ![⟨354, 491, 109, 8095⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14961, 181374, 839165, 4642643],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [281863148, 181854249, 153130074, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1283969, 2090723, 2516523, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 176733366034475971
  prefixCap := 178569910412176592
  degCap := 259
  widCap := 4198

private def pk1_28_28_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def pk1_28_28_0_seedTab (i : ℕ) : Mass := pk1_28_28_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_28_28_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_0.cutWeight 0) i k = pk1_28_28_0_seedTab i k :=
  running_eq_table_fast 21 (pk1_28_28_0.cutWeight 0) pk1_28_28_0_seedTab (by decide) (by decide +kernel)
private theorem pk1_28_28_0_seedLimit_eq : pk1_28_28_0.seedLimit = (1092845241688 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_28_28_0.cutWeight 0) pk1_28_28_0.history pk1_28_28_0_seedTab pk1_28_28_0_seedRun]
  decide +kernel

private def pk1_28_28_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def pk1_28_28_0_pointTab (i : ℕ) : Mass := pk1_28_28_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_28_28_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_0.cutWeight 2) i k = pk1_28_28_0_pointTab i k :=
  running_eq_table_fast 21 (pk1_28_28_0.cutWeight 2) pk1_28_28_0_pointTab (by decide) (by decide +kernel)
private theorem pk1_28_28_0_pointLimit_eq : pk1_28_28_0.pointLimit = 462041806112 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_28_28_0.cutWeight 2) (fun _ => pk1_28_28_0.initialMass) pk1_28_28_0_pointTab pk1_28_28_0_pointRun]
  decide +kernel

private def pk1_28_28_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2281682183060, 118065451591, 30723083132, 139952621],
  ![2281682183060, 118065451591, 30723083132, 227888807],
  ![2281682183060, 118065451591, 30723083132, 374961927],
  ![2281682183060, 118065451591, 30723083132, 609200059],
  ![2281682183060, 118065451591, 30723083132, 877219322],
  ![2281682183060, 161257472104, 30723083132, 1472244266],
  ![2281682183060, 161257472104, 30723083132, 1472244266],
  ![2281682183060, 161257472104, 30723083132, 1503454166],
  ![2281682183060, 169397855993, 30723083132, 2320875352],
  ![2281682183060, 326998453920, 30723083132, 2767347940],
  ![2281682183060, 326998453920, 34352005816, 3521327440],
  ![2281682183060, 326998453920, 34352005816, 3521327440],
  ![2281682183060, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def pk1_28_28_0_chTab (i : ℕ) : Mass := pk1_28_28_0_chTabList.getD i (fun _ => 0)
private theorem pk1_28_28_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_28_28_0.chargedWeight i k = pk1_28_28_0_chTab i k :=
  running_eq_table_fast 21 pk1_28_28_0.chargedWeight pk1_28_28_0_chTab (by decide) (by decide +kernel)

private def pk1_28_28_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 181374, 839165, [(181374, 118065451591), (125143, 0), (60646, 0), (40848, 0), (28158, 0), (16338, 43192020513), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(839165, 30723083132), (596992, 0), (596992, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 3628922684), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def pk1_28_28_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def pk1_28_28_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨242173, (36613435719716143087 / 403967136694272 : ℚ), 118065451591⟩,
  ⟨511629, 174416, (272446748069333714471 / 1036999407 : ℚ)⟩,
  ⟨601785, 175210, (344645370607880783399 / 1036999407 : ℚ)⟩,
  ⟨695275, 175210, (420179145826975761959 / 1036999407 : ℚ)⟩,
  ⟨697911, 175210, (422308860571627963943 / 1036999407 : ℚ)⟩,
  ⟨740057, 176958, (454947789347978364455 / 1036999407 : ℚ)⟩,
  ⟨770714, 176958, (479716630367250957863 / 1036999407 : ℚ)⟩,
  ⟨780771, 176958, (487842025354719544871 / 1036999407 : ℚ)⟩,
  ⟨795476, 176958, (499722698844898084391 / 1036999407 : ℚ)⟩,
  ⟨798931, 176958, (502514111759455503911 / 1036999407 : ℚ)⟩,
  ⟨839165, 176958, (535020539314970183207 / 1036999407 : ℚ)⟩
]
private theorem pk1_28_28_0_pointwise : pk1_28_28_0.Pointwise :=
  pointwise_of_checked pk1_28_28_0 pk1_28_28_0_chTab pk1_28_28_0_chRun pk1_28_28_0_frame pk1_28_28_0_v0 pk1_28_28_0_rest 115483301667771648
    (by decide +kernel) (by decide +kernel) (by rw [pk1_28_28_0_seedLimit_eq]; decide +kernel)

private theorem pk1_28_28_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_28_28_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_28_28_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_28_28_0.history (i.val + 1) k :=
  history_step_of_fast pk1_28_28_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem pk1_28_28_0_valid : pk1_28_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_28_28_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_28_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk1_28_28_0 _ pk1_28_28_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk1_28_28_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_28_28_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_28_28_0
section Prof_p_11_11_11_0_0
def p_11_11_11_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 46260, 392432, 2305594],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 4946, 44730, 211338],
    ![273, 4946, 44730, 211338],
    ![(479528 / 1849 : ℚ), 4946, 44730, 211338]
  ]
  degreeRates := [220405283, 144982762, 138323767, 119026048, 77665318, 99810478, 99810478, 80490684, 43555276, 39844399, 60076940, 60076940, 59073500, 63931441, 59641845, 87949496, 112679472, 112679472, 124006899, 157801950, 186497715]
  heightRates := [1692654, 2662479, 2808574, 3292939, 5150584, 3965309, 3965309, 4956164, 9333312, 10221989, 6714625, 6714625, 6830204, 6298053, 6764740, 4521762, 3487341, 3487341, 3153610, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5184534840]
  lossCap := 148576066032638716
  prefixCap := 150253219257793358
  degCap := 259
  widCap := 4946

private def p_11_11_11_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_11_11_11_0_0_seedTab (i : ℕ) : Mass := p_11_11_11_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_11_11_11_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_11_11_11_0_0.cutWeight 0) i k = p_11_11_11_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_11_11_11_0_0.cutWeight 0) p_11_11_11_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_11_11_11_0_0_seedLimit_eq : p_11_11_11_0_0.seedLimit = (1039698975712 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_11_11_11_0_0.cutWeight 0) p_11_11_11_0_0.history p_11_11_11_0_0_seedTab p_11_11_11_0_0_seedRun]
  decide +kernel

private def p_11_11_11_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_11_11_11_0_0_pointTab (i : ℕ) : Mass := p_11_11_11_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_11_11_11_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_11_11_11_0_0.cutWeight 2) i k = p_11_11_11_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_11_11_11_0_0.cutWeight 2) p_11_11_11_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_11_11_11_0_0_pointLimit_eq : p_11_11_11_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_11_11_11_0_0.cutWeight 2) (fun _ => p_11_11_11_0_0.initialMass) p_11_11_11_0_0_pointTab p_11_11_11_0_0_pointRun]
  decide +kernel

private def p_11_11_11_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1120540458772, 92800271042, 24024175847, 184499286],
  ![1120540458772, 92800271042, 24024175847, 290210211],
  ![1467891815404, 101871269895, 24024175847, 418477526],
  ![1467891815404, 101871269895, 24024175847, 490647911],
  ![1467891815404, 101871269895, 24024175847, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1357988936],
  ![2118377585072, 188162236292, 29743522444, 2557327488],
  ![2118377585072, 330042516830, 29743522444, 2800824986],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3742951792],
  ![2917447378594, 433360830405, 41235779445, 4062244185],
  ![2917447378594, 444864477295, 41235779445, 4363257300],
  ![4412602113312, 562832917784, 96392647616, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 966200618700, 203867341956, 5184534840],
  ![21603402558900, 1414661468640, 305346773250, 5184534840],
  ![93621852930000, 1626599967175, 305346773250, 5184534840]
]
private def p_11_11_11_0_0_chTab (i : ℕ) : Mass := p_11_11_11_0_0_chTabList.getD i (fun _ => 0)
private theorem p_11_11_11_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_11_11_11_0_0.chargedWeight i k = p_11_11_11_0_0_chTab i k :=
  running_eq_table_fast 21 p_11_11_11_0_0.chargedWeight p_11_11_11_0_0_chTab (by decide) (by decide +kernel)

private def p_11_11_11_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 92800271042), (95785, 0), (46260, 9070998853), (46260, 0), (33662, 0), (19490, 86290966397), (19490, 0), (19490, 0), (9087, 0), (6469, 141880280538), (6469, 0), (6469, 0), (6469, 0), (5631, 103318313575), (5631, 11503646890), (5263, 117968440489), (5263, 269944189756), (5263, 0), (4946, 133423511160), (4946, 448460849940), (4946, 211938498535)], [(764383, 24024175847), (596992, 0), (469243, 0), (392432, 0), (237380, 0), (171633, 5719346597), (171633, 0), (167053, 0), (91720, 0), (68451, 0), (68451, 3178640676), (68451, 0), (68451, 0), (53222, 8313616325), (53222, 0), (49405, 55156868171), (49405, 48963871264), (49405, 0), (44730, 58510823076), (44730, 101479431294), (44730, 0)]⟩
private def p_11_11_11_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_11_11_11_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (39007907853951123209 / 807934273388544 : ℚ), 92800271042⟩,
  ⟨295140, 146492, (120098621807822915111 / 1036999407 : ℚ)⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 159513, (296908574064718661159 / 1036999407 : ℚ)⟩,
  ⟨592750, 160351, (349350779816095663655 / 1036999407 : ℚ)⟩,
  ⟨597330, 160351, (353051118788215195175 / 1036999407 : ℚ)⟩,
  ⟨672663, 160351, (413915231405394380327 / 1036999407 : ℚ)⟩,
  ⟨695932, 160351, (432715054012872410663 / 1036999407 : ℚ)⟩,
  ⟨711161, 160351, (445019085062306547239 / 1036999407 : ℚ)⟩,
  ⟨714978, 160351, (448102970183830619687 / 1036999407 : ℚ)⟩,
  ⟨719653, 160351, (451880062911922062887 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_11_11_11_0_0_pointwise : p_11_11_11_0_0.Pointwise :=
  pointwise_of_checked p_11_11_11_0_0 p_11_11_11_0_0_chTab p_11_11_11_0_0_chRun p_11_11_11_0_0_frame p_11_11_11_0_0_v0 p_11_11_11_0_0_rest 102118084858932776
    (by decide +kernel) (by decide +kernel) (by rw [p_11_11_11_0_0_seedLimit_eq]; decide +kernel)

private theorem p_11_11_11_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_11_11_11_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_11_11_11_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_11_11_11_0_0.history (i.val + 1) k :=
  history_step_of_fast p_11_11_11_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, none, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_11_11_11_0_0_valid : p_11_11_11_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_11_11_11_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_11_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_11_11_11_0_0 _ p_11_11_11_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_11_11_11_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_11_11_11_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_11_11_11_0_0
end
end Koala6976.Band2351.WideProfiles

end

-- merged module: Band2351_WideProfiles7
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.WideProfiles
open B2351
noncomputable section

open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open B2351.Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6976.Band2351.WideShrink
  (Profile running_eq_table weightedBill_eq_of_table pointwise_of_checked
   pairedCap_le_witness fixedLimit_eq_sumNat rate_spec_of_fast running_eq_table_fast history_step_of_fast)

section Prof_p_15_1_0_0_0
def p_15_1_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [250942034, 170784317, 154068735, 110930016, 73868263, 92128262, 92128262, 83105089, 54126560, 41686630, 67995016, 67995016, 66575496, 72435259, 68145663, 93628988, 112679472, 112679472, 130941372, 157801950, 186497715]
  heightRates := [1442261, 2224300, 2500906, 3548112, 5422306, 4310898, 4310898, 4800818, 7473837, 9761160, 5910199, 5910199, 6038926, 5536273, 5896538, 4235171, 3487341, 3487341, 2970540, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 4883567760]
  lossCap := 156353264007440739
  prefixCap := 158030417232595381
  degCap := 259
  widCap := 4946

private def p_15_1_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_15_1_0_0_0_seedTab (i : ℕ) : Mass := p_15_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_15_1_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_15_1_0_0_0.cutWeight 0) i k = p_15_1_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_15_1_0_0_0.cutWeight 0) p_15_1_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_15_1_0_0_0_seedLimit_eq : p_15_1_0_0_0.seedLimit = (1082436663715 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_15_1_0_0_0.cutWeight 0) p_15_1_0_0_0.history p_15_1_0_0_0_seedTab p_15_1_0_0_0_seedRun]
  decide +kernel

private def p_15_1_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_15_1_0_0_0_pointTab (i : ℕ) : Mass := p_15_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_15_1_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_15_1_0_0_0.cutWeight 2) i k = p_15_1_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_15_1_0_0_0.cutWeight 2) p_15_1_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_15_1_0_0_0_pointLimit_eq : p_15_1_0_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_15_1_0_0_0.cutWeight 2) (fun _ => p_15_1_0_0_0.initialMass) p_15_1_0_0_0_pointTab p_15_1_0_0_0_pointRun]
  decide +kernel

private def p_15_1_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1804524166494, 106231155839, 27352681706, 157206449],
  ![1804524166494, 106231155839, 27352681706, 242448700],
  ![1804524166494, 106231155839, 27352681706, 372634994],
  ![1804524166494, 106231155839, 27352681706, 528668688],
  ![1804524166494, 106231155839, 27352681706, 807923594],
  ![1804524166494, 177732275084, 27454222076, 1284647604],
  ![1804524166494, 177732275084, 27454222076, 1284647604],
  ![1804524166494, 177732275084, 27454222076, 1315424132],
  ![1804524166494, 184306628528, 27454222076, 2047831338],
  ![1804524166494, 318638267050, 27454222076, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3305510609206, 418011978379, 46720742055, 3570896085],
  ![3305510609206, 424659163721, 46720742055, 3803267010],
  ![6645411052288, 658258231056, 102617370848, 4641747416],
  ![10284030050496, 832777107540, 145356518880, 4641747416],
  ![10284030050496, 832777107540, 145356518880, 4641747416],
  ![13940542228608, 1066549632120, 215267615568, 4883567760],
  ![21603402558900, 1414661468640, 305346773250, 4883567760],
  ![93621852930000, 1626599967175, 305346773250, 4883567760]
]
private def p_15_1_0_0_0_chTab (i : ℕ) : Mass := p_15_1_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_15_1_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_15_1_0_0_0.chargedWeight i k = p_15_1_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_15_1_0_0_0.chargedWeight p_15_1_0_0_0_chTab (by decide) (by decide +kernel)

private def p_15_1_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 106231155839), (116329, 0), (56327, 0), (45666, 0), (31443, 0), (18219, 71501119245), (18219, 0), (18219, 0), (10936, 6574353444), (7704, 134331638522), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 76543375131), (6977, 6647185342), (5263, 233599067335), (5263, 174518876484), (5263, 0), (4946, 233772524580), (4946, 348111836520), (4946, 211938498535)], [(764383, 27352681706), (596992, 0), (571432, 0), (366270, 0), (237380, 0), (160448, 101540370), (160448, 0), (156652, 0), (109108, 0), (70870, 0), (70870, 9807046692), (70870, 0), (70870, 0), (61642, 9459473287), (61642, 0), (49405, 55896628793), (49405, 42739148032), (49405, 0), (44730, 69911096688), (44730, 90079157682), (44730, 0)]⟩
private def p_15_1_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_15_1_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (12540044141988403915 / 403967136694272 : ℚ), 106231155839⟩,
  ⟨192951, (22865444155893996235 / 403967136694272 : ℚ), 106231155839⟩,
  ⟨398113, 158278, (193771724395304076839 / 1036999407 : ℚ)⟩,
  ⟨527003, 158278, (297906372892353512999 / 1036999407 : ℚ)⟩,
  ⟨603935, 159005, (592215822398562617 / 1708401 : ℚ)⟩,
  ⟨607731, 159005, (362541922697710421543 / 1036999407 : ℚ)⟩,
  ⟨655275, 159005, (400954349791695357479 / 1036999407 : ℚ)⟩,
  ⟨693513, 159005, (431848140537526502951 / 1036999407 : ℚ)⟩,
  ⟨702741, 159005, (439303758012355986983 / 1036999407 : ℚ)⟩,
  ⟨714978, 160719, (12102855415438476635 / 28027011 : ℚ)⟩,
  ⟨719653, 160719, (451582743099315078695 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_15_1_0_0_0_pointwise : p_15_1_0_0_0.Pointwise :=
  pointwise_of_checked p_15_1_0_0_0 p_15_1_0_0_0_chTab p_15_1_0_0_0_chRun p_15_1_0_0_0_frame p_15_1_0_0_0_v0 p_15_1_0_0_0_rest 102113340286204999
    (by decide +kernel) (by decide +kernel) (by rw [p_15_1_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_15_1_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_15_1_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_15_1_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_15_1_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_15_1_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 21, some 19, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_15_1_0_0_0_valid : p_15_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_15_1_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_1_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_15_1_0_0_0 _ p_15_1_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_15_1_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_15_1_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_15_1_0_0_0
section Prof_p_13_13_4_0_0
def p_13_13_4_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [264043706, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 69120514, 47876759, 40311394, 62686142, 62686142, 61518062, 68484220, 64194624, 90196832, 112679472, 112679472, 125793138, 157801950, 186497715]
  heightRates := [1375190, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 5808135, 8470348, 10099810, 6425780, 6425780, 6548633, 5865837, 6271059, 4408360, 3487341, 3487341, 3103644, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5102390736]
  lossCap := 161005588794973948
  prefixCap := 162682742020128590
  degCap := 259
  widCap := 4946

private def p_13_13_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![14601, 1042, 298, 0],
  ![14601, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_13_13_4_0_0_seedTab (i : ℕ) : Mass := p_13_13_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_13_13_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_13_4_0_0.cutWeight 0) i k = p_13_13_4_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_13_13_4_0_0.cutWeight 0) p_13_13_4_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_13_13_4_0_0_seedLimit_eq : p_13_13_4_0_0.seedLimit = (1075298713853 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_13_13_4_0_0.cutWeight 0) p_13_13_4_0_0.history p_13_13_4_0_0_seedTab p_13_13_4_0_0_seedRun]
  decide +kernel

private def p_13_13_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 14601, 1340],
  ![0, 0, 14601, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_13_13_4_0_0_pointTab (i : ℕ) : Mass := p_13_13_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_13_13_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_13_4_0_0.cutWeight 2) i k = p_13_13_4_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_13_13_4_0_0.cutWeight 2) p_13_13_4_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_13_13_4_0_0_pointLimit_eq : p_13_13_4_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_13_13_4_0_0.cutWeight 2) (fun _ => p_13_13_4_0_0.initialMass) p_13_13_4_0_0_pointTab p_13_13_4_0_0_pointRun]
  decide +kernel

private def p_13_13_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 386305297],
  ![2137433800070, 111996858742, 28780763954, 675537243],
  ![2137433800070, 111996858742, 28780763954, 928642053],
  ![2137433800070, 149702401952, 28780763954, 1602582612],
  ![2137433800070, 149702401952, 28780763954, 1602582612],
  ![2137433800070, 150814670005, 28780763954, 1602582612],
  ![2137433800070, 169397855993, 28780763954, 2320875352],
  ![2137433800070, 326998453920, 28780763954, 2767347940],
  ![2137433800070, 326998453920, 34352005816, 3521327440],
  ![2137433800070, 326998453920, 34352005816, 3521327440],
  ![2137433800070, 326998453920, 34352005816, 3588650884],
  ![3125208895480, 424031079918, 44172321900, 3783464865],
  ![3125208895480, 432729832998, 44172321900, 4044833055],
  ![5267855776128, 602017755680, 98855727872, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![11020233647628, 992692517004, 206803918872, 5102390736],
  ![21603402558900, 1414661468640, 305346773250, 5102390736],
  ![93621852930000, 1626599967175, 305346773250, 5102390736]
]
private def p_13_13_4_0_0_chTab (i : ℕ) : Mass := p_13_13_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_13_13_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_13_13_4_0_0.chargedWeight i k = p_13_13_4_0_0_chTab i k :=
  running_eq_table_fast 21 p_13_13_4_0_0.chargedWeight p_13_13_4_0_0_chTab (by decide) (by decide +kernel)

private def p_13_13_4_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 37705543210), (15108, 0), (15108, 1112268053), (9818, 18583185988), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 97032625998), (6164, 8698753080), (5263, 169287922682), (5263, 230759351860), (5263, 0), (4946, 159915409464), (4946, 421968951636), (4946, 211938498535)], [(764383, 28780763954), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (99108, 0), (68451, 0), (68451, 5571241862), (68451, 0), (68451, 0), (58394, 9820316084), (58394, 0), (49405, 54683405972), (49405, 46500791008), (49405, 0), (44730, 61447399992), (44730, 98542854378), (44730, 0)]⟩
private def p_13_13_4_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_13_13_4_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨462177, 159024, (244928506717719905831 / 1036999407 : ℚ)⟩,
  ⟨527003, 159024, (297303653924405659175 / 1036999407 : ℚ)⟩,
  ⟨627599, 159818, (377937110277129127463 / 1036999407 : ℚ)⟩,
  ⟨633198, 159818, (382460734273831585319 / 1036999407 : ℚ)⟩,
  ⟨665275, 159818, (408376841961315911207 / 1036999407 : ℚ)⟩,
  ⟨695932, 159818, (433145682980588504615 / 1036999407 : ℚ)⟩,
  ⟨705989, 159818, (441271077968057091623 / 1036999407 : ℚ)⟩,
  ⟨714978, 159818, (448533599151546713639 / 1036999407 : ℚ)⟩,
  ⟨719653, 160719, (451582743099315078695 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_13_13_4_0_0_pointwise : p_13_13_4_0_0.Pointwise :=
  pointwise_of_checked p_13_13_4_0_0 p_13_13_4_0_0_chTab p_13_13_4_0_0_chRun p_13_13_4_0_0_frame p_13_13_4_0_0_v0 p_13_13_4_0_0_rest 102113836362534311
    (by decide +kernel) (by decide +kernel) (by rw [p_13_13_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_13_13_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_13_13_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_13_13_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_13_13_4_0_0.history (i.val + 1) k :=
  history_step_of_fast p_13_13_4_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_13_13_4_0_0_valid : p_13_13_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_13_13_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_13_13_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_13_13_4_0_0 _ p_13_13_4_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_13_13_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_13_13_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_13_13_4_0_0
section Prof_p_13_12_12_0_0
def p_13_12_12_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 4946, 44730, 211338],
    ![273, 4946, 44730, 211338],
    ![(479528 / 1849 : ℚ), 4946, 44730, 211338]
  ]
  degreeRates := [267128762, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63931441, 59641845, 87949496, 112679472, 112679472, 124006899, 157801950, 186497715]
  heightRates := [1359397, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6298053, 6764740, 4521762, 3487341, 3487341, 3153610, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5184534840]
  lossCap := 164872617413390707
  prefixCap := 166585235715694149
  degCap := 259
  widCap := 4946

private def p_13_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_13_12_12_0_0_seedTab (i : ℕ) : Mass := p_13_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 0) i k = p_13_12_12_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_13_12_12_0_0_seedLimit_eq : p_13_12_12_0_0.seedLimit = (1077206255042 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0.history p_13_12_12_0_0_seedTab p_13_12_12_0_0_seedRun]
  decide +kernel

private def p_13_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_13_12_12_0_0_pointTab (i : ℕ) : Mass := p_13_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 2) i k = p_13_12_12_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_13_12_12_0_0.cutWeight 2) p_13_12_12_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_13_12_12_0_0_pointLimit_eq : p_13_12_12_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_13_12_12_0_0.cutWeight 2) (fun _ => p_13_12_12_0_0.initialMass) p_13_12_12_0_0_pointTab p_13_12_12_0_0_pointRun]
  decide +kernel

private def p_13_12_12_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2162407328390, 113047505799, 29117035058, 148174273],
  ![2162407328390, 113047505799, 29117035058, 227888807],
  ![2162407328390, 113047505799, 29117035058, 386305297],
  ![2162407328390, 113047505799, 29117035058, 675537243],
  ![2162407328390, 113047505799, 29117035058, 928642053],
  ![2162407328390, 149702401952, 29117035058, 1602582612],
  ![2162407328390, 149702401952, 29117035058, 1602582612],
  ![2162407328390, 149702401952, 29117035058, 1657087062],
  ![2162407328390, 158663020996, 29117035058, 2557327488],
  ![2162407328390, 330042516830, 29117035058, 2800824986],
  ![2162407328390, 330042516830, 32922163120, 3679614500],
  ![2162407328390, 330042516830, 32922163120, 3679614500],
  ![2162407328390, 330042516830, 32922163120, 3742951792],
  ![2917447378594, 433360830405, 41235779445, 4062244185],
  ![2917447378594, 444864477295, 41235779445, 4363257300],
  ![4412602113312, 562832917784, 96392647616, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 966200618700, 203867341956, 5184534840],
  ![21603402558900, 1414661468640, 305346773250, 5184534840],
  ![93621852930000, 1626599967175, 305346773250, 5184534840]
]
private def p_13_12_12_0_0_chTab (i : ℕ) : Mass := p_13_12_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_13_12_12_0_0.chargedWeight i k = p_13_12_12_0_0_chTab i k :=
  running_eq_table_fast 21 p_13_12_12_0_0.chargedWeight p_13_12_12_0_0_chTab (by decide) (by decide +kernel)

private def p_13_12_12_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 113047505799), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 36654896153), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 103318313575), (5631, 11503646890), (5263, 117968440489), (5263, 269944189756), (5263, 0), (4946, 133423511160), (4946, 448460849940), (4946, 211938498535)], [(781023, 29117035058), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 3805128062), (68451, 0), (68451, 0), (53222, 8313616325), (53222, 0), (49405, 55156868171), (49405, 48963871264), (49405, 0), (44730, 58510823076), (44730, 101479431294), (44730, 0)]⟩
private def p_13_12_12_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_13_12_12_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (15727781863368853135 / 403967136694272 : ℚ), 113047505799⟩,
  ⟨478817, 162841, (255288647905381205543 / 1036999407 : ℚ)⟩,
  ⟨543643, 162841, (307663795112066958887 / 1036999407 : ℚ)⟩,
  ⟨644239, 163679, (388261702356761331239 / 1036999407 : ℚ)⟩,
  ⟨649838, 163679, (392785326353463789095 / 1036999407 : ℚ)⟩,
  ⟨689303, 163679, (424670452452742678055 / 1036999407 : ℚ)⟩,
  ⟨712572, 163679, (443470275060220708391 / 1036999407 : ℚ)⟩,
  ⟨727801, 163679, (455774306109654844967 / 1036999407 : ℚ)⟩,
  ⟨731618, 163679, (458858191231178917415 / 1036999407 : ℚ)⟩,
  ⟨736293, 164047, (462337964146663376423 / 1036999407 : ℚ)⟩,
  ⟨781023, 164047, (498476864195332949543 / 1036999407 : ℚ)⟩
]
private theorem p_13_12_12_0_0_pointwise : p_13_12_12_0_0.Pointwise :=
  pointwise_of_checked p_13_12_12_0_0 p_13_12_12_0_0_chTab p_13_12_12_0_0_chRun p_13_12_12_0_0_frame p_13_12_12_0_0_v0 p_13_12_12_0_0_rest 105673878310949636
    (by decide +kernel) (by decide +kernel) (by rw [p_13_12_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_13_12_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_13_12_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_13_12_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_13_12_12_0_0.history (i.val + 1) k :=
  history_step_of_fast p_13_12_12_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_13_12_12_0_0_valid : p_13_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_13_12_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_13_12_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_13_12_12_0_0 _ p_13_12_12_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_13_12_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_13_12_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_13_12_12_0_0
section Prof_p_23_4_0_0_0
def p_23_4_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [254027090, 170784317, 147071435, 96891412, 68246670, 80755704, 80755704, 79809194, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 71360625, 91331304, 104773404, 104773404, 130199958, 149130765, 184161120]
  heightRates := [1426468, 2224300, 2617324, 4088591, 5887378, 4940417, 4940417, 5002422, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5621740, 4351114, 3761978, 3761978, 2986806, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 4998224970]
  lossCap := 158525818016661902
  prefixCap := 160238436318965344
  degCap := 259
  widCap := 4655

private def p_23_4_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_23_4_0_0_0_seedTab (i : ℕ) : Mass := p_23_4_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_23_4_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_23_4_0_0_0.cutWeight 0) i k = p_23_4_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_23_4_0_0_0.cutWeight 0) p_23_4_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_23_4_0_0_0_seedLimit_eq : p_23_4_0_0_0.seedLimit = (1069614822877 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_23_4_0_0_0.cutWeight 0) p_23_4_0_0_0.history p_23_4_0_0_0_seedTab p_23_4_0_0_0_seedRun]
  decide +kernel

private def p_23_4_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_23_4_0_0_0_pointTab (i : ℕ) : Mass := p_23_4_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_23_4_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_23_4_0_0_0.cutWeight 2) i k = p_23_4_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_23_4_0_0_0.cutWeight 2) p_23_4_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_23_4_0_0_0_pointLimit_eq : p_23_4_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_23_4_0_0_0.cutWeight 2) (fun _ => p_23_4_0_0_0.initialMass) p_23_4_0_0_0_pointTab p_23_4_0_0_0_pointRun]
  decide +kernel

private def p_23_4_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1826708804190, 107296079768, 27688952810, 155485012],
  ![1826708804190, 107296079768, 27688952810, 242448700],
  ![1826708804190, 107296079768, 27688952810, 389981276],
  ![1826708804190, 107296079768, 27688952810, 609200059],
  ![1826708804190, 107296079768, 27688952810, 877219322],
  ![1826708804190, 161257472104, 27688952810, 1472244266],
  ![1826708804190, 161257472104, 27688952810, 1472244266],
  ![1826708804190, 175575886034, 27688952810, 1472244266],
  ![1826708804190, 196017507909, 27688952810, 1959858158],
  ![1826708804190, 308827238135, 27688952810, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3626022300],
  ![7256089440192, 694572886352, 100099109184, 4768820944],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![15516189394776, 1101989403972, 214048730952, 4910309064],
  ![18403482054825, 1340159375595, 288568030275, 4998224970],
  ![92448882240000, 1633171606400, 288568030275, 4998224970]
]
private def p_23_4_0_0_0_chTab (i : ℕ) : Mass := p_23_4_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_23_4_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_23_4_0_0_0.chargedWeight i k = p_23_4_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_23_4_0_0_0.chargedWeight p_23_4_0_0_0_chTab (by decide) (by decide +kernel)

private def p_23_4_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 107296079768), (116329, 0), (56327, 0), (40848, 0), (28158, 0), (16338, 53961392336), (16338, 0), (16338, 14318413930), (11689, 20441621875), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4934, 292481683766), (4934, 93320406372), (4934, 0), (4655, 314096111248), (4655, 238169971623), (4655, 293012230805)], [(781023, 27688952810), (596992, 0), (571432, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (109108, 0), (75517, 0), (75517, 12439089182), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (46345, 51036833949), (46345, 35058581976), (46345, 0), (43183, 78891039792), (43183, 74519299323), (43183, 0)]⟩
private def p_23_4_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_23_4_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (37419789110289069887 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨209591, (58070589138100254527 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨453487, 161103, (236227862527598675495 / 1036999407 : ℚ)⟩,
  ⟨543643, 161103, (309067984879216248359 / 1036999407 : ℚ)⟩,
  ⟨637133, 161785, (384050748923860239911 / 1036999407 : ℚ)⟩,
  ⟨639769, 161785, (386180463668512441895 / 1036999407 : ℚ)⟩,
  ⟨671915, 161785, (412152318820860577319 / 1036999407 : ℚ)⟩,
  ⟨705506, 164376, (437198281295905441319 / 1036999407 : ℚ)⟩,
  ⟨714432, 164376, (444409902620171585063 / 1036999407 : ℚ)⟩,
  ⟨734678, 164376, (460767339919196046887 / 1036999407 : ℚ)⟩,
  ⟨737840, 164376, (463322028091650623015 / 1036999407 : ℚ)⟩,
  ⟨781023, 164376, (498211053819388118567 / 1036999407 : ℚ)⟩
]
private theorem p_23_4_0_0_0_pointwise : p_23_4_0_0_0.Pointwise :=
  pointwise_of_checked p_23_4_0_0_0 p_23_4_0_0_0_chTab p_23_4_0_0_0_chRun p_23_4_0_0_0_frame p_23_4_0_0_0_v0 p_23_4_0_0_0_rest 104274263960587700
    (by decide +kernel) (by decide +kernel) (by rw [p_23_4_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_23_4_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_23_4_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_23_4_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_23_4_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_23_4_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_23_4_0_0_0_valid : p_23_4_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_23_4_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_4_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_23_4_0_0_0 _ p_23_4_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_23_4_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_23_4_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_23_4_0_0_0
section Prof_p_31_0_0_0_0
def p_31_0_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [254027090, 170784317, 154068735, 110930016, 73868263, 92128262, 92128262, 83105089, 54126560, 41686630, 67995016, 67995016, 66575496, 71622354, 66917436, 89018448, 104773404, 104773404, 126730674, 149130765, 184161120]
  heightRates := [1426468, 2224300, 2500906, 3548112, 5422306, 4310898, 4310898, 4800818, 7473837, 9761160, 5910199, 5910199, 6038926, 5600924, 6007918, 4467822, 3761978, 3761978, 3077419, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5059276836]
  lossCap := 158521448534747214
  prefixCap := 160234066837050656
  degCap := 259
  widCap := 4655

private def p_31_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_31_0_0_0_0_seedTab (i : ℕ) : Mass := p_31_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 0) i k = p_31_0_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_31_0_0_0_0_seedLimit_eq : p_31_0_0_0_0.seedLimit = (1079303649441 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0.history p_31_0_0_0_0_seedTab p_31_0_0_0_0_seedRun]
  decide +kernel

private def p_31_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_31_0_0_0_0_pointTab (i : ℕ) : Mass := p_31_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 2) i k = p_31_0_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_31_0_0_0_0.cutWeight 2) p_31_0_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_31_0_0_0_0_pointLimit_eq : p_31_0_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_31_0_0_0_0.cutWeight 2) (fun _ => p_31_0_0_0_0.initialMass) p_31_0_0_0_0_pointTab p_31_0_0_0_0_pointRun]
  decide +kernel

private def p_31_0_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1826708804190, 107296079768, 27688952810, 155485012],
  ![1826708804190, 107296079768, 27688952810, 242448700],
  ![1826708804190, 107296079768, 27688952810, 372634994],
  ![1826708804190, 107296079768, 27688952810, 528668688],
  ![1826708804190, 107296079768, 27688952810, 807923594],
  ![1826708804190, 177732275084, 27688952810, 1284647604],
  ![1826708804190, 177732275084, 27688952810, 1284647604],
  ![1826708804190, 177732275084, 27688952810, 1315424132],
  ![1826708804190, 184306628528, 27688952810, 2047831338],
  ![1826708804190, 318638267050, 27688952810, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3109770988326, 406700353338, 46196418330, 3612595980],
  ![3109770988326, 406700353338, 46196418330, 3875107110],
  ![6318173365248, 657158605632, 97564219008, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![13492254476736, 1053801098436, 208345228056, 5059276836],
  ![18403482054825, 1340159375595, 288568030275, 5059276836],
  ![92448882240000, 1633171606400, 288568030275, 5059276836]
]
private def p_31_0_0_0_0_chTab (i : ℕ) : Mass := p_31_0_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_31_0_0_0_0.chargedWeight i k = p_31_0_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_31_0_0_0_0.chargedWeight p_31_0_0_0_0_chTab (by decide) (by decide +kernel)

private def p_31_0_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 107296079768), (116329, 0), (56327, 0), (45666, 0), (31443, 0), (18219, 70436195316), (18219, 0), (18219, 0), (10936, 6574353444), (7704, 134331638522), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 65231750090), (6977, 0), (4934, 250458252294), (4934, 130734687092), (4934, 0), (4655, 265907805712), (4655, 286358277159), (4655, 293012230805)], [(781023, 27688952810), (596992, 0), (571432, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (109108, 0), (70870, 0), (70870, 9572315958), (70870, 0), (70870, 0), (61642, 8935149562), (61642, 0), (46345, 51367800678), (46345, 37593472152), (46345, 0), (43183, 73187536896), (43183, 80222802219), (43183, 0)]⟩
private def p_31_0_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_31_0_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (37419789110289069887 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨209591, (58070589138100254527 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨414753, 161606, (204526945442652374567 / 1036999407 : ℚ)⟩,
  ⟨543643, 161606, (308661593939701810727 / 1036999407 : ℚ)⟩,
  ⟨620575, 162333, (370230225243275806247 / 1036999407 : ℚ)⟩,
  ⟨624371, 162333, (373297143745058719271 / 1036999407 : ℚ)⟩,
  ⟨671915, 162333, (411709570839043655207 / 1036999407 : ℚ)⟩,
  ⟨710153, 164376, (440952751864342005287 / 1036999407 : ℚ)⟩,
  ⟨719381, 164376, (448408369339171489319 / 1036999407 : ℚ)⟩,
  ⟨734678, 164376, (460767339919196046887 / 1036999407 : ℚ)⟩,
  ⟨737840, 164376, (463322028091650623015 / 1036999407 : ℚ)⟩,
  ⟨781023, 164376, (498211053819388118567 / 1036999407 : ℚ)⟩
]
private theorem p_31_0_0_0_0_pointwise : p_31_0_0_0_0.Pointwise :=
  pointwise_of_checked p_31_0_0_0_0 p_31_0_0_0_0_chTab p_31_0_0_0_0_chRun p_31_0_0_0_0_frame p_31_0_0_0_0_v0 p_31_0_0_0_0_rest 104274263960587700
    (by decide +kernel) (by decide +kernel) (by rw [p_31_0_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_31_0_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_31_0_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_31_0_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_31_0_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_31_0_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_31_0_0_0_0_valid : p_31_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_31_0_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_0_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_31_0_0_0_0 _ p_31_0_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_31_0_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_31_0_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_31_0_0_0_0
section Prof_p_29_8_0_0_0
def p_29_8_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4934, 46345, 239725],
    ![273, 4934, 46345, 239725],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [267128762, 181854249, 160127374, 110930016, 73868263, 92128262, 92128262, 79069477, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 62966397, 85586292, 104773404, 104773404, 121582440, 149130765, 184161120]
  heightRates := [1359397, 2090723, 2400106, 3548112, 5422306, 4310898, 4310898, 5053543, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6397035, 4653386, 3761978, 3761978, 3221429, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5296029276]
  lossCap := 163324523730956297
  prefixCap := 165037142033259739
  degCap := 259
  widCap := 4655

private def p_29_8_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_29_8_0_0_0_seedTab (i : ℕ) : Mass := p_29_8_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_8_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_8_0_0_0.cutWeight 0) i k = p_29_8_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_29_8_0_0_0.cutWeight 0) p_29_8_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_29_8_0_0_0_seedLimit_eq : p_29_8_0_0_0.seedLimit = (1095626972751 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_8_0_0_0.cutWeight 0) p_29_8_0_0_0.history p_29_8_0_0_0_seedTab p_29_8_0_0_0_seedRun]
  decide +kernel

private def p_29_8_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_29_8_0_0_0_pointTab (i : ℕ) : Mass := p_29_8_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_8_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_8_0_0_0.cutWeight 2) i k = p_29_8_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_29_8_0_0_0.cutWeight 2) p_29_8_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_29_8_0_0_0_pointLimit_eq : p_29_8_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_8_0_0_0.cutWeight 2) (fun _ => p_29_8_0_0_0.initialMass) p_29_8_0_0_0_pointTab p_29_8_0_0_0_pointRun]
  decide +kernel

private def p_29_8_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2162407328390, 113047505799, 29117035058, 148174273],
  ![2162407328390, 113047505799, 29117035058, 227888807],
  ![2162407328390, 113047505799, 29117035058, 357615794],
  ![2162407328390, 113047505799, 29117035058, 528668688],
  ![2162407328390, 113047505799, 29117035058, 807923594],
  ![2162407328390, 177732275084, 29117035058, 1284647604],
  ![2162407328390, 177732275084, 29117035058, 1284647604],
  ![2162407328390, 177732275084, 29117035058, 1384670782],
  ![2162407328390, 177732275084, 29117035058, 2320875352],
  ![2162407328390, 326998453920, 29117035058, 2767347940],
  ![2162407328390, 326998453920, 34352005816, 3521327440],
  ![2162407328390, 326998453920, 34352005816, 3521327440],
  ![2162407328390, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4126087575],
  ![4998581797968, 598715991384, 93802576032, 5100111056],
  ![8619707947080, 787893292724, 135157691160, 5100111056],
  ![8619707947080, 787893292724, 135157691160, 5100111056],
  ![10651351238640, 978883890174, 199881531360, 5296029276],
  ![18403482054825, 1340159375595, 288568030275, 5296029276],
  ![92448882240000, 1633171606400, 288568030275, 5296029276]
]
private def p_29_8_0_0_0_chTab (i : ℕ) : Mass := p_29_8_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_8_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_8_0_0_0.chargedWeight i k = p_29_8_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_29_8_0_0_0.chargedWeight p_29_8_0_0_0_chTab (by decide) (by decide +kernel)

private def p_29_8_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 113047505799), (125143, 0), (60646, 0), (45666, 0), (31443, 0), (18219, 64684769285), (18219, 0), (18219, 0), (9818, 0), (6958, 149266178836), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4934, 186332927532), (4934, 189177301340), (4934, 0), (4655, 190990597450), (4655, 361275485421), (4655, 293012230805)], [(781023, 29117035058), (596992, 0), (596992, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (99108, 0), (68451, 0), (68451, 5234970758), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (46345, 50154577857), (46345, 41355115128), (46345, 0), (43183, 64723840200), (43183, 88686498915), (43183, 0)]⟩
private def p_29_8_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_29_8_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (15727781863368853135 / 403967136694272 : ℚ), 113047505799⟩,
  ⟨414753, 162352, (203924226474704520743 / 1036999407 : ℚ)⟩,
  ⟨543643, 162352, (308058874971753956903 / 1036999407 : ℚ)⟩,
  ⟨620575, 163146, (369573374679010919975 / 1036999407 : ℚ)⟩,
  ⟨624371, 163146, (372640293180793832999 / 1036999407 : ℚ)⟩,
  ⟨681915, 163146, (419132063008664208935 / 1036999407 : ℚ)⟩,
  ⟨712572, 164376, (442907144871668893223 / 1036999407 : ℚ)⟩,
  ⟨722629, 164376, (451032539859137480231 / 1036999407 : ℚ)⟩,
  ⟨734678, 164376, (460767339919196046887 / 1036999407 : ℚ)⟩,
  ⟨737840, 164376, (463322028091650623015 / 1036999407 : ℚ)⟩,
  ⟨781023, 164376, (498211053819388118567 / 1036999407 : ℚ)⟩
]
private theorem p_29_8_0_0_0_pointwise : p_29_8_0_0_0.Pointwise :=
  pointwise_of_checked p_29_8_0_0_0 p_29_8_0_0_0_chTab p_29_8_0_0_0_chRun p_29_8_0_0_0_frame p_29_8_0_0_0_v0 p_29_8_0_0_0_rest 104274263960587700
    (by decide +kernel) (by decide +kernel) (by rw [p_29_8_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_8_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_8_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_8_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_8_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_29_8_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_29_8_0_0_0_valid : p_29_8_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_8_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_8_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_29_8_0_0_0 _ p_29_8_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_29_8_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_8_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_8_0_0_0
section Prof_p_19_19_0_0_0
def p_19_19_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [232492445, 155195700, 146426853, 120412429, 77665318, 99810478, 99810478, 89888280, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 69428058, 86441568, 95116842, 95116842, 122733192, 134496756, 180024055]
  heightRates := [1593210, 2482157, 2630796, 3254158, 5150584, 3965309, 3965309, 4423930, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5780246, 4602566, 4163538, 4163538, 3189240, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 147147881627497296
  prefixCap := 148825034852651938
  degCap := 259
  widCap := 4198

private def p_19_19_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_19_19_0_0_0_seedTab (i : ℕ) : Mass := p_19_19_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 0) i k = p_19_19_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_19_19_0_0_0_seedLimit_eq : p_19_19_0_0_0.seedLimit = (1050466329841 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0.history p_19_19_0_0_0_seedTab p_19_19_0_0_0_seedRun]
  decide +kernel

private def p_19_19_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_19_19_0_0_0_pointTab (i : ℕ) : Mass := p_19_19_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 2) i k = p_19_19_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_19_19_0_0_0.cutWeight 2) p_19_19_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_19_19_0_0_0_pointLimit_eq : p_19_19_0_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_0_0_0.cutWeight 2) (fun _ => p_19_19_0_0_0.initialMass) p_19_19_0_0_0_pointTab p_19_19_0_0_0_pointRun]
  decide +kernel

private def p_19_19_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1375890289510, 98240730770, 25341676505, 173659890],
  ![1375890289510, 98240730770, 25341676505, 270555113],
  ![1553881764036, 104206397565, 25341676505, 391988604],
  ![1553881764036, 104206397565, 25341676505, 484869542],
  ![1553881764036, 104206397565, 25341676505, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1212156820],
  ![2118377585072, 196017507909, 29743522444, 1959858158],
  ![2118377585072, 308827238135, 29743522444, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3728258670],
  ![6867609694464, 695871453328, 94739958528, 5044412336],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![14626359957024, 1083329299440, 201773367648, 5370964020],
  ![14626359957024, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_19_19_0_0_0_chTab (i : ℕ) : Mass := p_19_19_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_19_0_0_0.chargedWeight i k = p_19_19_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_19_19_0_0_0.chargedWeight p_19_19_0_0_0_chTab (by decide) (by decide +kernel)

private def p_19_19_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 98240730770), (103917, 0), (50245, 5965666795), (48921, 0), (33662, 0), (19490, 83955838727), (19490, 0), (19490, 0), (11689, 7855271617), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4416, 293780250742), (4416, 22018947500), (4416, 0), (4198, 365438898612), (4198, 133363702620), (4198, 428114170415)], [(764383, 25341676505), (596992, 0), (509692, 0), (392432, 0), (237380, 0), (171633, 4401845939), (171633, 0), (167053, 0), (109108, 0), (75517, 0), (75517, 10384519548), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (43689, 45677683293), (43689, 27960767652), (43689, 0), (40234, 79072641468), (40234, 58477855212), (40234, 0)]⟩
private def p_19_19_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_19_19_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (33366154342207741913 / 807934273388544 : ℚ), 98240730770⟩,
  ⟨254691, (24428105870063260637 / 201983568347136 : ℚ), 104206397565⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨592750, 157775, (351432018504344552999 / 1036999407 : ℚ)⟩,
  ⟨597330, 157775, (355132357476464084519 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 161566, (426024550294941877799 / 1036999407 : ℚ)⟩,
  ⟨697792, 161566, (433236171619208021543 / 1036999407 : ℚ)⟩,
  ⟨720694, 161566, (451739482348352456231 / 1036999407 : ℚ)⟩,
  ⟨724149, 161566, (454530895262909875751 / 1036999407 : ℚ)⟩,
  ⟨764383, 161566, (487037322818424555047 / 1036999407 : ℚ)⟩
]
private theorem p_19_19_0_0_0_pointwise : p_19_19_0_0_0.Pointwise :=
  pointwise_of_checked p_19_19_0_0_0 p_19_19_0_0_0_chTab p_19_19_0_0_0_chRun p_19_19_0_0_0_frame p_19_19_0_0_0_v0 p_19_19_0_0_0_rest 98518752266003526
    (by decide +kernel) (by decide +kernel) (by rw [p_19_19_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_19_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_19_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_19_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_19_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_19_19_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_19_19_0_0_0_valid : p_19_19_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_19_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_19_19_0_0_0 _ p_19_19_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_19_19_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_19_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_19_0_0_0
section Prof_p_22_20_4_0_0
def p_22_20_4_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [256622690, 170784317, 142495635, 87710811, 64570594, 74427944, 74427944, 75875638, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 69428058, 86441568, 95116842, 95116842, 122733192, 134496756, 180024055]
  heightRates := [1413180, 2224300, 2717045, 4533807, 6232497, 5377794, 5377794, 5274267, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5780246, 4602566, 4163538, 4163538, 3189240, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 159204595045071324
  prefixCap := 160947051753629766
  degCap := 259
  widCap := 4198

private def p_22_20_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![7191, 521, 149, 0],
  ![7191, 521, 149, 0],
  ![7191, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_22_20_4_0_0_seedTab (i : ℕ) : Mass := p_22_20_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_22_20_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_22_20_4_0_0.cutWeight 0) i k = p_22_20_4_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_22_20_4_0_0.cutWeight 0) p_22_20_4_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_22_20_4_0_0_seedLimit_eq : p_22_20_4_0_0.seedLimit = (1056935733075 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_22_20_4_0_0.cutWeight 0) p_22_20_4_0_0.history p_22_20_4_0_0_seedTab p_22_20_4_0_0_seedRun]
  decide +kernel

private def p_22_20_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 670],
  ![0, 0, 7191, 670],
  ![0, 0, 7191, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_22_20_4_0_0_pointTab (i : ℕ) : Mass := p_22_20_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_22_20_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_22_20_4_0_0.cutWeight 2) i k = p_22_20_4_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_22_20_4_0_0.cutWeight 2) p_22_20_4_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_22_20_4_0_0_pointLimit_eq : p_22_20_4_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_22_20_4_0_0.cutWeight 2) (fun _ => p_22_20_4_0_0.initialMass) p_22_20_4_0_0_pointTab p_22_20_4_0_0_pointRun]
  decide +kernel

private def p_22_20_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1845373763790, 108192044960, 27971873210, 154036620],
  ![1845373763790, 108192044960, 27971873210, 242448700],
  ![1845373763790, 108192044960, 27971873210, 404839705],
  ![1845373763790, 108192044960, 27971873210, 675537243],
  ![1845373763790, 108192044960, 27971873210, 928642053],
  ![1845373763790, 149702401952, 27971873210, 1602582612],
  ![1845373763790, 149702401952, 27971873210, 1602582612],
  ![1845373763790, 177218725444, 27971873210, 1602582612],
  ![1845373763790, 196017507909, 27971873210, 1959858158],
  ![1845373763790, 308827238135, 27971873210, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3728258670],
  ![6867609694464, 695871453328, 94739958528, 5044412336],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![14626359957024, 1083329299440, 201773367648, 5370964020],
  ![14626359957024, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_22_20_4_0_0_chTab (i : ℕ) : Mass := p_22_20_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_22_20_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_22_20_4_0_0.chargedWeight i k = p_22_20_4_0_0_chTab i k :=
  running_eq_table_fast 21 p_22_20_4_0_0.chargedWeight p_22_20_4_0_0_chTab (by decide) (by decide +kernel)

private def p_22_20_4_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 108192044960), (116329, 0), (56327, 0), (37697, 0), (26010, 0), (15108, 41510356992), (15108, 0), (15108, 27516323492), (11689, 18798782465), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4416, 293780250742), (4416, 22018947500), (4416, 0), (4198, 365438898612), (4198, 133363702620), (4198, 428114170415)], [(795023, 27971873210), (596992, 0), (571432, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (109108, 0), (75517, 0), (75517, 12156168782), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (43689, 45677683293), (43689, 27960767652), (43689, 0), (40234, 79072641468), (40234, 58477855212), (40234, 0)]⟩
private def p_22_20_4_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_22_20_4_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (47801753564932044743 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨223591, (68452553592743229383 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨492817, 163903, (265741701534482187815 / 1036999407 : ℚ)⟩,
  ⟨557643, 163903, (318116848741167941159 / 1036999407 : ℚ)⟩,
  ⟨658239, 164585, (398840793732510926375 / 1036999407 : ℚ)⟩,
  ⟨663838, 164585, (403364417729213384231 / 1036999407 : ℚ)⟩,
  ⟨685915, 167694, (11315927433158034779 / 28027011 : ℚ)⟩,
  ⟨719506, 167694, (445828635204241868327 / 1036999407 : ℚ)⟩,
  ⟨728432, 167694, (453040256528508012071 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_22_20_4_0_0_pointwise : p_22_20_4_0_0.Pointwise :=
  pointwise_of_checked p_22_20_4_0_0 p_22_20_4_0_0_chTab p_22_20_4_0_0_chRun p_22_20_4_0_0_frame p_22_20_4_0_0_v0 p_22_20_4_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_22_20_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_22_20_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_22_20_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_22_20_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_22_20_4_0_0.history (i.val + 1) k :=
  history_step_of_fast p_22_20_4_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_22_20_4_0_0_valid : p_22_20_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_22_20_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_20_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_22_20_4_0_0 _ p_22_20_4_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_22_20_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_22_20_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_22_20_4_0_0
section Prof_p_26_24_0_0_0
def p_26_24_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [256622690, 170784317, 158794835, 120412429, 77665318, 99810478, 99810478, 83133156, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1413180, 2224300, 2422276, 3254158, 5150584, 3965309, 3965309, 4799150, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 159508832274584561
  prefixCap := 161251288983143003
  degCap := 259
  widCap := 4198

private def p_26_24_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_26_24_0_0_0_seedTab (i : ℕ) : Mass := p_26_24_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_26_24_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_26_24_0_0_0.cutWeight 0) i k = p_26_24_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_26_24_0_0_0.cutWeight 0) p_26_24_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_26_24_0_0_0_seedLimit_eq : p_26_24_0_0_0.seedLimit = (1082498398551 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_26_24_0_0_0.cutWeight 0) p_26_24_0_0_0.history p_26_24_0_0_0_seedTab p_26_24_0_0_0_seedRun]
  decide +kernel

private def p_26_24_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def p_26_24_0_0_0_pointTab (i : ℕ) : Mass := p_26_24_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_26_24_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_26_24_0_0_0.cutWeight 2) i k = p_26_24_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_26_24_0_0_0.cutWeight 2) p_26_24_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_26_24_0_0_0_pointLimit_eq : p_26_24_0_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_26_24_0_0_0.cutWeight 2) (fun _ => p_26_24_0_0_0.initialMass) p_26_24_0_0_0_pointTab p_26_24_0_0_0_pointRun]
  decide +kernel

private def p_26_24_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1845373763790, 108192044960, 27971873210, 154036620],
  ![1845373763790, 108192044960, 27971873210, 242448700],
  ![1845373763790, 108437301947, 27971873210, 360919124],
  ![1845373763790, 108437301947, 27971873210, 484869542],
  ![1845373763790, 108437301947, 27971873210, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1314967100],
  ![2118377585072, 188162236292, 29743522444, 2320875352],
  ![2118377585072, 326998453920, 29743522444, 2767347940],
  ![2118377585072, 326998453920, 34352005816, 3521327440],
  ![2118377585072, 326998453920, 34352005816, 3521327440],
  ![2118377585072, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def p_26_24_0_0_0_chTab (i : ℕ) : Mass := p_26_24_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_26_24_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_26_24_0_0_0.chargedWeight i k = p_26_24_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_26_24_0_0_0.chargedWeight p_26_24_0_0_0_chTab (by decide) (by decide +kernel)

private def p_26_24_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 108192044960), (116329, 0), (56327, 245256987), (48921, 0), (33662, 0), (19490, 79724934345), (19490, 0), (19490, 0), (9818, 0), (6958, 138836217628), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(795023, 27971873210), (596992, 0), (571432, 0), (392432, 0), (237380, 0), (171633, 1771649234), (171633, 0), (167053, 0), (99108, 0), (68451, 0), (68451, 4608483372), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def p_26_24_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_26_24_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (47801753564932044743 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨223591, (68452553592743229383 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨402591, (130143747540332065259 / 807934273388544 : ℚ), 188162236292⟩,
  ⟨557643, 165152, (317107738833705649703 / 1036999407 : ℚ)⟩,
  ⟨623390, 165946, (369585493693111748135 / 1036999407 : ℚ)⟩,
  ⟨627970, 165946, (373285832665231279655 / 1036999407 : ℚ)⟩,
  ⟨695915, (134613395130984088595 / 807934273388544 : ℚ), 412383063852⟩,
  ⟨726572, 167694, (451537498780005320231 / 1036999407 : ℚ)⟩,
  ⟨736629, 167694, (459662893767473907239 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_26_24_0_0_0_pointwise : p_26_24_0_0_0.Pointwise :=
  pointwise_of_checked p_26_24_0_0_0 p_26_24_0_0_0_chTab p_26_24_0_0_0_chRun p_26_24_0_0_0_frame p_26_24_0_0_0_v0 p_26_24_0_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_26_24_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_26_24_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_26_24_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_26_24_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_26_24_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_26_24_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_26_24_0_0_0_valid : p_26_24_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_26_24_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_24_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_26_24_0_0_0 _ p_26_24_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_26_24_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_26_24_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_26_24_0_0_0
section Prof_p_31_29_4_0_0
def p_31_29_4_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [250942034, 170784317, 142495635, 87710811, 64570594, 74427944, 74427944, 69120514, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1442261, 2224300, 2717045, 4533807, 6232497, 5377794, 5377794, 5808135, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 151799734545631669
  prefixCap := 153476887770786311
  degCap := 259
  widCap := 4198

private def p_31_29_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![7191, 521, 149, 0],
  ![7191, 521, 149, 0],
  ![7191, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![14601, 1042, 298, 0],
  ![14601, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_31_29_4_0_0_seedTab (i : ℕ) : Mass := p_31_29_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_29_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_29_4_0_0.cutWeight 0) i k = p_31_29_4_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_31_29_4_0_0.cutWeight 0) p_31_29_4_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_31_29_4_0_0_seedLimit_eq : p_31_29_4_0_0.seedLimit = (1030132610691 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_31_29_4_0_0.cutWeight 0) p_31_29_4_0_0.history p_31_29_4_0_0_seedTab p_31_29_4_0_0_seedRun]
  decide +kernel

private def p_31_29_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 670],
  ![0, 0, 7191, 670],
  ![0, 0, 7191, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 14601, 1340],
  ![0, 0, 14601, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def p_31_29_4_0_0_pointTab (i : ℕ) : Mass := p_31_29_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_29_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_29_4_0_0.cutWeight 2) i k = p_31_29_4_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_31_29_4_0_0.cutWeight 2) p_31_29_4_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_31_29_4_0_0_pointLimit_eq : p_31_29_4_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_31_29_4_0_0.cutWeight 2) (fun _ => p_31_29_4_0_0.initialMass) p_31_29_4_0_0_pointTab p_31_29_4_0_0_pointRun]
  decide +kernel

private def p_31_29_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1804524166494, 106231155839, 27352681706, 157206449],
  ![1804524166494, 106231155839, 27352681706, 242448700],
  ![1804524166494, 106231155839, 27352681706, 404839705],
  ![1804524166494, 106231155839, 27352681706, 675537243],
  ![1804524166494, 106231155839, 27352681706, 928642053],
  ![1804524166494, 149702401952, 27352681706, 1602582612],
  ![1804524166494, 149702401952, 27352681706, 1602582612],
  ![1804524166494, 150814670005, 27352681706, 1602582612],
  ![1804524166494, 169397855993, 27352681706, 2320875352],
  ![1804524166494, 326998453920, 27352681706, 2767347940],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def p_31_29_4_0_0_chTab (i : ℕ) : Mass := p_31_29_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_31_29_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_31_29_4_0_0.chargedWeight i k = p_31_29_4_0_0_chTab i k :=
  running_eq_table_fast 21 p_31_29_4_0_0.chargedWeight p_31_29_4_0_0_chTab (by decide) (by decide +kernel)

private def p_31_29_4_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 106231155839), (116329, 0), (56327, 0), (37697, 0), (26010, 0), (15108, 43471246113), (15108, 0), (15108, 1112268053), (9818, 18583185988), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(764383, 27352681706), (596992, 0), (571432, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (99108, 0), (68451, 0), (68451, 6999324110), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def p_31_29_4_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_31_29_4_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (12540044141988403915 / 403967136694272 : ℚ), 106231155839⟩,
  ⟨192951, (22865444155893996235 / 403967136694272 : ℚ), 106231155839⟩,
  ⟨462177, 159024, (244928506717719905831 / 1036999407 : ℚ)⟩,
  ⟨527003, 159024, (297303653924405659175 / 1036999407 : ℚ)⟩,
  ⟨627599, 159818, (377937110277129127463 / 1036999407 : ℚ)⟩,
  ⟨633198, 159818, (382460734273831585319 / 1036999407 : ℚ)⟩,
  ⟨665275, 159818, (408376841961315911207 / 1036999407 : ℚ)⟩,
  ⟨695932, 161566, (431733413870705329703 / 1036999407 : ℚ)⟩,
  ⟨705989, 161566, (439858808858173916711 / 1036999407 : ℚ)⟩,
  ⟨720694, 161566, (451739482348352456231 / 1036999407 : ℚ)⟩,
  ⟨724149, 161566, (454530895262909875751 / 1036999407 : ℚ)⟩,
  ⟨764383, 161566, (487037322818424555047 / 1036999407 : ℚ)⟩
]
private theorem p_31_29_4_0_0_pointwise : p_31_29_4_0_0.Pointwise :=
  pointwise_of_checked p_31_29_4_0_0 p_31_29_4_0_0_chTab p_31_29_4_0_0_chRun p_31_29_4_0_0_frame p_31_29_4_0_0_v0 p_31_29_4_0_0_rest 98518752266003526
    (by decide +kernel) (by decide +kernel) (by rw [p_31_29_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_31_29_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_31_29_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_31_29_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_31_29_4_0_0.history (i.val + 1) k :=
  history_step_of_fast p_31_29_4_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_31_29_4_0_0_valid : p_31_29_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_31_29_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_29_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_31_29_4_0_0 _ p_31_29_4_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_31_29_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_31_29_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_31_29_4_0_0
section Prof_p_18_18_18_0_0
def p_18_18_18_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 46260, 392432, 2305594],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [226085939, 144982762, 138323767, 119026048, 77665318, 99810478, 99810478, 89888280, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 68162430, 82527148, 87954612, 87954612, 118111686, 125229006, 177461700]
  heightRates := [1645918, 2662479, 2808574, 3292939, 5150584, 3965309, 3965309, 4423930, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5895018, 4835159, 4521504, 4521504, 3318516, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 149738353826201294
  prefixCap := 151480810534759736
  degCap := 259
  widCap := 3899

private def p_18_18_18_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_18_18_18_0_0_seedTab (i : ℕ) : Mass := p_18_18_18_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_18_0_0.cutWeight 0) i k = p_18_18_18_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_18_18_18_0_0.cutWeight 0) p_18_18_18_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_18_18_18_0_0_seedLimit_eq : p_18_18_18_0_0.seedLimit = (1033389816381 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_18_0_0.cutWeight 0) p_18_18_18_0_0.history p_18_18_18_0_0_seedTab p_18_18_18_0_0_seedRun]
  decide +kernel

private def p_18_18_18_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_18_18_18_0_0_pointTab (i : ℕ) : Mass := p_18_18_18_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_18_0_0.cutWeight 2) i k = p_18_18_18_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_18_18_18_0_0.cutWeight 2) p_18_18_18_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_18_18_18_0_0_pointLimit_eq : p_18_18_18_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_18_0_0.cutWeight 2) (fun _ => p_18_18_18_0_0.initialMass) p_18_18_18_0_0_pointTab p_18_18_18_0_0_pointRun]
  decide +kernel

private def p_18_18_18_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1149420913876, 94732675810, 24643367351, 179405062],
  ![1149420913876, 94732675810, 24643367351, 290210211],
  ![1467891815404, 101871269895, 24643367351, 418477526],
  ![1467891815404, 101871269895, 24643367351, 490647911],
  ![1467891815404, 101871269895, 24643367351, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1212156820],
  ![2118377585072, 196017507909, 29743522444, 1959858158],
  ![2118377585072, 308827238135, 29743522444, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3802286610],
  ![6556616854304, 699397417592, 90449754208, 5299334264],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![14075605843992, 1072254149532, 194175611784, 5832740160],
  ![14075605843992, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_18_18_18_0_0_chTab (i : ℕ) : Mass := p_18_18_18_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_18_18_0_0.chargedWeight i k = p_18_18_18_0_0_chTab i k :=
  running_eq_table_fast 21 p_18_18_18_0_0.chargedWeight p_18_18_18_0_0_chTab (by decide) (by decide +kernel)

private def p_18_18_18_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 94732675810), (95785, 0), (46260, 7138594085), (46260, 0), (33662, 0), (19490, 86290966397), (19490, 0), (19490, 0), (11689, 7855271617), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4077, 297306215006), (4077, 0), (4077, 0), (3899, 372856731940), (3899, 60759763062), (3899, 518999755906)], [(795023, 24643367351), (596992, 0), (469243, 0), (392432, 0), (237380, 0), (171633, 5100155093), (171633, 0), (167053, 0), (109108, 0), (75517, 0), (75517, 10384519548), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (41299, 41387478973), (41299, 23011695272), (41299, 0), (38465, 80714162304), (38465, 48142514826), (38465, 0)]⟩
private def p_18_18_18_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_18_18_18_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (61759111392076138793 / 807934273388544 : ℚ), 94732675810⟩,
  ⟨325780, 152620, (139902706717122905639 / 1036999407 : ℚ)⟩,
  ⟨402591, 160421, (195658250923666327079 / 1036999407 : ℚ)⟩,
  ⟨557643, 163903, (318116848741167941159 / 1036999407 : ℚ)⟩,
  ⟨623390, 163903, (371236103413644543527 / 1036999407 : ℚ)⟩,
  ⟨627970, 164585, (374385431211313088039 / 1036999407 : ℚ)⟩,
  ⟨685915, 168033, (418415425308168570407 / 1036999407 : ℚ)⟩,
  ⟨719506, 168033, (445554745485563151911 / 1036999407 : ℚ)⟩,
  ⟨728432, 168033, (452766366809829295655 / 1036999407 : ℚ)⟩,
  ⟨753724, 168033, (473200640452372350503 / 1036999407 : ℚ)⟩,
  ⟨756558, 168033, (475490326183155484199 / 1036999407 : ℚ)⟩,
  ⟨795023, 168033, (506567518009045829159 / 1036999407 : ℚ)⟩
]
private theorem p_18_18_18_0_0_pointwise : p_18_18_18_0_0.Pointwise :=
  pointwise_of_checked p_18_18_18_0_0 p_18_18_18_0_0_chTab p_18_18_18_0_0_chRun p_18_18_18_0_0_frame p_18_18_18_0_0_v0 p_18_18_18_0_0_rest 103934070317332262
    (by decide +kernel) (by decide +kernel) (by rw [p_18_18_18_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_18_18_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_18_18_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_18_18_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_18_18_0_0.history (i.val + 1) k :=
  history_step_of_fast p_18_18_18_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, none, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_18_18_18_0_0_valid : p_18_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_18_18_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_18_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_18_18_18_0_0 _ p_18_18_18_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_18_18_18_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_18_18_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_18_18_0_0
section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [269724362, 181854249, 164853474, 120412429, 77665318, 99810478, 99810478, 80490684, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 55215423, 74534800, 87954612, 87954612, 107707929, 125229006, 177461700]
  heightRates := [1346110, 2090723, 2321476, 3254158, 5150584, 3965309, 3965309, 4956164, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7318558, 5369295, 4521504, 4521504, 3660040, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 162404156332953437
  prefixCap := 164146613041511879
  degCap := 259
  widCap := 3899

private def p_24_24_24_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := p_24_24_24_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = (1092613830930 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]
  decide +kernel

private def p_24_24_24_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := p_24_24_24_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]
  decide +kernel

private def p_24_24_24_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2183418710390, 113931466734, 29399955458, 146725990],
  ![2183418710390, 113931466734, 29399955458, 227888807],
  ![2183418710390, 113931466734, 29399955458, 345899924],
  ![2183418710390, 113931466734, 29399955458, 484869542],
  ![2183418710390, 113931466734, 29399955458, 767437016],
  ![2183418710390, 188162236292, 29743522444, 1181662082],
  ![2183418710390, 188162236292, 29743522444, 1181662082],
  ![2183418710390, 188162236292, 29743522444, 1357988936],
  ![2183418710390, 188162236292, 29743522444, 2557327488],
  ![2183418710390, 330042516830, 29743522444, 2800824986],
  ![2183418710390, 330042516830, 32922163120, 3679614500],
  ![2183418710390, 330042516830, 32922163120, 3679614500],
  ![2183418710390, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4720469910],
  ![3739559985600, 554111204740, 81690140800, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![8731127848527, 913860255690, 177071835276, 6017105760],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_24_24_24_0_0_chTab (i : ℕ) : Mass := p_24_24_24_0_0_chTabList.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_24_24_24_0_0.chargedWeight i k = p_24_24_24_0_0_chTab i k :=
  running_eq_table_fast 21 p_24_24_24_0_0.chargedWeight p_24_24_24_0_0_chTab (by decide) (by decide +kernel)

private def p_24_24_24_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 113931466734), (125143, 0), (60646, 0), (48921, 0), (33662, 0), (19490, 74230769558), (19490, 0), (19490, 0), (9087, 0), (6469, 141880280538), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4077, 132936277882), (4077, 113534849012), (4077, 0), (3899, 246214201938), (3899, 219153656904), (3899, 518999755906)], [(795023, 29399955458), (596992, 0), (596992, 0), (392432, 0), (237380, 0), (171633, 343566986), (171633, 0), (167053, 0), (91720, 0), (68451, 0), (68451, 3178640676), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (41299, 40978685080), (41299, 31771308680), (41299, 0), (38465, 63610385796), (38465, 65246291334), (38465, 0)]⟩
private def p_24_24_24_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_24_24_24_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (41849976588771156725 / 807934273388544 : ℚ), 113931466734⟩,
  ⟨402591, (130143747540332065259 / 807934273388544 : ℚ), 188162236292⟩,
  ⟨557643, 165641, (316712658974018651687 / 1036999407 : ℚ)⟩,
  ⟨623390, 166479, (369154864725395654183 / 1036999407 : ℚ)⟩,
  ⟨627970, 166479, (372855203697515185703 / 1036999407 : ℚ)⟩,
  ⟨703303, 166479, (433719316314694370855 / 1036999407 : ℚ)⟩,
  ⟨726572, 168033, (451263609061326603815 / 1036999407 : ℚ)⟩,
  ⟨741801, 168033, (463567640110760740391 / 1036999407 : ℚ)⟩,
  ⟨753724, 168033, (473200640452372350503 / 1036999407 : ℚ)⟩,
  ⟨756558, 168033, (475490326183155484199 / 1036999407 : ℚ)⟩,
  ⟨795023, 168033, (506567518009045829159 / 1036999407 : ℚ)⟩
]
private theorem p_24_24_24_0_0_pointwise : p_24_24_24_0_0.Pointwise :=
  pointwise_of_checked p_24_24_24_0_0 p_24_24_24_0_0_chTab p_24_24_24_0_0_chRun p_24_24_24_0_0_frame p_24_24_24_0_0_v0 p_24_24_24_0_0_rest 103928418574568742
    (by decide +kernel) (by decide +kernel) (by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel)

private theorem p_24_24_24_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_24_24_24_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_24_24_24_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_24_24_24_0_0.history (i.val + 1) k :=
  history_step_of_fast p_24_24_24_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_24_24_24_0_0_valid : p_24_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_24_24_24_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_24_24_24_0_0 _ p_24_24_24_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_24_24_24_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_24_24_24_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_24_24_24_0_0
section Prof_pk1_12_12_12
def pk1_12_12_12 : Profile where
  helperShape := ![⟨354, 491, 109, 8095⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14961, 181374, 839165, 4642643],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 4946, 44730, 211338],
    ![273, 4946, 44730, 211338],
    ![(479528 / 1849 : ℚ), 4946, 44730, 211338]
  ]
  degreeRates := [281863148, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63931441, 59641845, 87949496, 112679472, 112679472, 124006899, 157801950, 186497715]
  heightRates := [1283969, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6298053, 6764740, 4521762, 3487341, 3487341, 3153610, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5184534840]
  lossCap := 180947985899481213
  prefixCap := 182784530277181834
  degCap := 259
  widCap := 4946

private def pk1_12_12_12_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def pk1_12_12_12_seedTab (i : ℕ) : Mass := pk1_12_12_12_seedTabList.getD i (fun _ => 0)
private theorem pk1_12_12_12_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_12.cutWeight 0) i k = pk1_12_12_12_seedTab i k :=
  running_eq_table_fast 21 (pk1_12_12_12.cutWeight 0) pk1_12_12_12_seedTab (by decide) (by decide +kernel)
private theorem pk1_12_12_12_seedLimit_eq : pk1_12_12_12.seedLimit = (1104450134756 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_12_12_12.cutWeight 0) pk1_12_12_12.history pk1_12_12_12_seedTab pk1_12_12_12_seedRun]
  decide +kernel

private def pk1_12_12_12_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def pk1_12_12_12_pointTab (i : ℕ) : Mass := pk1_12_12_12_pointTabList.getD i (fun _ => 0)
private theorem pk1_12_12_12_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_12.cutWeight 2) i k = pk1_12_12_12_pointTab i k :=
  running_eq_table_fast 21 (pk1_12_12_12.cutWeight 2) pk1_12_12_12_pointTab (by decide) (by decide +kernel)
private theorem pk1_12_12_12_pointLimit_eq : pk1_12_12_12.pointLimit = 462041806112 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_12_12_12.cutWeight 2) (fun _ => pk1_12_12_12.initialMass) pk1_12_12_12_pointTab pk1_12_12_12_pointRun]
  decide +kernel

private def pk1_12_12_12_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2281682183060, 118065451591, 30723083132, 139952621],
  ![2281682183060, 118065451591, 30723083132, 227888807],
  ![2281682183060, 118065451591, 30723083132, 386305297],
  ![2281682183060, 118065451591, 30723083132, 675537243],
  ![2281682183060, 118065451591, 30723083132, 928642053],
  ![2281682183060, 149702401952, 30723083132, 1602582612],
  ![2281682183060, 149702401952, 30723083132, 1602582612],
  ![2281682183060, 149702401952, 30723083132, 1657087062],
  ![2281682183060, 158663020996, 30723083132, 2557327488],
  ![2281682183060, 330042516830, 30723083132, 2800824986],
  ![2281682183060, 330042516830, 32922163120, 3679614500],
  ![2281682183060, 330042516830, 32922163120, 3679614500],
  ![2281682183060, 330042516830, 32922163120, 3742951792],
  ![2917447378594, 433360830405, 41235779445, 4062244185],
  ![2917447378594, 444864477295, 41235779445, 4363257300],
  ![4412602113312, 562832917784, 96392647616, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 966200618700, 203867341956, 5184534840],
  ![21603402558900, 1414661468640, 305346773250, 5184534840],
  ![93621852930000, 1626599967175, 305346773250, 5184534840]
]
private def pk1_12_12_12_chTab (i : ℕ) : Mass := pk1_12_12_12_chTabList.getD i (fun _ => 0)
private theorem pk1_12_12_12_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_12_12_12.chargedWeight i k = pk1_12_12_12_chTab i k :=
  running_eq_table_fast 21 pk1_12_12_12.chargedWeight pk1_12_12_12_chTab (by decide) (by decide +kernel)

private def pk1_12_12_12_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 181374, 839165, [(181374, 118065451591), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 31636950361), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 103318313575), (5631, 11503646890), (5263, 117968440489), (5263, 269944189756), (5263, 0), (4946, 133423511160), (4946, 448460849940), (4946, 211938498535)], [(839165, 30723083132), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 2199079988), (68451, 0), (68451, 0), (53222, 8313616325), (53222, 0), (49405, 55156868171), (49405, 48963871264), (49405, 0), (44730, 58510823076), (44730, 101479431294), (44730, 0)]⟩
private def pk1_12_12_12_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def pk1_12_12_12_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨242173, (36613435719716143087 / 403967136694272 : ℚ), 118065451591⟩,
  ⟨536959, 174905, (292516643354578535975 / 1036999407 : ℚ)⟩,
  ⟨601785, 175743, (344214741640164689447 / 1036999407 : ℚ)⟩,
  ⟨702381, 175743, (425489697805958661671 / 1036999407 : ℚ)⟩,
  ⟨707980, 175743, (430013321802661119527 / 1036999407 : ℚ)⟩,
  ⟨747445, 176111, (461601128089333024295 / 1036999407 : ℚ)⟩,
  ⟨770714, 176111, (480400950696811054631 / 1036999407 : ℚ)⟩,
  ⟨785943, 176111, (492704981746245191207 / 1036999407 : ℚ)⟩,
  ⟨789760, 176111, (495788866867769263655 / 1036999407 : ℚ)⟩,
  ⟨794435, 176111, (499565959595860706855 / 1036999407 : ℚ)⟩,
  ⟨839165, 176111, (535704859644530279975 / 1036999407 : ℚ)⟩
]
private theorem pk1_12_12_12_pointwise : pk1_12_12_12.Pointwise :=
  pointwise_of_checked pk1_12_12_12 pk1_12_12_12_chTab pk1_12_12_12_chRun pk1_12_12_12_frame pk1_12_12_12_v0 pk1_12_12_12_rest 118928717727395778
    (by decide +kernel) (by decide +kernel) (by rw [pk1_12_12_12_seedLimit_eq]; decide +kernel)

private theorem pk1_12_12_12_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_12_12_12.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_12_12_12.movingShape j) (WideData.reserve j) true k) ≤
      pk1_12_12_12.history (i.val + 1) k :=
  history_step_of_fast pk1_12_12_12 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem pk1_12_12_12_valid : pk1_12_12_12.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_12_12_12_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_12_12_12_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk1_12_12_12 _ pk1_12_12_12_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk1_12_12_12_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_12_12_12_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_12_12_12
section Prof_pk1_12_12_0
def pk1_12_12_0 : Profile where
  helperShape := ![⟨354, 491, 109, 8095⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14961, 181374, 839165, 4642643],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [281863148, 181854249, 153130074, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 68484220, 64194624, 90196832, 112679472, 112679472, 125793138, 157801950, 186497715]
  heightRates := [1283969, 2090723, 2516523, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5865837, 6271059, 4408360, 3487341, 3487341, 3103644, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5102390736]
  lossCap := 181055284122217201
  prefixCap := 182891828499917822
  degCap := 259
  widCap := 4946

private def pk1_12_12_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def pk1_12_12_0_seedTab (i : ℕ) : Mass := pk1_12_12_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_12_12_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_0.cutWeight 0) i k = pk1_12_12_0_seedTab i k :=
  running_eq_table_fast 21 (pk1_12_12_0.cutWeight 0) pk1_12_12_0_seedTab (by decide) (by decide +kernel)
private theorem pk1_12_12_0_seedLimit_eq : pk1_12_12_0.seedLimit = (1113019023869 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_12_12_0.cutWeight 0) pk1_12_12_0.history pk1_12_12_0_seedTab pk1_12_12_0_seedRun]
  decide +kernel

private def pk1_12_12_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def pk1_12_12_0_pointTab (i : ℕ) : Mass := pk1_12_12_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_12_12_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_0.cutWeight 2) i k = pk1_12_12_0_pointTab i k :=
  running_eq_table_fast 21 (pk1_12_12_0.cutWeight 2) pk1_12_12_0_pointTab (by decide) (by decide +kernel)
private theorem pk1_12_12_0_pointLimit_eq : pk1_12_12_0.pointLimit = 462041806112 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_12_12_0.cutWeight 2) (fun _ => pk1_12_12_0.initialMass) pk1_12_12_0_pointTab pk1_12_12_0_pointRun]
  decide +kernel

private def pk1_12_12_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2281682183060, 118065451591, 30723083132, 139952621],
  ![2281682183060, 118065451591, 30723083132, 227888807],
  ![2281682183060, 118065451591, 30723083132, 374961927],
  ![2281682183060, 118065451591, 30723083132, 609200059],
  ![2281682183060, 118065451591, 30723083132, 877219322],
  ![2281682183060, 161257472104, 30723083132, 1472244266],
  ![2281682183060, 161257472104, 30723083132, 1472244266],
  ![2281682183060, 161257472104, 30723083132, 1503454166],
  ![2281682183060, 169397855993, 30723083132, 2320875352],
  ![2281682183060, 326998453920, 30723083132, 2767347940],
  ![2281682183060, 326998453920, 34352005816, 3521327440],
  ![2281682183060, 326998453920, 34352005816, 3521327440],
  ![2281682183060, 326998453920, 34352005816, 3588650884],
  ![3125208895480, 424031079918, 44172321900, 3783464865],
  ![3125208895480, 432729832998, 44172321900, 4044833055],
  ![5267855776128, 602017755680, 98855727872, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![11020233647628, 992692517004, 206803918872, 5102390736],
  ![21603402558900, 1414661468640, 305346773250, 5102390736],
  ![93621852930000, 1626599967175, 305346773250, 5102390736]
]
private def pk1_12_12_0_chTab (i : ℕ) : Mass := pk1_12_12_0_chTabList.getD i (fun _ => 0)
private theorem pk1_12_12_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_12_12_0.chargedWeight i k = pk1_12_12_0_chTab i k :=
  running_eq_table_fast 21 pk1_12_12_0.chargedWeight pk1_12_12_0_chTab (by decide) (by decide +kernel)

private def pk1_12_12_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 181374, 839165, [(181374, 118065451591), (125143, 0), (60646, 0), (40848, 0), (28158, 0), (16338, 43192020513), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 97032625998), (6164, 8698753080), (5263, 169287922682), (5263, 230759351860), (5263, 0), (4946, 159915409464), (4946, 421968951636), (4946, 211938498535)], [(839165, 30723083132), (596992, 0), (596992, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 3628922684), (68451, 0), (68451, 0), (58394, 9820316084), (58394, 0), (49405, 54683405972), (49405, 46500791008), (49405, 0), (44730, 61447399992), (44730, 98542854378), (44730, 0)]⟩
private def pk1_12_12_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def pk1_12_12_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨242173, (36613435719716143087 / 403967136694272 : ℚ), 118065451591⟩,
  ⟨511629, 174416, (272446748069333714471 / 1036999407 : ℚ)⟩,
  ⟨601785, 175210, (344645370607880783399 / 1036999407 : ℚ)⟩,
  ⟨695275, 175210, (420179145826975761959 / 1036999407 : ℚ)⟩,
  ⟨697911, 175210, (422308860571627963943 / 1036999407 : ℚ)⟩,
  ⟨740057, 176111, (455632109677538461223 / 1036999407 : ℚ)⟩,
  ⟨770714, 176111, (480400950696811054631 / 1036999407 : ℚ)⟩,
  ⟨780771, 176111, (488526345684279641639 / 1036999407 : ℚ)⟩,
  ⟨789760, 176111, (495788866867769263655 / 1036999407 : ℚ)⟩,
  ⟨794435, 176111, (499565959595860706855 / 1036999407 : ℚ)⟩,
  ⟨839165, 176111, (535704859644530279975 / 1036999407 : ℚ)⟩
]
private theorem pk1_12_12_0_pointwise : pk1_12_12_0.Pointwise :=
  pointwise_of_checked pk1_12_12_0 pk1_12_12_0_chTab pk1_12_12_0_chRun pk1_12_12_0_frame pk1_12_12_0_v0 pk1_12_12_0_rest 118928717727395778
    (by decide +kernel) (by decide +kernel) (by rw [pk1_12_12_0_seedLimit_eq]; decide +kernel)

private theorem pk1_12_12_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_12_12_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_12_12_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_12_12_0.history (i.val + 1) k :=
  history_step_of_fast pk1_12_12_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem pk1_12_12_0_valid : pk1_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_12_12_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_12_12_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk1_12_12_0 _ pk1_12_12_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk1_12_12_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_12_12_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_12_12_0
section Prof_p_30_30_30_0_0
def p_30_30_30_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [226085939, 144982762, 122024567, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 55215423, 74534800, 87954612, 87954612, 107707929, 125229006, 177461700]
  heightRates := [1645918, 2662479, 3209062, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7318558, 5369295, 4521504, 4521504, 3660040, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 147630005787348558
  prefixCap := 149372462495907000
  degCap := 259
  widCap := 3899

private def p_30_30_30_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_30_30_30_0_0_seedTab (i : ℕ) : Mass := p_30_30_30_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_30_30_30_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_30_30_30_0_0.cutWeight 0) i k = p_30_30_30_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_30_30_30_0_0.cutWeight 0) p_30_30_30_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_30_30_30_0_0_seedLimit_eq : p_30_30_30_0_0.seedLimit = (975957087183 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_30_30_30_0_0.cutWeight 0) p_30_30_30_0_0.history p_30_30_30_0_0_seedTab p_30_30_30_0_0_seedRun]
  decide +kernel

private def p_30_30_30_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def p_30_30_30_0_0_pointTab (i : ℕ) : Mass := p_30_30_30_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_30_30_30_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_30_30_30_0_0.cutWeight 2) i k = p_30_30_30_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_30_30_30_0_0.cutWeight 2) p_30_30_30_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_30_30_30_0_0_pointLimit_eq : p_30_30_30_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_30_30_30_0_0.cutWeight 2) (fun _ => p_30_30_30_0_0.initialMass) p_30_30_30_0_0_pointTab p_30_30_30_0_0_pointRun]
  decide +kernel

private def p_30_30_30_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1149420913876, 94732675810, 24643367351, 179405062],
  ![1149420913876, 94732675810, 24643367351, 290210211],
  ![1149420913876, 94732675810, 24643367351, 478150238],
  ![1149420913876, 94732675810, 24643367351, 675537243],
  ![1149420913876, 94732675810, 24643367351, 928642053],
  ![1149420913876, 149702401952, 24643367351, 1602582612],
  ![1149420913876, 149702401952, 24643367351, 1602582612],
  ![1149420913876, 149702401952, 24643367351, 1657087062],
  ![1149420913876, 158663020996, 24643367351, 2557327488],
  ![1149420913876, 330042516830, 24643367351, 2800824986],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4720469910],
  ![3739559985600, 554111204740, 81690140800, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![8731127848527, 913860255690, 177071835276, 6017105760],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_30_30_30_0_0_chTab (i : ℕ) : Mass := p_30_30_30_0_0_chTabList.getD i (fun _ => 0)
private theorem p_30_30_30_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_30_30_30_0_0.chargedWeight i k = p_30_30_30_0_0_chTab i k :=
  running_eq_table_fast 21 p_30_30_30_0_0.chargedWeight p_30_30_30_0_0_chTab (by decide) (by decide +kernel)

private def p_30_30_30_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 94732675810), (95785, 0), (46260, 0), (37697, 0), (26010, 0), (15108, 54969726142), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4077, 132936277882), (4077, 113534849012), (4077, 0), (3899, 246214201938), (3899, 219153656904), (3899, 518999755906)], [(795023, 24643367351), (596992, 0), (469243, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 8278795769), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (41299, 40978685080), (41299, 31771308680), (41299, 0), (38465, 63610385796), (38465, 65246291334), (38465, 0)]⟩
private def p_30_30_30_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_30_30_30_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (61759111392076138793 / 807934273388544 : ℚ), 94732675810⟩,
  ⟨325780, 157002, (136362338731134305831 / 1036999407 : ℚ)⟩,
  ⟨492817, 165641, (264337511767332898343 / 1036999407 : ℚ)⟩,
  ⟨557643, 165641, (316712658974018651687 / 1036999407 : ℚ)⟩,
  ⟨658239, 166479, (397310566218713024039 / 1036999407 : ℚ)⟩,
  ⟨663838, 166479, (401834190215415481895 / 1036999407 : ℚ)⟩,
  ⟨703303, 166479, (433719316314694370855 / 1036999407 : ℚ)⟩,
  ⟨726572, 168033, (451263609061326603815 / 1036999407 : ℚ)⟩,
  ⟨741801, 168033, (463567640110760740391 / 1036999407 : ℚ)⟩,
  ⟨753724, 168033, (473200640452372350503 / 1036999407 : ℚ)⟩,
  ⟨756558, 168033, (475490326183155484199 / 1036999407 : ℚ)⟩,
  ⟨795023, 168033, (506567518009045829159 / 1036999407 : ℚ)⟩
]
private theorem p_30_30_30_0_0_pointwise : p_30_30_30_0_0.Pointwise :=
  pointwise_of_checked p_30_30_30_0_0 p_30_30_30_0_0_chTab p_30_30_30_0_0_chRun p_30_30_30_0_0_frame p_30_30_30_0_0_v0 p_30_30_30_0_0_rest 103928418574568742
    (by decide +kernel) (by decide +kernel) (by rw [p_30_30_30_0_0_seedLimit_eq]; decide +kernel)

private theorem p_30_30_30_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_30_30_30_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_30_30_30_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_30_30_30_0_0.history (i.val + 1) k :=
  history_step_of_fast p_30_30_30_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_30_30_30_0_0_valid : p_30_30_30_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_30_30_30_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_30_30_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_30_30_30_0_0 _ p_30_30_30_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_30_30_30_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_30_30_30_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_30_30_30_0_0
end
end Koala6976.Band2351.WideProfiles

end

-- merged module: Band2351_WideProfiles1
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.WideProfiles
open B2351
noncomputable section

open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open B2351.Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6976.Band2351.WideShrink
  (Profile running_eq_table weightedBill_eq_of_table pointwise_of_checked
   pairedCap_le_witness fixedLimit_eq_sumNat rate_spec_of_fast running_eq_table_fast history_step_of_fast)

section Prof_p_3_3_3_0_0
def p_3_3_3_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 46260, 392432, 2305594],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [220405283, 144982762, 138323767, 119026048, 77665318, 99810478, 99810478, 89888280, 56491361, 43440273, 73226354, 73226354, 71637394, 76878448, 72588852, 95941844, 112679472, 112679472, 134410656, 157801950, 186497715]
  heightRates := [1692654, 2662479, 2808574, 3292939, 5150584, 3965309, 3965309, 4423930, 7152767, 9359068, 5473357, 5473357, 5599728, 5204964, 5524058, 4128695, 3487341, 3487341, 2894425, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 4758434700]
  lossCap := 148663335556269956
  prefixCap := 150340488781424598
  degCap := 259
  widCap := 4946

private def p_3_3_3_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_3_3_3_0_0_seedTab (i : ℕ) : Mass := p_3_3_3_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 0) i k = p_3_3_3_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_3_3_3_0_0_seedLimit_eq : p_3_3_3_0_0.seedLimit = (1050283944163 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0.history p_3_3_3_0_0_seedTab p_3_3_3_0_0_seedRun]
  decide +kernel

private def p_3_3_3_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_3_3_3_0_0_pointTab (i : ℕ) : Mass := p_3_3_3_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 2) i k = p_3_3_3_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_3_3_3_0_0.cutWeight 2) p_3_3_3_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_3_3_3_0_0_pointLimit_eq : p_3_3_3_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_3_0_0.cutWeight 2) (fun _ => p_3_3_3_0_0.initialMass) p_3_3_3_0_0_pointTab p_3_3_3_0_0_pointRun]
  decide +kernel

private def p_3_3_3_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1120540458772, 92800271042, 24024175847, 184499286],
  ![1120540458772, 92800271042, 24024175847, 290210211],
  ![1467891815404, 101871269895, 24024175847, 418477526],
  ![1467891815404, 101871269895, 24024175847, 490647911],
  ![1467891815404, 101871269895, 24024175847, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1212156820],
  ![2118377585072, 196017507909, 29743522444, 1959858158],
  ![2118377585072, 308827238135, 29743522444, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3508271096032, 413036823960, 49586598960, 3357201780],
  ![3508271096032, 417805211888, 49586598960, 3563017410],
  ![7622387622112, 694514404440, 105152261024, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![16017986696832, 1115107474980, 220971118464, 4758434700],
  ![21603402558900, 1414661468640, 305346773250, 4758434700],
  ![93621852930000, 1626599967175, 305346773250, 4758434700]
]
private def p_3_3_3_0_0_chTab (i : ℕ) : Mass := p_3_3_3_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_3_3_0_0.chargedWeight i k = p_3_3_3_0_0_chTab i k :=
  running_eq_table_fast 21 p_3_3_3_0_0.chargedWeight p_3_3_3_0_0_chTab (by decide) (by decide +kernel)

private def p_3_3_3_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 92800271042), (95785, 0), (46260, 9070998853), (46260, 0), (33662, 0), (19490, 86290966397), (19490, 0), (19490, 0), (11689, 7855271617), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 53765806348), (7525, 4768387928), (5263, 276709192552), (5263, 138262703100), (5263, 0), (4946, 282330367440), (4946, 299553993660), (4946, 211938498535)], [(764383, 24024175847), (596992, 0), (469243, 0), (392432, 0), (237380, 0), (171633, 5719346597), (171633, 0), (167053, 0), (109108, 0), (75517, 0), (75517, 10384519548), (75517, 0), (75517, 0), (66591, 9458556968), (66591, 0), (49405, 55565662064), (49405, 40204257856), (49405, 0), (44730, 75614599584), (44730, 84375654786), (44730, 0)]⟩
private def p_3_3_3_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_3_3_3_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (39007907853951123209 / 807934273388544 : ℚ), 92800271042⟩,
  ⟨295140, 146492, (120098621807822915111 / 1036999407 : ℚ)⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨592750, 157775, (351432018504344552999 / 1036999407 : ℚ)⟩,
  ⟨597330, 157775, (355132357476464084519 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 158457, (428536417950906861095 / 1036999407 : ℚ)⟩,
  ⟨697792, 160719, (433920491948768118311 / 1036999407 : ℚ)⟩,
  ⟨714978, 160719, (12102855415438476635 / 28027011 : ℚ)⟩,
  ⟨719653, 160719, (451582743099315078695 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_3_3_3_0_0_pointwise : p_3_3_3_0_0.Pointwise :=
  pointwise_of_checked p_3_3_3_0_0 p_3_3_3_0_0_chTab p_3_3_3_0_0_chRun p_3_3_3_0_0_frame p_3_3_3_0_0_v0 p_3_3_3_0_0_rest 102113340286204999
    (by decide +kernel) (by decide +kernel) (by rw [p_3_3_3_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_3_3_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_3_3_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_3_3_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_3_3_0_0.history (i.val + 1) k :=
  history_step_of_fast p_3_3_3_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, none, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 19, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_3_3_3_0_0_valid : p_3_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_3_3_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_3_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_3_3_3_0_0 _ p_3_3_3_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_3_3_3_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_3_3_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_3_3_0_0
section Prof_p_15_4_0_0_0
def p_15_4_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [254027090, 170784317, 147071435, 96891412, 68246670, 80755704, 80755704, 77089682, 54126560, 41686630, 67995016, 67995016, 66575496, 72435259, 68145663, 93628988, 112679472, 112679472, 130941372, 157801950, 186497715]
  heightRates := [1426468, 2224300, 2617324, 4088591, 5887378, 4940417, 4940417, 5190365, 7473837, 9761160, 5910199, 5910199, 6038926, 5536273, 5896538, 4235171, 3487341, 3487341, 2970540, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 4883567760]
  lossCap := 160206687760873417
  prefixCap := 161919306063176859
  degCap := 259
  widCap := 4946

private def p_15_4_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![17744, 1042, 298, 0],
  ![17744, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_15_4_0_0_0_seedTab (i : ℕ) : Mass := p_15_4_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_15_4_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_15_4_0_0_0.cutWeight 0) i k = p_15_4_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_15_4_0_0_0.cutWeight 0) p_15_4_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_15_4_0_0_0_seedLimit_eq : p_15_4_0_0_0.seedLimit = (1070933762912 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_15_4_0_0_0.cutWeight 0) p_15_4_0_0_0.history p_15_4_0_0_0_seedTab p_15_4_0_0_0_seedRun]
  decide +kernel

private def p_15_4_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 17744, 1340],
  ![0, 0, 17744, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_15_4_0_0_0_pointTab (i : ℕ) : Mass := p_15_4_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_15_4_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_15_4_0_0_0.cutWeight 2) i k = p_15_4_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_15_4_0_0_0.cutWeight 2) p_15_4_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_15_4_0_0_0_pointLimit_eq : p_15_4_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_15_4_0_0_0.cutWeight 2) (fun _ => p_15_4_0_0_0.initialMass) p_15_4_0_0_0_pointTab p_15_4_0_0_0_pointRun]
  decide +kernel

private def p_15_4_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1826708804190, 107296079768, 27688952810, 155485012],
  ![1826708804190, 107296079768, 27688952810, 242448700],
  ![1826708804190, 107296079768, 27688952810, 389981276],
  ![1826708804190, 107296079768, 27688952810, 609200059],
  ![1826708804190, 107296079768, 27688952810, 877219322],
  ![1826708804190, 161257472104, 27688952810, 1472244266],
  ![1826708804190, 161257472104, 27688952810, 1472244266],
  ![1826708804190, 165718482870, 27688952810, 1472244266],
  ![1826708804190, 184306628528, 27688952810, 2047831338],
  ![1826708804190, 318638267050, 27688952810, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3305510609206, 418011978379, 46720742055, 3570896085],
  ![3305510609206, 424659163721, 46720742055, 3803267010],
  ![6645411052288, 658258231056, 102617370848, 4641747416],
  ![10284030050496, 832777107540, 145356518880, 4641747416],
  ![10284030050496, 832777107540, 145356518880, 4641747416],
  ![13940542228608, 1066549632120, 215267615568, 4883567760],
  ![21603402558900, 1414661468640, 305346773250, 4883567760],
  ![93621852930000, 1626599967175, 305346773250, 4883567760]
]
private def p_15_4_0_0_0_chTab (i : ℕ) : Mass := p_15_4_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_15_4_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_15_4_0_0_0.chargedWeight i k = p_15_4_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_15_4_0_0_0.chargedWeight p_15_4_0_0_0_chTab (by decide) (by decide +kernel)

private def p_15_4_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 107296079768), (116329, 0), (56327, 0), (40848, 0), (28158, 0), (16338, 53961392336), (16338, 0), (16338, 4461010766), (10936, 18588145658), (7704, 134331638522), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 76543375131), (6977, 6647185342), (5263, 233599067335), (5263, 174518876484), (5263, 0), (4946, 233772524580), (4946, 348111836520), (4946, 211938498535)], [(781023, 27688952810), (596992, 0), (571432, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (109108, 0), (70870, 0), (70870, 9572315958), (70870, 0), (70870, 0), (61642, 9459473287), (61642, 0), (49405, 55896628793), (49405, 42739148032), (49405, 0), (44730, 69911096688), (44730, 90079157682), (44730, 0)]⟩
private def p_15_4_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_15_4_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (37419789110289069887 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨209591, (58070589138100254527 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨453487, 161606, (235821471588084237863 / 1036999407 : ℚ)⟩,
  ⟨543643, 161606, (308661593939701810727 / 1036999407 : ℚ)⟩,
  ⟨637133, 162333, (383608000942043317799 / 1036999407 : ℚ)⟩,
  ⟨639769, 162333, (385737715686695519783 / 1036999407 : ℚ)⟩,
  ⟨671915, 162333, (411709570839043655207 / 1036999407 : ℚ)⟩,
  ⟨710153, 164047, (441218562240286836263 / 1036999407 : ℚ)⟩,
  ⟨719381, 164047, (448674179715116320295 / 1036999407 : ℚ)⟩,
  ⟨731618, 164047, (458560871418571933223 / 1036999407 : ℚ)⟩,
  ⟨736293, 164047, (462337964146663376423 / 1036999407 : ℚ)⟩,
  ⟨781023, 164047, (498476864195332949543 / 1036999407 : ℚ)⟩
]
private theorem p_15_4_0_0_0_pointwise : p_15_4_0_0_0.Pointwise :=
  pointwise_of_checked p_15_4_0_0_0 p_15_4_0_0_0_chTab p_15_4_0_0_0_chRun p_15_4_0_0_0_frame p_15_4_0_0_0_v0 p_15_4_0_0_0_rest 105672950443726903
    (by decide +kernel) (by decide +kernel) (by rw [p_15_4_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_15_4_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_15_4_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_15_4_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_15_4_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_15_4_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 21, some 19, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_15_4_0_0_0_valid : p_15_4_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_15_4_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_4_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_15_4_0_0_0 _ p_15_4_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_15_4_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_15_4_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_15_4_0_0_0
section Prof_p_9_9_9_0_0
def p_9_9_9_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 4946, 44730, 211338],
    ![273, 4946, 44730, 211338],
    ![(479528 / 1849 : ℚ), 4946, 44730, 211338]
  ]
  degreeRates := [264043706, 181854249, 164853474, 120412429, 77665318, 99810478, 99810478, 80490684, 43555276, 39844399, 60076940, 60076940, 59073500, 63931441, 59641845, 87949496, 112679472, 112679472, 124006899, 157801950, 186497715]
  heightRates := [1375190, 2090723, 2321476, 3254158, 5150584, 3965309, 3965309, 4956164, 9333312, 10221989, 6714625, 6714625, 6830204, 6298053, 6764740, 4521762, 3487341, 3487341, 3153610, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5184534840]
  lossCap := 161074192793774884
  prefixCap := 162751346018929526
  degCap := 259
  widCap := 4946

private def p_9_9_9_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_9_9_9_0_0_seedTab (i : ℕ) : Mass := p_9_9_9_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_9_9_9_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_9_9_9_0_0.cutWeight 0) i k = p_9_9_9_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_9_9_9_0_0.cutWeight 0) p_9_9_9_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_9_9_9_0_0_seedLimit_eq : p_9_9_9_0_0.seedLimit = (1110288455800 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_9_9_9_0_0.cutWeight 0) p_9_9_9_0_0.history p_9_9_9_0_0_seedTab p_9_9_9_0_0_seedRun]
  decide +kernel

private def p_9_9_9_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_9_9_9_0_0_pointTab (i : ℕ) : Mass := p_9_9_9_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_9_9_9_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_9_9_9_0_0.cutWeight 2) i k = p_9_9_9_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_9_9_9_0_0.cutWeight 2) p_9_9_9_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_9_9_9_0_0_pointLimit_eq : p_9_9_9_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_9_9_9_0_0.cutWeight 2) (fun _ => p_9_9_9_0_0.initialMass) p_9_9_9_0_0_pointTab p_9_9_9_0_0_pointRun]
  decide +kernel

private def p_9_9_9_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 345899924],
  ![2137433800070, 111996858742, 28780763954, 484869542],
  ![2137433800070, 111996858742, 28780763954, 767437016],
  ![2137433800070, 188162236292, 29743522444, 1181662082],
  ![2137433800070, 188162236292, 29743522444, 1181662082],
  ![2137433800070, 188162236292, 29743522444, 1357988936],
  ![2137433800070, 188162236292, 29743522444, 2557327488],
  ![2137433800070, 330042516830, 29743522444, 2800824986],
  ![2137433800070, 330042516830, 32922163120, 3679614500],
  ![2137433800070, 330042516830, 32922163120, 3679614500],
  ![2137433800070, 330042516830, 32922163120, 3742951792],
  ![2917447378594, 433360830405, 41235779445, 4062244185],
  ![2917447378594, 444864477295, 41235779445, 4363257300],
  ![4412602113312, 562832917784, 96392647616, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 966200618700, 203867341956, 5184534840],
  ![21603402558900, 1414661468640, 305346773250, 5184534840],
  ![93621852930000, 1626599967175, 305346773250, 5184534840]
]
private def p_9_9_9_0_0_chTab (i : ℕ) : Mass := p_9_9_9_0_0_chTabList.getD i (fun _ => 0)
private theorem p_9_9_9_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_9_9_9_0_0.chargedWeight i k = p_9_9_9_0_0_chTab i k :=
  running_eq_table_fast 21 p_9_9_9_0_0.chargedWeight p_9_9_9_0_0_chTab (by decide) (by decide +kernel)

private def p_9_9_9_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (48921, 0), (33662, 0), (19490, 76165377550), (19490, 0), (19490, 0), (9087, 0), (6469, 141880280538), (6469, 0), (6469, 0), (6469, 0), (5631, 103318313575), (5631, 11503646890), (5263, 117968440489), (5263, 269944189756), (5263, 0), (4946, 133423511160), (4946, 448460849940), (4946, 211938498535)], [(764383, 28780763954), (596992, 0), (596992, 0), (392432, 0), (237380, 0), (171633, 962758490), (171633, 0), (167053, 0), (91720, 0), (68451, 0), (68451, 3178640676), (68451, 0), (68451, 0), (53222, 8313616325), (53222, 0), (49405, 55156868171), (49405, 48963871264), (49405, 0), (44730, 58510823076), (44730, 101479431294), (44730, 0)]⟩
private def p_9_9_9_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_9_9_9_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 159513, (296908574064718661159 / 1036999407 : ℚ)⟩,
  ⟨592750, 160351, (349350779816095663655 / 1036999407 : ℚ)⟩,
  ⟨597330, 160351, (353051118788215195175 / 1036999407 : ℚ)⟩,
  ⟨672663, 160351, (413915231405394380327 / 1036999407 : ℚ)⟩,
  ⟨695932, 160351, (432715054012872410663 / 1036999407 : ℚ)⟩,
  ⟨711161, 160351, (445019085062306547239 / 1036999407 : ℚ)⟩,
  ⟨714978, 160351, (448102970183830619687 / 1036999407 : ℚ)⟩,
  ⟨719653, 160351, (451880062911922062887 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_9_9_9_0_0_pointwise : p_9_9_9_0_0.Pointwise :=
  pointwise_of_checked p_9_9_9_0_0 p_9_9_9_0_0_chTab p_9_9_9_0_0_chRun p_9_9_9_0_0_frame p_9_9_9_0_0_v0 p_9_9_9_0_0_rest 102118084858932776
    (by decide +kernel) (by decide +kernel) (by rw [p_9_9_9_0_0_seedLimit_eq]; decide +kernel)

private theorem p_9_9_9_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_9_9_9_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_9_9_9_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_9_9_9_0_0.history (i.val + 1) k :=
  history_step_of_fast p_9_9_9_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_9_9_9_0_0_valid : p_9_9_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_9_9_9_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_9_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_9_9_9_0_0 _ p_9_9_9_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_9_9_9_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_9_9_9_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_9_9_9_0_0
section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 4946, 44730, 211338],
    ![273, 4946, 44730, 211338],
    ![(479528 / 1849 : ℚ), 4946, 44730, 211338]
  ]
  degreeRates := [220405283, 144982762, 122024567, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63931441, 59641845, 87949496, 112679472, 112679472, 124006899, 157801950, 186497715]
  heightRates := [1692654, 2662479, 3209062, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6298053, 6764740, 4521762, 3487341, 3487341, 3153610, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5184534840]
  lossCap := 146536488521262578
  prefixCap := 148213641746417220
  degCap := 259
  widCap := 4946

private def p_15_15_15_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := p_15_15_15_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = (993631712053 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]
  decide +kernel

private def p_15_15_15_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := p_15_15_15_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]
  decide +kernel

private def p_15_15_15_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1120540458772, 92800271042, 24024175847, 184499286],
  ![1120540458772, 92800271042, 24024175847, 290210211],
  ![1120540458772, 92800271042, 24024175847, 478150238],
  ![1120540458772, 92800271042, 24024175847, 675537243],
  ![1120540458772, 92800271042, 24024175847, 928642053],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1120540458772, 149702401952, 24024175847, 1602582612],
  ![1120540458772, 149702401952, 24024175847, 1657087062],
  ![1120540458772, 158663020996, 24024175847, 2557327488],
  ![1138155257435, 330042516830, 24024175847, 2800824986],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3742951792],
  ![2917447378594, 433360830405, 41235779445, 4062244185],
  ![2917447378594, 444864477295, 41235779445, 4363257300],
  ![4412602113312, 562832917784, 96392647616, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 966200618700, 203867341956, 5184534840],
  ![21603402558900, 1414661468640, 305346773250, 5184534840],
  ![93621852930000, 1626599967175, 305346773250, 5184534840]
]
private def p_15_15_15_0_0_chTab (i : ℕ) : Mass := p_15_15_15_0_0_chTabList.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_15_15_15_0_0.chargedWeight i k = p_15_15_15_0_0_chTab i k :=
  running_eq_table_fast 21 p_15_15_15_0_0.chargedWeight p_15_15_15_0_0_chTab (by decide) (by decide +kernel)

private def p_15_15_15_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 92800271042), (95785, 0), (46260, 0), (37697, 0), (26010, 0), (15108, 56902130910), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 103318313575), (5631, 11503646890), (5263, 117968440489), (5263, 269944189756), (5263, 0), (4946, 133423511160), (4946, 448460849940), (4946, 211938498535)], [(764383, 24024175847), (596992, 0), (469243, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 8897987273), (68451, 0), (68451, 0), (53222, 8313616325), (53222, 0), (49405, 55156868171), (49405, 48963871264), (49405, 0), (44730, 58510823076), (44730, 101479431294), (44730, 0)]⟩
private def p_15_15_15_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_15_15_15_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (39007907853951123209 / 807934273388544 : ℚ), 92800271042⟩,
  ⟨295140, 150874, (116558253821834315303 / 1036999407 : ℚ)⟩,
  ⟨462177, 159513, (244533426858032907815 / 1036999407 : ℚ)⟩,
  ⟨527003, 159513, (296908574064718661159 / 1036999407 : ℚ)⟩,
  ⟨627599, 160351, (377506481309413033511 / 1036999407 : ℚ)⟩,
  ⟨633198, 160351, (382030105306115491367 / 1036999407 : ℚ)⟩,
  ⟨672663, 160351, (413915231405394380327 / 1036999407 : ℚ)⟩,
  ⟨695932, 160351, (432715054012872410663 / 1036999407 : ℚ)⟩,
  ⟨711161, 160351, (445019085062306547239 / 1036999407 : ℚ)⟩,
  ⟨714978, 160351, (448102970183830619687 / 1036999407 : ℚ)⟩,
  ⟨719653, 160351, (451880062911922062887 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_15_15_15_0_0_pointwise : p_15_15_15_0_0.Pointwise :=
  pointwise_of_checked p_15_15_15_0_0 p_15_15_15_0_0_chTab p_15_15_15_0_0_chRun p_15_15_15_0_0_frame p_15_15_15_0_0_v0 p_15_15_15_0_0_rest 102118084858932776
    (by decide +kernel) (by decide +kernel) (by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel)

private theorem p_15_15_15_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_15_15_15_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_15_15_15_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_15_15_15_0_0.history (i.val + 1) k :=
  history_step_of_fast p_15_15_15_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_15_15_15_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_15_15_15_0_0 _ p_15_15_15_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_15_15_15_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_15_15_15_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_15_15_15_0_0
section Prof_p_21_5_4_0_0
def p_21_5_4_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [264043706, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 75875638, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 71360625, 91331304, 104773404, 104773404, 130199958, 149130765, 184161120]
  heightRates := [1375190, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 5274267, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5621740, 4351114, 3761978, 3761978, 2986806, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 4998224970]
  lossCap := 159306438665759967
  prefixCap := 160983591890914609
  degCap := 259
  widCap := 4655

private def p_21_5_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_21_5_4_0_0_seedTab (i : ℕ) : Mass := p_21_5_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_21_5_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_21_5_4_0_0.cutWeight 0) i k = p_21_5_4_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_21_5_4_0_0.cutWeight 0) p_21_5_4_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_21_5_4_0_0_seedLimit_eq : p_21_5_4_0_0.seedLimit = (1082331686479 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_21_5_4_0_0.cutWeight 0) p_21_5_4_0_0.history p_21_5_4_0_0_seedTab p_21_5_4_0_0_seedRun]
  decide +kernel

private def p_21_5_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_21_5_4_0_0_pointTab (i : ℕ) : Mass := p_21_5_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_21_5_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_21_5_4_0_0.cutWeight 2) i k = p_21_5_4_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_21_5_4_0_0.cutWeight 2) p_21_5_4_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_21_5_4_0_0_pointLimit_eq : p_21_5_4_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_21_5_4_0_0.cutWeight 2) (fun _ => p_21_5_4_0_0.initialMass) p_21_5_4_0_0_pointTab p_21_5_4_0_0_pointRun]
  decide +kernel

private def p_21_5_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 386305297],
  ![2137433800070, 111996858742, 28780763954, 675537243],
  ![2137433800070, 111996858742, 28780763954, 928642053],
  ![2137433800070, 149702401952, 28780763954, 1602582612],
  ![2137433800070, 149702401952, 28780763954, 1602582612],
  ![2137433800070, 177218725444, 28780763954, 1602582612],
  ![2137433800070, 196017507909, 28780763954, 1959858158],
  ![2137433800070, 308827238135, 28780763954, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3626022300],
  ![7256089440192, 694572886352, 100099109184, 4768820944],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![15516189394776, 1101989403972, 214048730952, 4910309064],
  ![18403482054825, 1340159375595, 288568030275, 4998224970],
  ![92448882240000, 1633171606400, 288568030275, 4998224970]
]
private def p_21_5_4_0_0_chTab (i : ℕ) : Mass := p_21_5_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_21_5_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_21_5_4_0_0.chargedWeight i k = p_21_5_4_0_0_chTab i k :=
  running_eq_table_fast 21 p_21_5_4_0_0.chargedWeight p_21_5_4_0_0_chTab (by decide) (by decide +kernel)

private def p_21_5_4_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 37705543210), (15108, 0), (15108, 27516323492), (11689, 18798782465), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4934, 292481683766), (4934, 93320406372), (4934, 0), (4655, 314096111248), (4655, 238169971623), (4655, 293012230805)], [(764383, 28780763954), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (109108, 0), (75517, 0), (75517, 11347278038), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (46345, 51036833949), (46345, 35058581976), (46345, 0), (43183, 78891039792), (43183, 74519299323), (43183, 0)]⟩
private def p_21_5_4_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_21_5_4_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨462177, 157775, (245937616625182197287 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨627599, 158457, (379036708823210935847 / 1036999407 : ℚ)⟩,
  ⟨633198, 158457, (383560332819913393703 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 161048, (426443060248557143591 / 1036999407 : ℚ)⟩,
  ⟨697792, 161048, (433654681572823287335 / 1036999407 : ℚ)⟩,
  ⟨718038, 161048, (450012118871847749159 / 1036999407 : ℚ)⟩,
  ⟨721200, 161048, (452566807044302325287 / 1036999407 : ℚ)⟩,
  ⟨764383, 161048, (487455832772039820839 / 1036999407 : ℚ)⟩
]
private theorem p_21_5_4_0_0_pointwise : p_21_5_4_0_0.Pointwise :=
  pointwise_of_checked p_21_5_4_0_0 p_21_5_4_0_0_chTab p_21_5_4_0_0_chRun p_21_5_4_0_0_frame p_21_5_4_0_0_v0 p_21_5_4_0_0_rest 100703307299537371
    (by decide +kernel) (by decide +kernel) (by rw [p_21_5_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_21_5_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_21_5_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_21_5_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_21_5_4_0_0.history (i.val + 1) k :=
  history_step_of_fast p_21_5_4_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_21_5_4_0_0_valid : p_21_5_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_21_5_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_21_5_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_21_5_4_0_0 _ p_21_5_4_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_21_5_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_21_5_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_21_5_4_0_0
section Prof_p_29_4_0_0_0
def p_29_4_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [267128762, 181854249, 153130074, 96891412, 68246670, 80755704, 80755704, 77089682, 54126560, 41686630, 67995016, 67995016, 66575496, 71622354, 66917436, 89018448, 104773404, 104773404, 126730674, 149130765, 184161120]
  heightRates := [1359397, 2090723, 2516523, 4088591, 5887378, 4940417, 4940417, 5190365, 7473837, 9761160, 5910199, 5910199, 6038926, 5600924, 6007918, 4467822, 3761978, 3761978, 3077419, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5059276836]
  lossCap := 163239835033868819
  prefixCap := 164952453336172261
  degCap := 259
  widCap := 4655

private def p_29_4_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![17744, 1042, 298, 0],
  ![17744, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_29_4_0_0_0_seedTab (i : ℕ) : Mass := p_29_4_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_4_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_4_0_0_0.cutWeight 0) i k = p_29_4_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_29_4_0_0_0.cutWeight 0) p_29_4_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_29_4_0_0_0_seedLimit_eq : p_29_4_0_0_0.seedLimit = (1083870973432 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_4_0_0_0.cutWeight 0) p_29_4_0_0_0.history p_29_4_0_0_0_seedTab p_29_4_0_0_0_seedRun]
  decide +kernel

private def p_29_4_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 17744, 1340],
  ![0, 0, 17744, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_29_4_0_0_0_pointTab (i : ℕ) : Mass := p_29_4_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_4_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_4_0_0_0.cutWeight 2) i k = p_29_4_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_29_4_0_0_0.cutWeight 2) p_29_4_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_29_4_0_0_0_pointLimit_eq : p_29_4_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_4_0_0_0.cutWeight 2) (fun _ => p_29_4_0_0_0.initialMass) p_29_4_0_0_0_pointTab p_29_4_0_0_0_pointRun]
  decide +kernel

private def p_29_4_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2162407328390, 113047505799, 29117035058, 148174273],
  ![2162407328390, 113047505799, 29117035058, 227888807],
  ![2162407328390, 113047505799, 29117035058, 374961927],
  ![2162407328390, 113047505799, 29117035058, 609200059],
  ![2162407328390, 113047505799, 29117035058, 877219322],
  ![2162407328390, 161257472104, 29117035058, 1472244266],
  ![2162407328390, 161257472104, 29117035058, 1472244266],
  ![2162407328390, 165718482870, 29117035058, 1472244266],
  ![2162407328390, 184306628528, 29117035058, 2047831338],
  ![2162407328390, 318638267050, 29117035058, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3109770988326, 406700353338, 46196418330, 3612595980],
  ![3109770988326, 406700353338, 46196418330, 3875107110],
  ![6318173365248, 657158605632, 97564219008, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![13492254476736, 1053801098436, 208345228056, 5059276836],
  ![18403482054825, 1340159375595, 288568030275, 5059276836],
  ![92448882240000, 1633171606400, 288568030275, 5059276836]
]
private def p_29_4_0_0_0_chTab (i : ℕ) : Mass := p_29_4_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_4_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_4_0_0_0.chargedWeight i k = p_29_4_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_29_4_0_0_0.chargedWeight p_29_4_0_0_0_chTab (by decide) (by decide +kernel)

private def p_29_4_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 113047505799), (125143, 0), (60646, 0), (40848, 0), (28158, 0), (16338, 48209966305), (16338, 0), (16338, 4461010766), (10936, 18588145658), (7704, 134331638522), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 65231750090), (6977, 0), (4934, 250458252294), (4934, 130734687092), (4934, 0), (4655, 265907805712), (4655, 286358277159), (4655, 293012230805)], [(781023, 29117035058), (596992, 0), (596992, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (109108, 0), (70870, 0), (70870, 8144233710), (70870, 0), (70870, 0), (61642, 8935149562), (61642, 0), (46345, 51367800678), (46345, 37593472152), (46345, 0), (43183, 73187536896), (43183, 80222802219), (43183, 0)]⟩
private def p_29_4_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_29_4_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (15727781863368853135 / 403967136694272 : ℚ), 113047505799⟩,
  ⟨453487, 161606, (235821471588084237863 / 1036999407 : ℚ)⟩,
  ⟨543643, 161606, (308661593939701810727 / 1036999407 : ℚ)⟩,
  ⟨637133, 162333, (383608000942043317799 / 1036999407 : ℚ)⟩,
  ⟨639769, 162333, (385737715686695519783 / 1036999407 : ℚ)⟩,
  ⟨671915, 162333, (411709570839043655207 / 1036999407 : ℚ)⟩,
  ⟨710153, 164376, (440952751864342005287 / 1036999407 : ℚ)⟩,
  ⟨719381, 164376, (448408369339171489319 / 1036999407 : ℚ)⟩,
  ⟨734678, 164376, (460767339919196046887 / 1036999407 : ℚ)⟩,
  ⟨737840, 164376, (463322028091650623015 / 1036999407 : ℚ)⟩,
  ⟨781023, 164376, (498211053819388118567 / 1036999407 : ℚ)⟩
]
private theorem p_29_4_0_0_0_pointwise : p_29_4_0_0_0.Pointwise :=
  pointwise_of_checked p_29_4_0_0_0 p_29_4_0_0_0_chTab p_29_4_0_0_0_chRun p_29_4_0_0_0_frame p_29_4_0_0_0_v0 p_29_4_0_0_0_rest 104274263960587700
    (by decide +kernel) (by decide +kernel) (by rw [p_29_4_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_4_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_4_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_4_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_4_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_29_4_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_29_4_0_0_0_valid : p_29_4_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_4_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_4_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_29_4_0_0_0 _ p_29_4_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_29_4_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_4_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_4_0_0_0
section Prof_p_28_12_4_0_0
def p_28_12_4_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4934, 46345, 239725],
    ![273, 4934, 46345, 239725],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [269724362, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 69120514, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 62966397, 85586292, 104773404, 104773404, 121582440, 149130765, 184161120]
  heightRates := [1346110, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 5808135, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6397035, 4653386, 3761978, 3761978, 3221429, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5296029276]
  lossCap := 166610908553578780
  prefixCap := 168353365262137222
  degCap := 259
  widCap := 4655

private def p_28_12_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![14601, 1042, 298, 0],
  ![14601, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_28_12_4_0_0_seedTab (i : ℕ) : Mass := p_28_12_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_12_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_12_4_0_0.cutWeight 0) i k = p_28_12_4_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_28_12_4_0_0.cutWeight 0) p_28_12_4_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_28_12_4_0_0_seedLimit_eq : p_28_12_4_0_0.seedLimit = (1076964963979 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_12_4_0_0.cutWeight 0) p_28_12_4_0_0.history p_28_12_4_0_0_seedTab p_28_12_4_0_0_seedRun]
  decide +kernel

private def p_28_12_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 14601, 1340],
  ![0, 0, 14601, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_28_12_4_0_0_pointTab (i : ℕ) : Mass := p_28_12_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_12_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_12_4_0_0.cutWeight 2) i k = p_28_12_4_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_28_12_4_0_0.cutWeight 2) p_28_12_4_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_28_12_4_0_0_pointLimit_eq : p_28_12_4_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_12_4_0_0.cutWeight 2) (fun _ => p_28_12_4_0_0.initialMass) p_28_12_4_0_0_pointTab p_28_12_4_0_0_pointRun]
  decide +kernel

private def p_28_12_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2183418710390, 113931466734, 29399955458, 146725990],
  ![2183418710390, 113931466734, 29399955458, 227888807],
  ![2183418710390, 113931466734, 29399955458, 386305297],
  ![2183418710390, 113931466734, 29399955458, 675537243],
  ![2183418710390, 113931466734, 29399955458, 928642053],
  ![2183418710390, 149702401952, 29399955458, 1602582612],
  ![2183418710390, 149702401952, 29399955458, 1602582612],
  ![2183418710390, 150814670005, 29399955458, 1602582612],
  ![2183418710390, 169397855993, 29399955458, 2320875352],
  ![2183418710390, 326998453920, 29399955458, 2767347940],
  ![2183418710390, 326998453920, 34352005816, 3521327440],
  ![2183418710390, 326998453920, 34352005816, 3521327440],
  ![2183418710390, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4126087575],
  ![4998581797968, 598715991384, 93802576032, 5100111056],
  ![8619707947080, 787893292724, 135157691160, 5100111056],
  ![8619707947080, 787893292724, 135157691160, 5100111056],
  ![10651351238640, 978883890174, 199881531360, 5296029276],
  ![18403482054825, 1340159375595, 288568030275, 5296029276],
  ![92448882240000, 1633171606400, 288568030275, 5296029276]
]
private def p_28_12_4_0_0_chTab (i : ℕ) : Mass := p_28_12_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_12_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_12_4_0_0.chargedWeight i k = p_28_12_4_0_0_chTab i k :=
  running_eq_table_fast 21 p_28_12_4_0_0.chargedWeight p_28_12_4_0_0_chTab (by decide) (by decide +kernel)

private def p_28_12_4_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 113931466734), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 35770935218), (15108, 0), (15108, 1112268053), (9818, 18583185988), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4934, 186332927532), (4934, 189177301340), (4934, 0), (4655, 190990597450), (4655, 361275485421), (4655, 293012230805)], [(795023, 29399955458), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (99108, 0), (68451, 0), (68451, 4952050358), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (46345, 50154577857), (46345, 41355115128), (46345, 0), (43183, 64723840200), (43183, 88686498915), (43183, 0)]⟩
private def p_28_12_4_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_28_12_4_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (41849976588771156725 / 807934273388544 : ℚ), 113931466734⟩,
  ⟨492817, 165152, (264732591627019896359 / 1036999407 : ℚ)⟩,
  ⟨557643, 165152, (317107738833705649703 / 1036999407 : ℚ)⟩,
  ⟨658239, 165946, (397741195186429117991 / 1036999407 : ℚ)⟩,
  ⟨663838, 165946, (402264819183131575847 / 1036999407 : ℚ)⟩,
  ⟨695915, (134613395130984088595 / 807934273388544 : ℚ), 412383063852⟩,
  ⟨726572, 167176, (451956008733620586023 / 1036999407 : ℚ)⟩,
  ⟨736629, 167176, (460081403721089173031 / 1036999407 : ℚ)⟩,
  ⟨748678, 167176, (469816203781147739687 / 1036999407 : ℚ)⟩,
  ⟨751840, 167176, (472370891953602315815 / 1036999407 : ℚ)⟩,
  ⟨795023, 167176, (507259917681339811367 / 1036999407 : ℚ)⟩
]
private theorem p_28_12_4_0_0_pointwise : p_28_12_4_0_0.Pointwise :=
  pointwise_of_checked p_28_12_4_0_0 p_28_12_4_0_0_chTab p_28_12_4_0_0_chRun p_28_12_4_0_0_frame p_28_12_4_0_0_v0 p_28_12_4_0_0_rest 107338832132652338
    (by decide +kernel) (by decide +kernel) (by rw [p_28_12_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_12_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_12_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_12_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_12_4_0_0.history (i.val + 1) k :=
  history_step_of_fast p_28_12_4_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_28_12_4_0_0_valid : p_28_12_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_12_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_12_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_28_12_4_0_0 _ p_28_12_4_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_28_12_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_12_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_12_4_0_0
section Prof_p_21_17_1_0_0
def p_21_17_1_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [264043706, 181854249, 160127374, 110930016, 73868263, 92128262, 92128262, 85824601, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 69428058, 86441568, 95116842, 95116842, 122733192, 134496756, 180024055]
  heightRates := [1375190, 2090723, 2400106, 3548112, 5422306, 4310898, 4310898, 4639226, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5780246, 4602566, 4163538, 4163538, 3189240, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 156703953450092336
  prefixCap := 158381106675246978
  degCap := 259
  widCap := 4198

private def p_21_17_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_21_17_1_0_0_seedTab (i : ℕ) : Mass := p_21_17_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_21_17_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_21_17_1_0_0.cutWeight 0) i k = p_21_17_1_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_21_17_1_0_0.cutWeight 0) p_21_17_1_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_21_17_1_0_0_seedLimit_eq : p_21_17_1_0_0.seedLimit = (1088744233542 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_21_17_1_0_0.cutWeight 0) p_21_17_1_0_0.history p_21_17_1_0_0_seedTab p_21_17_1_0_0_seedRun]
  decide +kernel

private def p_21_17_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_21_17_1_0_0_pointTab (i : ℕ) : Mass := p_21_17_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_21_17_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_21_17_1_0_0.cutWeight 2) i k = p_21_17_1_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_21_17_1_0_0.cutWeight 2) p_21_17_1_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_21_17_1_0_0_pointLimit_eq : p_21_17_1_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_21_17_1_0_0.cutWeight 2) (fun _ => p_21_17_1_0_0.initialMass) p_21_17_1_0_0_pointTab p_21_17_1_0_0_pointRun]
  decide +kernel

private def p_21_17_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 357615794],
  ![2137433800070, 111996858742, 28780763954, 528668688],
  ![2137433800070, 111996858742, 28780763954, 807923594],
  ![2137433800070, 177732275084, 28780763954, 1284647604],
  ![2137433800070, 177732275084, 28780763954, 1284647604],
  ![2137433800070, 177732275084, 28780763954, 1284647604],
  ![2137433800070, 196017507909, 28780763954, 1959858158],
  ![2137433800070, 308827238135, 28780763954, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3728258670],
  ![6867609694464, 695871453328, 94739958528, 5044412336],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![14626359957024, 1083329299440, 201773367648, 5370964020],
  ![14626359957024, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_21_17_1_0_0_chTab (i : ℕ) : Mass := p_21_17_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_21_17_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_21_17_1_0_0.chargedWeight i k = p_21_17_1_0_0_chTab i k :=
  running_eq_table_fast 21 p_21_17_1_0_0.chargedWeight p_21_17_1_0_0_chTab (by decide) (by decide +kernel)

private def p_21_17_1_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (45666, 0), (31443, 0), (18219, 65735416342), (18219, 0), (18219, 0), (11689, 18285232825), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4416, 293780250742), (4416, 22018947500), (4416, 0), (4198, 365438898612), (4198, 133363702620), (4198, 428114170415)], [(764383, 28780763954), (596992, 0), (596992, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (109108, 0), (75517, 0), (75517, 11347278038), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (43689, 45677683293), (43689, 27960767652), (43689, 0), (40234, 79072641468), (40234, 58477855212), (40234, 0)]⟩
private def p_21_17_1_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_21_17_1_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨398113, 154293, (196991342474757424679 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨603935, 157775, (360468763352195417639 / 1036999407 : ℚ)⟩,
  ⟨607731, 157775, (9825288698756171099 / 28027011 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 161566, (426024550294941877799 / 1036999407 : ℚ)⟩,
  ⟨697792, 161566, (433236171619208021543 / 1036999407 : ℚ)⟩,
  ⟨720694, 161566, (451739482348352456231 / 1036999407 : ℚ)⟩,
  ⟨724149, 161566, (454530895262909875751 / 1036999407 : ℚ)⟩,
  ⟨764383, 161566, (487037322818424555047 / 1036999407 : ℚ)⟩
]
private theorem p_21_17_1_0_0_pointwise : p_21_17_1_0_0.Pointwise :=
  pointwise_of_checked p_21_17_1_0_0 p_21_17_1_0_0_chTab p_21_17_1_0_0_chRun p_21_17_1_0_0_frame p_21_17_1_0_0_v0 p_21_17_1_0_0_rest 98518752266003526
    (by decide +kernel) (by decide +kernel) (by rw [p_21_17_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_21_17_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_21_17_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_21_17_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_21_17_1_0_0.history (i.val + 1) k :=
  history_step_of_fast p_21_17_1_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_21_17_1_0_0_valid : p_21_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_21_17_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_21_17_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_21_17_1_0_0 _ p_21_17_1_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_21_17_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_21_17_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_21_17_1_0_0
section Prof_p_27_16_0_0_0
def p_27_16_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [254027090, 170784317, 158794835, 120412429, 77665318, 99810478, 99810478, 87168768, 54126560, 41686630, 67995016, 67995016, 66575496, 71622354, 64984869, 84128712, 95116842, 95116842, 119263908, 134496756, 180024055]
  heightRates := [1426468, 2224300, 2422276, 3254158, 5150584, 3965309, 3965309, 4561159, 7473837, 9761160, 5910199, 5910199, 6038926, 5600924, 6190006, 4739995, 4163538, 4163538, 3286285, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 156154214511923932
  prefixCap := 157866832814227374
  degCap := 259
  widCap := 4198

private def p_27_16_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![70976, 4566, 1290, 0],
  ![70976, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![106464, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_27_16_0_0_0_seedTab (i : ℕ) : Mass := p_27_16_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 0) i k = p_27_16_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_27_16_0_0_0_seedLimit_eq : p_27_16_0_0_0.seedLimit = (1081731224382 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0.history p_27_16_0_0_0_seedTab p_27_16_0_0_0_seedRun]
  decide +kernel

private def p_27_16_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 70976, 5856],
  ![0, 0, 70976, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 106464, 8784],
  ![0, 0, 502000, 8784]
]
private def p_27_16_0_0_0_pointTab (i : ℕ) : Mass := p_27_16_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 2) i k = p_27_16_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_27_16_0_0_0.cutWeight 2) p_27_16_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_27_16_0_0_0_pointLimit_eq : p_27_16_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_27_16_0_0_0.cutWeight 2) (fun _ => p_27_16_0_0_0.initialMass) p_27_16_0_0_0_pointTab p_27_16_0_0_0_pointRun]
  decide +kernel

private def p_27_16_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1826708804190, 107296079768, 27688952810, 155485012],
  ![1826708804190, 107296079768, 27688952810, 242448700],
  ![1826708804190, 108437301947, 27688952810, 360919124],
  ![1826708804190, 108437301947, 27688952810, 484869542],
  ![1826708804190, 108437301947, 27688952810, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1249757566],
  ![2118377585072, 188162236292, 29743522444, 2047831338],
  ![2118377585072, 318638267050, 29743522444, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3109770988326, 406700353338, 46196418330, 3612595980],
  ![3109770988326, 406700353338, 46196418330, 3992553870],
  ![5971119462912, 657797564960, 92205068352, 5195034520],
  ![6478598342304, 717890400828, 122700726180, 5370964020],
  ![6478598342304, 717890400828, 122700726180, 5370964020],
  ![12697312701312, 1033253239080, 196069864752, 5402652540],
  ![13741264567008, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_27_16_0_0_0_chTab (i : ℕ) : Mass := p_27_16_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_27_16_0_0_0.chargedWeight i k = p_27_16_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_27_16_0_0_0.chargedWeight p_27_16_0_0_0_chTab (by decide) (by decide +kernel)

private def p_27_16_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 107296079768), (116329, 0), (56327, 1141222179), (48921, 0), (33662, 0), (19490, 79724934345), (19490, 0), (19490, 0), (10936, 0), (7704, 130476030758), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 65231750090), (6977, 0), (4416, 251097211622), (4416, 60092835868), (4416, 0), (4198, 315362838252), (4198, 183439762980), (4198, 428114170415)], [(781023, 27688952810), (596992, 0), (571432, 0), (392432, 0), (237380, 0), (171633, 2054569634), (171633, 0), (167053, 0), (109108, 0), (70870, 0), (70870, 7517746324), (70870, 0), (70870, 0), (61642, 8935149562), (61642, 0), (43689, 46008650022), (43689, 30495657828), (43689, 0), (40234, 73369138572), (40234, 64181358108), (40234, 0)]⟩
private def p_27_16_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_27_16_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (37419789110289069887 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨209591, (58070589138100254527 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨388591, 149820, (192912082328418666023 / 1036999407 : ℚ)⟩,
  ⟨543643, 161606, (308661593939701810727 / 1036999407 : ℚ)⟩,
  ⟨609390, 162333, (361193480395424941607 / 1036999407 : ℚ)⟩,
  ⟨613970, 162333, (364893819367544473127 / 1036999407 : ℚ)⟩,
  ⟨671915, 162333, (411709570839043655207 / 1036999407 : ℚ)⟩,
  ⟨710153, 164894, (440534241910726739495 / 1036999407 : ℚ)⟩,
  ⟨719381, 164894, (447989859385556223527 / 1036999407 : ℚ)⟩,
  ⟨737334, 164894, (462494703395700753959 / 1036999407 : ℚ)⟩,
  ⟨740789, 164894, (465286116310258173479 / 1036999407 : ℚ)⟩,
  ⟨781023, 164894, (497792543865772852775 / 1036999407 : ℚ)⟩
]
private theorem p_27_16_0_0_0_pointwise : p_27_16_0_0_0.Pointwise :=
  pointwise_of_checked p_27_16_0_0_0 p_27_16_0_0_0_chTab p_27_16_0_0_0_chRun p_27_16_0_0_0_frame p_27_16_0_0_0_v0 p_27_16_0_0_0_rest 102110926590446804
    (by decide +kernel) (by decide +kernel) (by rw [p_27_16_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_27_16_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_27_16_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_27_16_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_27_16_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_27_16_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_27_16_0_0_0_valid : p_27_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_27_16_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_27_16_0_0_0 _ p_27_16_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_27_16_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_27_16_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_27_16_0_0_0
section Prof_p_28_24_0_0_0
def p_28_24_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [269724362, 181854249, 160127374, 110930016, 73868263, 92128262, 92128262, 79069477, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1346110, 2090723, 2400106, 3548112, 5422306, 4310898, 4310898, 5053543, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 164009895437173814
  prefixCap := 165752352145732256
  degCap := 259
  widCap := 4198

private def p_28_24_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_28_24_0_0_0_seedTab (i : ℕ) : Mass := p_28_24_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_24_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_24_0_0_0.cutWeight 0) i k = p_28_24_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_28_24_0_0_0.cutWeight 0) p_28_24_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_28_24_0_0_0_seedLimit_eq : p_28_24_0_0_0.seedLimit = (1089089737788 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_24_0_0_0.cutWeight 0) p_28_24_0_0_0.history p_28_24_0_0_0_seedTab p_28_24_0_0_0_seedRun]
  decide +kernel

private def p_28_24_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def p_28_24_0_0_0_pointTab (i : ℕ) : Mass := p_28_24_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_24_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_24_0_0_0.cutWeight 2) i k = p_28_24_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_28_24_0_0_0.cutWeight 2) p_28_24_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_28_24_0_0_0_pointLimit_eq : p_28_24_0_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_24_0_0_0.cutWeight 2) (fun _ => p_28_24_0_0_0.initialMass) p_28_24_0_0_0_pointTab p_28_24_0_0_0_pointRun]
  decide +kernel

private def p_28_24_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2183418710390, 113931466734, 29399955458, 146725990],
  ![2183418710390, 113931466734, 29399955458, 227888807],
  ![2183418710390, 113931466734, 29399955458, 357615794],
  ![2183418710390, 113931466734, 29399955458, 528668688],
  ![2183418710390, 113931466734, 29399955458, 807923594],
  ![2183418710390, 177732275084, 29399955458, 1284647604],
  ![2183418710390, 177732275084, 29399955458, 1284647604],
  ![2183418710390, 177732275084, 29399955458, 1384670782],
  ![2183418710390, 177732275084, 29399955458, 2320875352],
  ![2183418710390, 326998453920, 29399955458, 2767347940],
  ![2183418710390, 326998453920, 34352005816, 3521327440],
  ![2183418710390, 326998453920, 34352005816, 3521327440],
  ![2183418710390, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def p_28_24_0_0_0_chTab (i : ℕ) : Mass := p_28_24_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_24_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_24_0_0_0.chargedWeight i k = p_28_24_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_28_24_0_0_0.chargedWeight p_28_24_0_0_0_chTab (by decide) (by decide +kernel)

private def p_28_24_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 113931466734), (125143, 0), (60646, 0), (45666, 0), (31443, 0), (18219, 63800808350), (18219, 0), (18219, 0), (9818, 0), (6958, 149266178836), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(795023, 29399955458), (596992, 0), (596992, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (99108, 0), (68451, 0), (68451, 4952050358), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def p_28_24_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_28_24_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (41849976588771156725 / 807934273388544 : ℚ), 113931466734⟩,
  ⟨428753, 165152, (212973090336656213543 / 1036999407 : ℚ)⟩,
  ⟨557643, 165152, (317107738833705649703 / 1036999407 : ℚ)⟩,
  ⟨634575, 165946, (378622238540962612775 / 1036999407 : ℚ)⟩,
  ⟨638371, 165946, (381689157042745525799 / 1036999407 : ℚ)⟩,
  ⟨695915, (134613395130984088595 / 807934273388544 : ℚ), 412383063852⟩,
  ⟨726572, 167694, (451537498780005320231 / 1036999407 : ℚ)⟩,
  ⟨736629, 167694, (459662893767473907239 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_28_24_0_0_0_pointwise : p_28_24_0_0_0.Pointwise :=
  pointwise_of_checked p_28_24_0_0_0 p_28_24_0_0_0_chTab p_28_24_0_0_0_chRun p_28_24_0_0_0_frame p_28_24_0_0_0_v0 p_28_24_0_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_28_24_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_24_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_24_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_24_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_24_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_28_24_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_28_24_0_0_0_valid : p_28_24_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_24_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_24_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_28_24_0_0_0 _ p_28_24_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_28_24_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_24_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_24_0_0_0
section Prof_p_26_24_8_0_0
def p_26_24_8_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4416, 43689, 211338],
    ![273, 4416, 43689, 211338],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [256622690, 170784317, 158794835, 120412429, 77665318, 99810478, 99810478, 80490684, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 56481051, 78449220, 95116842, 95116842, 112329435, 134496756, 180024055]
  heightRates := [1413180, 2224300, 2422276, 3254158, 5150584, 3965309, 3965309, 4956164, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7154092, 5096409, 4163538, 4163538, 3499500, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5753178000]
  lossCap := 159451413485986446
  prefixCap := 161193870194544888
  degCap := 259
  widCap := 4198

private def p_26_24_8_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_26_24_8_0_0_seedTab (i : ℕ) : Mass := p_26_24_8_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_26_24_8_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_26_24_8_0_0.cutWeight 0) i k = p_26_24_8_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_26_24_8_0_0.cutWeight 0) p_26_24_8_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_26_24_8_0_0_seedLimit_eq : p_26_24_8_0_0.seedLimit = (1080371262726 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_26_24_8_0_0.cutWeight 0) p_26_24_8_0_0.history p_26_24_8_0_0_seedTab p_26_24_8_0_0_seedRun]
  decide +kernel

private def p_26_24_8_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def p_26_24_8_0_0_pointTab (i : ℕ) : Mass := p_26_24_8_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_26_24_8_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_26_24_8_0_0.cutWeight 2) i k = p_26_24_8_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_26_24_8_0_0.cutWeight 2) p_26_24_8_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_26_24_8_0_0_pointLimit_eq : p_26_24_8_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_26_24_8_0_0.cutWeight 2) (fun _ => p_26_24_8_0_0.initialMass) p_26_24_8_0_0_pointTab p_26_24_8_0_0_pointRun]
  decide +kernel

private def p_26_24_8_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1845373763790, 108192044960, 27971873210, 154036620],
  ![1845373763790, 108192044960, 27971873210, 242448700],
  ![1845373763790, 108437301947, 27971873210, 360919124],
  ![1845373763790, 108437301947, 27971873210, 484869542],
  ![1845373763790, 108437301947, 27971873210, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1357988936],
  ![2118377585072, 188162236292, 29743522444, 2557327488],
  ![2118377585072, 330042516830, 29743522444, 2800824986],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4614389340],
  ![3935954265840, 555373052748, 85980345120, 5585664264],
  ![6478598342304, 717890400828, 122700726180, 5585664264],
  ![6478598342304, 717890400828, 122700726180, 5585664264],
  ![9105760989405, 927327631050, 184669591140, 5753178000],
  ![13741264567008, 1216693002060, 260251222860, 5753178000],
  ![90372075610000, 1644807172475, 260251222860, 5753178000]
]
private def p_26_24_8_0_0_chTab (i : ℕ) : Mass := p_26_24_8_0_0_chTabList.getD i (fun _ => 0)
private theorem p_26_24_8_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_26_24_8_0_0.chargedWeight i k = p_26_24_8_0_0_chTab i k :=
  running_eq_table_fast 21 p_26_24_8_0_0.chargedWeight p_26_24_8_0_0_chTab (by decide) (by decide +kernel)

private def p_26_24_8_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 108192044960), (116329, 0), (56327, 245256987), (48921, 0), (33662, 0), (19490, 79724934345), (19490, 0), (19490, 0), (9087, 0), (6469, 141880280538), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4416, 134198125890), (4416, 162517348080), (4416, 0), (4198, 209437230222), (4198, 289365371010), (4198, 428114170415)], [(795023, 27971873210), (596992, 0), (571432, 0), (392432, 0), (237380, 0), (171633, 1771649234), (171633, 0), (167053, 0), (91720, 0), (68451, 0), (68451, 3178640676), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (43689, 45268889400), (43689, 36720381060), (43689, 0), (40234, 61968864960), (40234, 75581631720), (40234, 0)]⟩
private def p_26_24_8_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_26_24_8_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (47801753564932044743 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨223591, (68452553592743229383 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨402591, (130143747540332065259 / 807934273388544 : ℚ), 188162236292⟩,
  ⟨557643, 165641, (316712658974018651687 / 1036999407 : ℚ)⟩,
  ⟨623390, 166479, (369154864725395654183 / 1036999407 : ℚ)⟩,
  ⟨627970, 166479, (372855203697515185703 / 1036999407 : ℚ)⟩,
  ⟨703303, 166479, (433719316314694370855 / 1036999407 : ℚ)⟩,
  ⟨726572, 167694, (451537498780005320231 / 1036999407 : ℚ)⟩,
  ⟨741801, 167694, (463841529829439456807 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_26_24_8_0_0_pointwise : p_26_24_8_0_0.Pointwise :=
  pointwise_of_checked p_26_24_8_0_0 p_26_24_8_0_0_chTab p_26_24_8_0_0_chRun p_26_24_8_0_0_frame p_26_24_8_0_0_v0 p_26_24_8_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_26_24_8_0_0_seedLimit_eq]; decide +kernel)

private theorem p_26_24_8_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_26_24_8_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_26_24_8_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_26_24_8_0_0.history (i.val + 1) k :=
  history_step_of_fast p_26_24_8_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, none, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_26_24_8_0_0_valid : p_26_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_26_24_8_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_24_8_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_26_24_8_0_0 _ p_26_24_8_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_26_24_8_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_26_24_8_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_26_24_8_0_0
section Prof_p_22_16_16_0_0
def p_22_16_16_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [256622690, 170784317, 154068735, 110930016, 73868263, 92128262, 92128262, 85824601, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 68162430, 82527148, 87954612, 87954612, 118111686, 125229006, 177461700]
  heightRates := [1413180, 2224300, 2500906, 3548112, 5422306, 4310898, 4310898, 4639226, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5895018, 4835159, 4521504, 4521504, 3318516, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 157734821106673949
  prefixCap := 159477277815232391
  degCap := 259
  widCap := 3899

private def p_22_16_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_22_16_16_0_0_seedTab (i : ℕ) : Mass := p_22_16_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_22_16_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_22_16_16_0_0.cutWeight 0) i k = p_22_16_16_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_22_16_16_0_0.cutWeight 0) p_22_16_16_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_22_16_16_0_0_seedLimit_eq : p_22_16_16_0_0.seedLimit = (1071347610108 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_22_16_16_0_0.cutWeight 0) p_22_16_16_0_0.history p_22_16_16_0_0_seedTab p_22_16_16_0_0_seedRun]
  decide +kernel

private def p_22_16_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_22_16_16_0_0_pointTab (i : ℕ) : Mass := p_22_16_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_22_16_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_22_16_16_0_0.cutWeight 2) i k = p_22_16_16_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_22_16_16_0_0.cutWeight 2) p_22_16_16_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_22_16_16_0_0_pointLimit_eq : p_22_16_16_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_22_16_16_0_0.cutWeight 2) (fun _ => p_22_16_16_0_0.initialMass) p_22_16_16_0_0_pointTab p_22_16_16_0_0_pointRun]
  decide +kernel

private def p_22_16_16_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1845373763790, 108192044960, 27971873210, 154036620],
  ![1845373763790, 108192044960, 27971873210, 242448700],
  ![1845373763790, 108192044960, 27971873210, 372634994],
  ![1845373763790, 108192044960, 27971873210, 528668688],
  ![1845373763790, 108192044960, 27971873210, 807923594],
  ![1845373763790, 177732275084, 27971873210, 1284647604],
  ![1845373763790, 177732275084, 27971873210, 1284647604],
  ![1845373763790, 177732275084, 27971873210, 1284647604],
  ![1845373763790, 196017507909, 27971873210, 1959858158],
  ![1845373763790, 308827238135, 27971873210, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3802286610],
  ![6556616854304, 699397417592, 90449754208, 5299334264],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![14075605843992, 1072254149532, 194175611784, 5832740160],
  ![14075605843992, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_22_16_16_0_0_chTab (i : ℕ) : Mass := p_22_16_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_22_16_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_22_16_16_0_0.chargedWeight i k = p_22_16_16_0_0_chTab i k :=
  running_eq_table_fast 21 p_22_16_16_0_0.chargedWeight p_22_16_16_0_0_chTab (by decide) (by decide +kernel)

private def p_22_16_16_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 108192044960), (116329, 0), (56327, 0), (45666, 0), (31443, 0), (18219, 69540230124), (18219, 0), (18219, 0), (11689, 18285232825), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4077, 297306215006), (4077, 0), (4077, 0), (3899, 372856731940), (3899, 60759763062), (3899, 518999755906)], [(795023, 27971873210), (596992, 0), (571432, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (109108, 0), (75517, 0), (75517, 12156168782), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (41299, 41387478973), (41299, 23011695272), (41299, 0), (38465, 80714162304), (38465, 48142514826), (38465, 0)]⟩
private def p_22_16_16_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_22_16_16_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (47801753564932044743 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨223591, (68452553592743229383 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨428753, 163903, (213982200244118504999 / 1036999407 : ℚ)⟩,
  ⟨557643, 163903, (318116848741167941159 / 1036999407 : ℚ)⟩,
  ⟨634575, 164585, (379721837087044421159 / 1036999407 : ℚ)⟩,
  ⟨638371, 164585, (382788755588827334183 / 1036999407 : ℚ)⟩,
  ⟨685915, 168033, (418415425308168570407 / 1036999407 : ℚ)⟩,
  ⟨719506, 168033, (445554745485563151911 / 1036999407 : ℚ)⟩,
  ⟨728432, 168033, (452766366809829295655 / 1036999407 : ℚ)⟩,
  ⟨753724, 168033, (473200640452372350503 / 1036999407 : ℚ)⟩,
  ⟨756558, 168033, (475490326183155484199 / 1036999407 : ℚ)⟩,
  ⟨795023, 168033, (506567518009045829159 / 1036999407 : ℚ)⟩
]
private theorem p_22_16_16_0_0_pointwise : p_22_16_16_0_0.Pointwise :=
  pointwise_of_checked p_22_16_16_0_0 p_22_16_16_0_0_chTab p_22_16_16_0_0_chRun p_22_16_16_0_0_frame p_22_16_16_0_0_v0 p_22_16_16_0_0_rest 103934070317332262
    (by decide +kernel) (by decide +kernel) (by rw [p_22_16_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_22_16_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_22_16_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_22_16_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_22_16_16_0_0.history (i.val + 1) k :=
  history_step_of_fast p_22_16_16_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_22_16_16_0_0_valid : p_22_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_22_16_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_16_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_22_16_16_0_0 _ p_22_16_16_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_22_16_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_22_16_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_22_16_16_0_0
section Prof_p_29_29_29_0_0
def p_29_29_29_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [264043706, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 55215423, 74534800, 87954612, 87954612, 107707929, 125229006, 177461700]
  heightRates := [1375190, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7318558, 5369295, 4521504, 4521504, 3660040, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 154873050800327518
  prefixCap := 156550204025482160
  degCap := 259
  widCap := 3899

private def p_29_29_29_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_29_29_29_0_0_seedTab (i : ℕ) : Mass := p_29_29_29_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 0) i k = p_29_29_29_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_29_29_29_0_0_seedLimit_eq : p_29_29_29_0_0.seedLimit = (1043323828684 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0.history p_29_29_29_0_0_seedTab p_29_29_29_0_0_seedRun]
  decide +kernel

private def p_29_29_29_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def p_29_29_29_0_0_pointTab (i : ℕ) : Mass := p_29_29_29_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 2) i k = p_29_29_29_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_29_29_29_0_0.cutWeight 2) p_29_29_29_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_29_29_29_0_0_pointLimit_eq : p_29_29_29_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_29_29_0_0.cutWeight 2) (fun _ => p_29_29_29_0_0.initialMass) p_29_29_29_0_0_pointTab p_29_29_29_0_0_pointRun]
  decide +kernel

private def p_29_29_29_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 386305297],
  ![2137433800070, 111996858742, 28780763954, 675537243],
  ![2137433800070, 111996858742, 28780763954, 928642053],
  ![2137433800070, 149702401952, 28780763954, 1602582612],
  ![2137433800070, 149702401952, 28780763954, 1602582612],
  ![2137433800070, 149702401952, 28780763954, 1657087062],
  ![2137433800070, 158663020996, 28780763954, 2557327488],
  ![2137433800070, 330042516830, 28780763954, 2800824986],
  ![2137433800070, 330042516830, 32922163120, 3679614500],
  ![2137433800070, 330042516830, 32922163120, 3679614500],
  ![2137433800070, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4720469910],
  ![3739559985600, 554111204740, 81690140800, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![8731127848527, 913860255690, 177071835276, 6017105760],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_29_29_29_0_0_chTab (i : ℕ) : Mass := p_29_29_29_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_29_29_0_0.chargedWeight i k = p_29_29_29_0_0_chTab i k :=
  running_eq_table_fast 21 p_29_29_29_0_0.chargedWeight p_29_29_29_0_0_chTab (by decide) (by decide +kernel)

private def p_29_29_29_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 37705543210), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4077, 132936277882), (4077, 113534849012), (4077, 0), (3899, 246214201938), (3899, 219153656904), (3899, 518999755906)], [(764383, 28780763954), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 4141399166), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (41299, 40978685080), (41299, 31771308680), (41299, 0), (38465, 63610385796), (38465, 65246291334), (38465, 0)]⟩
private def p_29_29_29_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_29_29_29_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨462177, 159513, (244533426858032907815 / 1036999407 : ℚ)⟩,
  ⟨527003, 159513, (296908574064718661159 / 1036999407 : ℚ)⟩,
  ⟨627599, 160351, (377506481309413033511 / 1036999407 : ℚ)⟩,
  ⟨633198, 160351, (382030105306115491367 / 1036999407 : ℚ)⟩,
  ⟨672663, 160351, (413915231405394380327 / 1036999407 : ℚ)⟩,
  ⟨695932, 160351, (432715054012872410663 / 1036999407 : ℚ)⟩,
  ⟨711161, 161905, (443763555201460749863 / 1036999407 : ℚ)⟩,
  ⟨723084, 161905, (453396555543072359975 / 1036999407 : ℚ)⟩,
  ⟨725918, 161905, (455686241273855493671 / 1036999407 : ℚ)⟩,
  ⟨764383, 161905, (486763433099745838631 / 1036999407 : ℚ)⟩
]
private theorem p_29_29_29_0_0_pointwise : p_29_29_29_0_0.Pointwise :=
  pointwise_of_checked p_29_29_29_0_0 p_29_29_29_0_0_chTab p_29_29_29_0_0_chRun p_29_29_29_0_0_frame p_29_29_29_0_0_v0 p_29_29_29_0_0_rest 97238904656779687
    (by decide +kernel) (by decide +kernel) (by rw [p_29_29_29_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_29_29_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_29_29_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_29_29_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_29_29_0_0.history (i.val + 1) k :=
  history_step_of_fast p_29_29_29_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_29_29_29_0_0_valid : p_29_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_29_29_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_29_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_29_29_29_0_0 _ p_29_29_29_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_29_29_29_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_29_29_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_29_29_0_0
section Prof_pk1_14_14_14
def pk1_14_14_14 : Profile where
  helperShape := ![⟨354, 491, 109, 5084⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14961, 169370, 779145, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 4946, 44730, 211338],
    ![273, 4946, 44730, 211338],
    ![(479528 / 1849 : ℚ), 4946, 44730, 211338]
  ]
  degreeRates := [225687869, 144982762, 122024567, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63931441, 59641845, 87949496, 112679472, 112679472, 124006899, 157801950, 186497715]
  heightRates := [1649193, 2662479, 3209062, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6298053, 6764740, 4521762, 3487341, 3487341, 3153610, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5184534840]
  lossCap := 150787580987748664
  prefixCap := 152496203855204635
  degCap := 259
  widCap := 4946

private def pk1_14_14_14_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def pk1_14_14_14_seedTab (i : ℕ) : Mass := pk1_14_14_14_seedTabList.getD i (fun _ => 0)
private theorem pk1_14_14_14_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_14.cutWeight 0) i k = pk1_14_14_14_seedTab i k :=
  running_eq_table_fast 21 (pk1_14_14_14.cutWeight 0) pk1_14_14_14_seedTab (by decide) (by decide +kernel)
private theorem pk1_14_14_14_seedLimit_eq : pk1_14_14_14.seedLimit = (1003399213567 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_14_14_14.cutWeight 0) pk1_14_14_14.history pk1_14_14_14_seedTab pk1_14_14_14_seedRun]
  decide +kernel

private def pk1_14_14_14_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def pk1_14_14_14_pointTab (i : ℕ) : Mass := pk1_14_14_14_pointTabList.getD i (fun _ => 0)
private theorem pk1_14_14_14_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_14.cutWeight 2) i k = pk1_14_14_14_pointTab i k :=
  running_eq_table_fast 21 (pk1_14_14_14.cutWeight 2) pk1_14_14_14_pointTab (by decide) (by decide +kernel)
private theorem pk1_14_14_14_pointLimit_eq : pk1_14_14_14.pointLimit = 425532456384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_14_14_14.cutWeight 2) (fun _ => pk1_14_14_14.initialMass) pk1_14_14_14_pointTab pk1_14_14_14_pointRun]
  decide +kernel

private def pk1_14_14_14_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1147397125996, 94597263170, 24599977721, 179762037],
  ![1147397125996, 94597263170, 24599977721, 290210211],
  ![1147397125996, 94597263170, 24599977721, 478150238],
  ![1147397125996, 94597263170, 24599977721, 675537243],
  ![1147397125996, 94597263170, 24599977721, 928642053],
  ![1147397125996, 149702401952, 24599977721, 1602582612],
  ![1147397125996, 149702401952, 24599977721, 1602582612],
  ![1147397125996, 149702401952, 24599977721, 1657087062],
  ![1147397125996, 158663020996, 24599977721, 2557327488],
  ![1147397125996, 330042516830, 24599977721, 2800824986],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3679614500],
  ![1507090116840, 330042516830, 32922163120, 3742951792],
  ![2917447378594, 433360830405, 41235779445, 4062244185],
  ![2917447378594, 444864477295, 41235779445, 4363257300],
  ![4412602113312, 562832917784, 96392647616, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 966200618700, 203867341956, 5184534840],
  ![21603402558900, 1414661468640, 305346773250, 5184534840],
  ![93621852930000, 1626599967175, 305346773250, 5184534840]
]
private def pk1_14_14_14_chTab (i : ℕ) : Mass := pk1_14_14_14_chTabList.getD i (fun _ => 0)
private theorem pk1_14_14_14_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_14_14_14.chargedWeight i k = pk1_14_14_14_chTab i k :=
  running_eq_table_fast 21 pk1_14_14_14.chargedWeight pk1_14_14_14_chTab (by decide) (by decide +kernel)

private def pk1_14_14_14_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169370, 779145, [(169370, 94597263170), (95785, 0), (46260, 0), (37697, 0), (26010, 0), (15108, 55105138782), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 103318313575), (5631, 11503646890), (5263, 117968440489), (5263, 269944189756), (5263, 0), (4946, 133423511160), (4946, 448460849940), (4946, 211938498535)], [(779145, 24599977721), (596992, 0), (469243, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 8322185399), (68451, 0), (68451, 0), (53222, 8313616325), (53222, 0), (49405, 55156868171), (49405, 48963871264), (49405, 0), (44730, 58510823076), (44730, 101479431294), (44730, 0)]⟩
private def pk1_14_14_14_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def pk1_14_14_14_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨182153, (49071153826593141641 / 807934273388544 : ℚ), 94597263170⟩,
  ⟨309902, 154262, (125747698247355614759 / 1036999407 : ℚ)⟩,
  ⟨476939, 162901, (253722871283554207271 / 1036999407 : ℚ)⟩,
  ⟨541765, 162901, (306098018490239960615 / 1036999407 : ℚ)⟩,
  ⟨642361, 163739, (386695925734934332967 / 1036999407 : ℚ)⟩,
  ⟨647960, 163739, (391219549731636790823 / 1036999407 : ℚ)⟩,
  ⟨687425, 163739, (423104675830915679783 / 1036999407 : ℚ)⟩,
  ⟨710694, 163739, (441904498438393710119 / 1036999407 : ℚ)⟩,
  ⟨725923, 163739, (454208529487827846695 / 1036999407 : ℚ)⟩,
  ⟨729740, 163739, (457292414609351919143 / 1036999407 : ℚ)⟩,
  ⟨734415, 163739, (461069507337443362343 / 1036999407 : ℚ)⟩,
  ⟨779145, 164107, (496911087573505951271 / 1036999407 : ℚ)⟩
]
private theorem pk1_14_14_14_pointwise : pk1_14_14_14.Pointwise :=
  pointwise_of_checked pk1_14_14_14 pk1_14_14_14_chTab pk1_14_14_14_chRun pk1_14_14_14_frame pk1_14_14_14_v0 pk1_14_14_14_rest 105460844820400394
    (by decide +kernel) (by decide +kernel) (by rw [pk1_14_14_14_seedLimit_eq]; decide +kernel)

private theorem pk1_14_14_14_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_14_14_14.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_14_14_14.movingShape j) (WideData.reserve j) true k) ≤
      pk1_14_14_14.history (i.val + 1) k :=
  history_step_of_fast pk1_14_14_14 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem pk1_14_14_14_valid : pk1_14_14_14.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_14_14_14_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_14_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk1_14_14_14 _ pk1_14_14_14_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk1_14_14_14_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_14_14_14_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_14_14_14
section Prof_pk1_26_26_24
def pk1_26_26_24 : Profile where
  helperShape := ![⟨354, 491, 109, 5918⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14961, 172666, 795625, 4115809],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [241220735, 155195700, 146426853, 120412429, 77665318, 99810478, 99810478, 80490684, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 55215423, 74534800, 87954612, 87954612, 107707929, 125229006, 177461700]
  heightRates := [1521399, 2482157, 2630796, 3254158, 5150584, 3965309, 3965309, 4956164, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7318558, 5369295, 4521504, 4521504, 3660040, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 153663039770625858
  prefixCap := 155406786704873429
  degCap := 259
  widCap := 3899

private def pk1_26_26_24_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def pk1_26_26_24_seedTab (i : ℕ) : Mass := pk1_26_26_24_seedTabList.getD i (fun _ => 0)
private theorem pk1_26_26_24_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24.cutWeight 0) i k = pk1_26_26_24_seedTab i k :=
  running_eq_table_fast 21 (pk1_26_26_24.cutWeight 0) pk1_26_26_24_seedTab (by decide) (by decide +kernel)
private theorem pk1_26_26_24_seedLimit_eq : pk1_26_26_24.seedLimit = (1047586259971 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_26_26_24.cutWeight 0) pk1_26_26_24.history pk1_26_26_24_seedTab pk1_26_26_24_seedRun]
  decide +kernel

private def pk1_26_26_24_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def pk1_26_26_24_pointTab (i : ℕ) : Mass := pk1_26_26_24_pointTabList.getD i (fun _ => 0)
private theorem pk1_26_26_24_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24.cutWeight 2) i k = pk1_26_26_24_pointTab i k :=
  running_eq_table_fast 21 (pk1_26_26_24.cutWeight 2) pk1_26_26_24_pointTab (by decide) (by decide +kernel)
private theorem pk1_26_26_24_pointLimit_eq : pk1_26_26_24.pointLimit = 435557016256 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_26_26_24.cutWeight 2) (fun _ => pk1_26_26_24.initialMass) pk1_26_26_24_pointTab pk1_26_26_24_pointRun]
  decide +kernel

private def pk1_26_26_24_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1427544309730, 101149960052, 26293060115, 165832491],
  ![1427544309730, 101149960052, 26293060115, 270555113],
  ![1553881764036, 104206397565, 26293060115, 391988604],
  ![1553881764036, 104206397565, 26293060115, 484869542],
  ![1553881764036, 104206397565, 26293060115, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1357988936],
  ![2118377585072, 188162236292, 29743522444, 2557327488],
  ![2118377585072, 330042516830, 29743522444, 2800824986],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4720469910],
  ![3739559985600, 554111204740, 81690140800, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![8731127848527, 913860255690, 177071835276, 6017105760],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def pk1_26_26_24_chTab (i : ℕ) : Mass := pk1_26_26_24_chTabList.getD i (fun _ => 0)
private theorem pk1_26_26_24_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_26_26_24.chargedWeight i k = pk1_26_26_24_chTab i k :=
  running_eq_table_fast 21 pk1_26_26_24.chargedWeight pk1_26_26_24_chTab (by decide) (by decide +kernel)

private def pk1_26_26_24_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172666, 795625, [(172666, 101149960052), (103917, 0), (50245, 3056437513), (48921, 0), (33662, 0), (19490, 83955838727), (19490, 0), (19490, 0), (9087, 0), (6469, 141880280538), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4077, 132936277882), (4077, 113534849012), (4077, 0), (3899, 246214201938), (3899, 219153656904), (3899, 518999755906)], [(795625, 26293060115), (596992, 0), (509692, 0), (392432, 0), (237380, 0), (171633, 3450462329), (171633, 0), (167053, 0), (91720, 0), (68451, 0), (68451, 3178640676), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (41299, 40978685080), (41299, 31771308680), (41299, 0), (38465, 63610385796), (38465, 65246291334), (38465, 0)]⟩
private def pk1_26_26_24_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def pk1_26_26_24_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198633, (55590767871151597787 / 807934273388544 : ℚ), 101149960052⟩,
  ⟨285933, (30738476512364483549 / 201983568347136 : ℚ), 104206397565⟩,
  ⟨403193, (130630123972911968747 / 807934273388544 : ℚ), 188162236292⟩,
  ⟨558245, 166197, (316749823950594524711 / 1036999407 : ℚ)⟩,
  ⟨623992, 167035, (369192029701971527207 / 1036999407 : ℚ)⟩,
  ⟨628572, 167035, (10078172126326785371 / 28027011 : ℚ)⟩,
  ⟨703905, 167035, (433756481291270243879 / 1036999407 : ℚ)⟩,
  ⟨727174, 168589, (451300774037902476839 / 1036999407 : ℚ)⟩,
  ⟨742403, 168589, (463604805087336613415 / 1036999407 : ℚ)⟩,
  ⟨754326, 168589, (473237805428948223527 / 1036999407 : ℚ)⟩,
  ⟨757160, 168589, (475527491159731357223 / 1036999407 : ℚ)⟩,
  ⟨795625, 168589, (506604682985621702183 / 1036999407 : ℚ)⟩
]
private theorem pk1_26_26_24_pointwise : pk1_26_26_24.Pointwise :=
  pointwise_of_checked pk1_26_26_24 pk1_26_26_24_chTab pk1_26_26_24_chRun pk1_26_26_24_frame pk1_26_26_24_v0 pk1_26_26_24_rest 104262311618268870
    (by decide +kernel) (by decide +kernel) (by rw [pk1_26_26_24_seedLimit_eq]; decide +kernel)

private theorem pk1_26_26_24_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_26_26_24.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_26_26_24.movingShape j) (WideData.reserve j) true k) ≤
      pk1_26_26_24.history (i.val + 1) k :=
  history_step_of_fast pk1_26_26_24 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem pk1_26_26_24_valid : pk1_26_26_24.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_26_26_24_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_24_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk1_26_26_24 _ pk1_26_26_24_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk1_26_26_24_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_26_26_24_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_26_26_24
section Prof_h1p_raw_hvy
def h1p_raw_hvy : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨370, 515, 113, 6501⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8892, 111297, 596992, 2876416],
    ![4357, 53837, 548851, 2876416],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [253244812, 170008382, 143829904, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1430472, 2235711, 2687772, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 156308876841460462
  prefixCap := 158051340133527692
  degCap := 259
  widCap := 4198

private def h1p_raw_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6501, 402, 113, 0],
  ![6501, 402, 113, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def h1p_raw_hvy_seedTab (i : ℕ) : Mass := h1p_raw_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_raw_hvy.cutWeight 0) i k = h1p_raw_hvy_seedTab i k :=
  running_eq_table_fast 21 (h1p_raw_hvy.cutWeight 0) h1p_raw_hvy_seedTab (by decide) (by decide +kernel)
private theorem h1p_raw_hvy_seedLimit_eq : h1p_raw_hvy.seedLimit = (1039785183912 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_raw_hvy.cutWeight 0) h1p_raw_hvy.history h1p_raw_hvy_seedTab h1p_raw_hvy_seedRun]
  decide +kernel

private def h1p_raw_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6501, 515],
  ![0, 0, 6501, 515],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def h1p_raw_hvy_pointTab (i : ℕ) : Mass := h1p_raw_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_raw_hvy.cutWeight 2) i k = h1p_raw_hvy_pointTab i k :=
  running_eq_table_fast 21 (h1p_raw_hvy.cutWeight 2) h1p_raw_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_raw_hvy_pointLimit_eq : h1p_raw_hvy.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_raw_hvy.cutWeight 2) (fun _ => h1p_raw_hvy.initialMass) h1p_raw_hvy_pointTab h1p_raw_hvy_pointRun]
  decide +kernel

private def h1p_raw_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1646344522812, 111103912896, 28616663756, 161643336],
  ![1646344522812, 111103912896, 28616663756, 252635343],
  ![1646344522812, 111103912896, 28616663756, 400478028],
  ![1646344522812, 111103912896, 28616663756, 609200059],
  ![1646344522812, 111103912896, 28616663756, 877219322],
  ![1646344522812, 161257472104, 28616663756, 1472244266],
  ![1646344522812, 161257472104, 28616663756, 1472244266],
  ![1646344522812, 161257472104, 28616663756, 1503454166],
  ![1646344522812, 169397855993, 28616663756, 2320875352],
  ![1646344522812, 326998453920, 28616663756, 2767347940],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def h1p_raw_hvy_chTab (i : ℕ) : Mass := h1p_raw_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_raw_hvy.chargedWeight i k = h1p_raw_hvy_chTab i k :=
  running_eq_table_fast 21 h1p_raw_hvy.chargedWeight h1p_raw_hvy_chTab (by decide) (by decide +kernel)

private def h1p_raw_hvy_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 111103912896), (111297, 0), (53837, 0), (40848, 0), (28158, 0), (16338, 50153559208), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(795023, 28616663756), (596992, 0), (548851, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 5735342060), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def h1p_raw_hvy_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def h1p_raw_hvy_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (44782148242037730791 / 807934273388544 : ℚ), 111103912896⟩,
  ⟨246172, (83676912097235627495 / 807934273388544 : ℚ), 111103912896⟩,
  ⟨467487, 165152, (244267616482088076839 / 1036999407 : ℚ)⟩,
  ⟨557643, 165152, (317107738833705649703 / 1036999407 : ℚ)⟩,
  ⟨651133, 165946, (392000014239730124327 / 1036999407 : ℚ)⟩,
  ⟨653769, 165946, (394129728984382326311 / 1036999407 : ℚ)⟩,
  ⟨695915, (134613395130984088595 / 807934273388544 : ℚ), 412383063852⟩,
  ⟨726572, 167694, (451537498780005320231 / 1036999407 : ℚ)⟩,
  ⟨736629, 167694, (459662893767473907239 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem h1p_raw_hvy_pointwise : h1p_raw_hvy.Pointwise :=
  pointwise_of_checked h1p_raw_hvy h1p_raw_hvy_chTab h1p_raw_hvy_chRun h1p_raw_hvy_frame h1p_raw_hvy_v0 h1p_raw_hvy_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [h1p_raw_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_raw_hvy_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_raw_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_raw_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_raw_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_raw_hvy [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem h1p_raw_hvy_valid : h1p_raw_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_raw_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_raw_hvy_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_raw_hvy _ h1p_raw_hvy_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_raw_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_raw_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_raw_hvy
end
end Koala6976.Band2351.WideProfiles

end

-- merged module: Band2351_WideProfiles2
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.WideProfiles
open B2351
noncomputable section

open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open B2351.Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6976.Band2351.WideShrink
  (Profile running_eq_table weightedBill_eq_of_table pointwise_of_checked
   pairedCap_le_witness fixedLimit_eq_sumNat rate_spec_of_fast running_eq_table_fast history_step_of_fast)

section Prof_p_7_7_1_0_0
def p_7_7_1_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 259731],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [232492445, 155195700, 134703453, 96891412, 68246670, 80755704, 80755704, 79809194, 56491361, 43440273, 73226354, 73226354, 71637394, 76878448, 72588852, 95941844, 112679472, 112679472, 134410656, 157801950, 186497715]
  heightRates := [1593210, 2482157, 2888002, 4088591, 5887378, 4940417, 4940417, 5002422, 7152767, 9359068, 5473357, 5473357, 5599728, 5204964, 5524058, 4128695, 3487341, 3487341, 2894425, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 4758434700]
  lossCap := 150482221737918891
  prefixCap := 152159374963073533
  degCap := 259
  widCap := 4946

private def p_7_7_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_7_7_1_0_0_seedTab (i : ℕ) : Mass := p_7_7_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_7_7_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_7_7_1_0_0.cutWeight 0) i k = p_7_7_1_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_7_7_1_0_0.cutWeight 0) p_7_7_1_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_7_7_1_0_0_seedLimit_eq : p_7_7_1_0_0.seedLimit = (1042332134763 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_7_7_1_0_0.cutWeight 0) p_7_7_1_0_0.history p_7_7_1_0_0_seedTab p_7_7_1_0_0_seedRun]
  decide +kernel

private def p_7_7_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_7_7_1_0_0_pointTab (i : ℕ) : Mass := p_7_7_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_7_7_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_7_7_1_0_0.cutWeight 2) i k = p_7_7_1_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_7_7_1_0_0.cutWeight 2) p_7_7_1_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_7_7_1_0_0_pointLimit_eq : p_7_7_1_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_7_7_1_0_0.cutWeight 2) (fun _ => p_7_7_1_0_0.initialMass) p_7_7_1_0_0_pointTab p_7_7_1_0_0_pointRun]
  decide +kernel

private def p_7_7_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1375890289510, 98240730770, 25341676505, 173659890],
  ![1375890289510, 98240730770, 25341676505, 270555113],
  ![1375890289510, 98240730770, 25341676505, 430312298],
  ![1375890289510, 98240730770, 25341676505, 609200059],
  ![1375890289510, 98240730770, 25341676505, 877219322],
  ![1375890289510, 161257472104, 25341676505, 1472244266],
  ![1375890289510, 161257472104, 25341676505, 1472244266],
  ![1585170211228, 175575886034, 25341676505, 1472244266],
  ![1585170211228, 196017507909, 25341676505, 1959858158],
  ![1585170211228, 308827238135, 25341676505, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3508271096032, 413036823960, 49586598960, 3357201780],
  ![3508271096032, 417805211888, 49586598960, 3563017410],
  ![7622387622112, 694514404440, 105152261024, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![10284030050496, 832777107540, 145356518880, 4525049720],
  ![16017986696832, 1115107474980, 220971118464, 4758434700],
  ![21603402558900, 1414661468640, 305346773250, 4758434700],
  ![93621852930000, 1626599967175, 305346773250, 4758434700]
]
private def p_7_7_1_0_0_chTab (i : ℕ) : Mass := p_7_7_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_7_7_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_7_7_1_0_0.chargedWeight i k = p_7_7_1_0_0_chTab i k :=
  running_eq_table_fast 21 p_7_7_1_0_0.chargedWeight p_7_7_1_0_0_chTab (by decide) (by decide +kernel)

private def p_7_7_1_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 98240730770), (103917, 0), (50245, 0), (40848, 0), (28158, 0), (16338, 63016741334), (16338, 0), (16338, 14318413930), (11689, 20441621875), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 53765806348), (7525, 4768387928), (5263, 276709192552), (5263, 138262703100), (5263, 0), (4946, 282330367440), (4946, 299553993660), (4946, 211938498535)], [(764383, 25341676505), (596992, 0), (509692, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (109108, 0), (75517, 0), (75517, 14786365487), (75517, 0), (75517, 0), (66591, 9458556968), (66591, 0), (49405, 55565662064), (49405, 40204257856), (49405, 0), (44730, 75614599584), (44730, 84375654786), (44730, 0)]⟩
private def p_7_7_1_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_7_7_1_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (33366154342207741913 / 807934273388544 : ℚ), 98240730770⟩,
  ⟨254691, (103898816409027633113 / 807934273388544 : ℚ), 98240730770⟩,
  ⟨436847, 157775, (225472641480250377767 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨620493, 158457, (373295527876511942183 / 1036999407 : ℚ)⟩,
  ⟨623129, 158457, (375425242621164144167 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 158457, (428536417950906861095 / 1036999407 : ℚ)⟩,
  ⟨697792, 160719, (433920491948768118311 / 1036999407 : ℚ)⟩,
  ⟨714978, 160719, (12102855415438476635 / 28027011 : ℚ)⟩,
  ⟨719653, 160719, (451582743099315078695 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_7_7_1_0_0_pointwise : p_7_7_1_0_0.Pointwise :=
  pointwise_of_checked p_7_7_1_0_0 p_7_7_1_0_0_chTab p_7_7_1_0_0_chRun p_7_7_1_0_0_frame p_7_7_1_0_0_v0 p_7_7_1_0_0_rest 102113340286204999
    (by decide +kernel) (by decide +kernel) (by rw [p_7_7_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_7_7_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_7_7_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_7_7_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_7_7_1_0_0.history (i.val + 1) k :=
  history_step_of_fast p_7_7_1_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 19, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_7_7_1_0_0_valid : p_7_7_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_7_7_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_7_7_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_7_7_1_0_0 _ p_7_7_1_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_7_7_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_7_7_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_7_7_1_0_0
section Prof_p_11_11_1_0_0
def p_11_11_1_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 239725],
    ![273, 5263, 49405, 235458],
    ![273, 4946, 44730, 235458],
    ![273, 4946, 44730, 235458],
    ![(479528 / 1849 : ℚ), 4946, 44730, 235458]
  ]
  degreeRates := [232492445, 155195700, 146426853, 120412429, 77665318, 99810478, 99810478, 83133156, 47876759, 40311394, 62686142, 62686142, 61518062, 68484220, 64194624, 90196832, 112679472, 112679472, 125793138, 157801950, 186497715]
  heightRates := [1593210, 2482157, 2630796, 3254158, 5150584, 3965309, 3965309, 4799150, 8470348, 10099810, 6425780, 6425780, 6548633, 5865837, 6271059, 4408360, 3487341, 3487341, 3103644, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5102390736]
  lossCap := 151555300796717722
  prefixCap := 153232454021872364
  degCap := 259
  widCap := 4946

private def p_11_11_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_11_11_1_0_0_seedTab (i : ℕ) : Mass := p_11_11_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_11_11_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_11_11_1_0_0.cutWeight 0) i k = p_11_11_1_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_11_11_1_0_0.cutWeight 0) p_11_11_1_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_11_11_1_0_0_seedLimit_eq : p_11_11_1_0_0.seedLimit = (1061752945400 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_11_11_1_0_0.cutWeight 0) p_11_11_1_0_0.history p_11_11_1_0_0_seedTab p_11_11_1_0_0_seedRun]
  decide +kernel

private def p_11_11_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_11_11_1_0_0_pointTab (i : ℕ) : Mass := p_11_11_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_11_11_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_11_11_1_0_0.cutWeight 2) i k = p_11_11_1_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_11_11_1_0_0.cutWeight 2) p_11_11_1_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_11_11_1_0_0_pointLimit_eq : p_11_11_1_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_11_11_1_0_0.cutWeight 2) (fun _ => p_11_11_1_0_0.initialMass) p_11_11_1_0_0_pointTab p_11_11_1_0_0_pointRun]
  decide +kernel

private def p_11_11_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1375890289510, 98240730770, 25341676505, 173659890],
  ![1375890289510, 98240730770, 25341676505, 270555113],
  ![1553881764036, 104206397565, 25341676505, 391988604],
  ![1553881764036, 104206397565, 25341676505, 484869542],
  ![1553881764036, 104206397565, 25341676505, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1314967100],
  ![2118377585072, 188162236292, 29743522444, 2320875352],
  ![2118377585072, 326998453920, 29743522444, 2767347940],
  ![2118377585072, 326998453920, 34352005816, 3521327440],
  ![2118377585072, 326998453920, 34352005816, 3521327440],
  ![2118377585072, 326998453920, 34352005816, 3588650884],
  ![3125208895480, 424031079918, 44172321900, 3783464865],
  ![3125208895480, 432729832998, 44172321900, 4044833055],
  ![5267855776128, 602017755680, 98855727872, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![10284030050496, 832777107540, 145356518880, 4831562560],
  ![11020233647628, 992692517004, 206803918872, 5102390736],
  ![21603402558900, 1414661468640, 305346773250, 5102390736],
  ![93621852930000, 1626599967175, 305346773250, 5102390736]
]
private def p_11_11_1_0_0_chTab (i : ℕ) : Mass := p_11_11_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_11_11_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_11_11_1_0_0.chargedWeight i k = p_11_11_1_0_0_chTab i k :=
  running_eq_table_fast 21 p_11_11_1_0_0.chargedWeight p_11_11_1_0_0_chTab (by decide) (by decide +kernel)

private def p_11_11_1_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 98240730770), (103917, 0), (50245, 5965666795), (48921, 0), (33662, 0), (19490, 83955838727), (19490, 0), (19490, 0), (9818, 0), (6958, 138836217628), (6958, 0), (6958, 0), (6958, 0), (6164, 97032625998), (6164, 8698753080), (5263, 169287922682), (5263, 230759351860), (5263, 0), (4946, 159915409464), (4946, 421968951636), (4946, 211938498535)], [(764383, 25341676505), (596992, 0), (509692, 0), (392432, 0), (237380, 0), (171633, 4401845939), (171633, 0), (167053, 0), (99108, 0), (68451, 0), (68451, 4608483372), (68451, 0), (68451, 0), (58394, 9820316084), (58394, 0), (49405, 54683405972), (49405, 46500791008), (49405, 0), (44730, 61447399992), (44730, 98542854378), (44730, 0)]⟩
private def p_11_11_1_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_11_11_1_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (33366154342207741913 / 807934273388544 : ℚ), 98240730770⟩,
  ⟨254691, (24428105870063260637 / 201983568347136 : ℚ), 104206397565⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 159024, (297303653924405659175 / 1036999407 : ℚ)⟩,
  ⟨592750, 159818, (349781408783811757607 / 1036999407 : ℚ)⟩,
  ⟨597330, 159818, (353481747755931289127 / 1036999407 : ℚ)⟩,
  ⟨665275, 159818, (408376841961315911207 / 1036999407 : ℚ)⟩,
  ⟨695932, 159818, (433145682980588504615 / 1036999407 : ℚ)⟩,
  ⟨705989, 159818, (441271077968057091623 / 1036999407 : ℚ)⟩,
  ⟨714978, 159818, (448533599151546713639 / 1036999407 : ℚ)⟩,
  ⟨719653, 160719, (451582743099315078695 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_11_11_1_0_0_pointwise : p_11_11_1_0_0.Pointwise :=
  pointwise_of_checked p_11_11_1_0_0 p_11_11_1_0_0_chTab p_11_11_1_0_0_chRun p_11_11_1_0_0_frame p_11_11_1_0_0_v0 p_11_11_1_0_0_rest 102113836362534311
    (by decide +kernel) (by decide +kernel) (by rw [p_11_11_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_11_11_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_11_11_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_11_11_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_11_11_1_0_0.history (i.val + 1) k :=
  history_step_of_fast p_11_11_1_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, some 28, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_11_11_1_0_0_valid : p_11_11_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_11_11_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_11_11_1_0_0 _ p_11_11_1_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_11_11_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_11_11_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_11_11_1_0_0
section Prof_p_11_11_8_0_0
def p_11_11_8_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 45634⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 5263, 49405, 211338],
    ![273, 4946, 44730, 211338],
    ![273, 4946, 44730, 211338],
    ![(479528 / 1849 : ℚ), 4946, 44730, 211338]
  ]
  degreeRates := [232492445, 155195700, 146426853, 120412429, 77665318, 99810478, 99810478, 80490684, 43555276, 39844399, 60076940, 60076940, 59073500, 63931441, 59641845, 87949496, 112679472, 112679472, 124006899, 157801950, 186497715]
  heightRates := [1593210, 2482157, 2630796, 3254158, 5150584, 3965309, 3965309, 4956164, 9333312, 10221989, 6714625, 6714625, 6830204, 6298053, 6764740, 4521762, 3487341, 3487341, 3153610, 2438795, 2034691]
  retainedCredit := ![93621852930000, 1626599967175, 305346773250, 5184534840]
  lossCap := 151475644414900390
  prefixCap := 153152797640055032
  degCap := 259
  widCap := 4946

private def p_11_11_8_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![45634, 2283, 645, 0],
  ![45634, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 4566, 1290, 0],
  ![91268, 5730, 1644, 0],
  ![136902, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_11_11_8_0_0_seedTab (i : ℕ) : Mass := p_11_11_8_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_11_11_8_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_11_11_8_0_0.cutWeight 0) i k = p_11_11_8_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_11_11_8_0_0.cutWeight 0) p_11_11_8_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_11_11_8_0_0_seedLimit_eq : p_11_11_8_0_0.seedLimit = (1059625809575 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_11_11_8_0_0.cutWeight 0) p_11_11_8_0_0.history p_11_11_8_0_0_seedTab p_11_11_8_0_0_seedRun]
  decide +kernel

private def p_11_11_8_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 45634, 2928],
  ![0, 0, 45634, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 5856],
  ![0, 0, 91268, 7374],
  ![0, 0, 136902, 8784],
  ![0, 0, 502000, 8784]
]
private def p_11_11_8_0_0_pointTab (i : ℕ) : Mass := p_11_11_8_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_11_11_8_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_11_11_8_0_0.cutWeight 2) i k = p_11_11_8_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_11_11_8_0_0.cutWeight 2) p_11_11_8_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_11_11_8_0_0_pointLimit_eq : p_11_11_8_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_11_11_8_0_0.cutWeight 2) (fun _ => p_11_11_8_0_0.initialMass) p_11_11_8_0_0_pointTab p_11_11_8_0_0_pointRun]
  decide +kernel

private def p_11_11_8_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1375890289510, 98240730770, 25341676505, 173659890],
  ![1375890289510, 98240730770, 25341676505, 270555113],
  ![1553881764036, 104206397565, 25341676505, 391988604],
  ![1553881764036, 104206397565, 25341676505, 484869542],
  ![1553881764036, 104206397565, 25341676505, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1357988936],
  ![2118377585072, 188162236292, 29743522444, 2557327488],
  ![2118377585072, 330042516830, 29743522444, 2800824986],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3742951792],
  ![2917447378594, 433360830405, 41235779445, 4062244185],
  ![2917447378594, 444864477295, 41235779445, 4363257300],
  ![4412602113312, 562832917784, 96392647616, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 832777107540, 145356518880, 4955851152],
  ![10284030050496, 966200618700, 203867341956, 5184534840],
  ![21603402558900, 1414661468640, 305346773250, 5184534840],
  ![93621852930000, 1626599967175, 305346773250, 5184534840]
]
private def p_11_11_8_0_0_chTab (i : ℕ) : Mass := p_11_11_8_0_0_chTabList.getD i (fun _ => 0)
private theorem p_11_11_8_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_11_11_8_0_0.chargedWeight i k = p_11_11_8_0_0_chTab i k :=
  running_eq_table_fast 21 p_11_11_8_0_0.chargedWeight p_11_11_8_0_0_chTab (by decide) (by decide +kernel)

private def p_11_11_8_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 98240730770), (103917, 0), (50245, 5965666795), (48921, 0), (33662, 0), (19490, 83955838727), (19490, 0), (19490, 0), (9087, 0), (6469, 141880280538), (6469, 0), (6469, 0), (6469, 0), (5631, 103318313575), (5631, 11503646890), (5263, 117968440489), (5263, 269944189756), (5263, 0), (4946, 133423511160), (4946, 448460849940), (4946, 211938498535)], [(764383, 25341676505), (596992, 0), (509692, 0), (392432, 0), (237380, 0), (171633, 4401845939), (171633, 0), (167053, 0), (91720, 0), (68451, 0), (68451, 3178640676), (68451, 0), (68451, 0), (53222, 8313616325), (53222, 0), (49405, 55156868171), (49405, 48963871264), (49405, 0), (44730, 58510823076), (44730, 101479431294), (44730, 0)]⟩
private def p_11_11_8_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_11_11_8_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (33366154342207741913 / 807934273388544 : ℚ), 98240730770⟩,
  ⟨254691, (24428105870063260637 / 201983568347136 : ℚ), 104206397565⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 159513, (296908574064718661159 / 1036999407 : ℚ)⟩,
  ⟨592750, 160351, (349350779816095663655 / 1036999407 : ℚ)⟩,
  ⟨597330, 160351, (353051118788215195175 / 1036999407 : ℚ)⟩,
  ⟨672663, 160351, (413915231405394380327 / 1036999407 : ℚ)⟩,
  ⟨695932, 160351, (432715054012872410663 / 1036999407 : ℚ)⟩,
  ⟨711161, 160351, (445019085062306547239 / 1036999407 : ℚ)⟩,
  ⟨714978, 160351, (448102970183830619687 / 1036999407 : ℚ)⟩,
  ⟨719653, 160351, (451880062911922062887 / 1036999407 : ℚ)⟩,
  ⟨764383, 160719, (487721643147984651815 / 1036999407 : ℚ)⟩
]
private theorem p_11_11_8_0_0_pointwise : p_11_11_8_0_0.Pointwise :=
  pointwise_of_checked p_11_11_8_0_0 p_11_11_8_0_0_chTab p_11_11_8_0_0_chRun p_11_11_8_0_0_frame p_11_11_8_0_0_v0 p_11_11_8_0_0_rest 102118084858932776
    (by decide +kernel) (by decide +kernel) (by rw [p_11_11_8_0_0_seedLimit_eq]; decide +kernel)

private theorem p_11_11_8_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_11_11_8_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_11_11_8_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_11_11_8_0_0.history (i.val + 1) k :=
  history_step_of_fast p_11_11_8_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 41, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_11_11_8_0_0_valid : p_11_11_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_11_11_8_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_8_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_11_11_8_0_0 _ p_11_11_8_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_11_11_8_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_11_11_8_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_11_11_8_0_0
section Prof_p_19_3_1_0_0
def p_19_3_1_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [232492445, 155195700, 146426853, 120412429, 77665318, 99810478, 99810478, 89888280, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 71360625, 91331304, 104773404, 104773404, 130199958, 149130765, 184161120]
  heightRates := [1593210, 2482157, 2630796, 3254158, 5150584, 3965309, 3965309, 4423930, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5621740, 4351114, 3761978, 3761978, 2986806, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 4998224970]
  lossCap := 149832091965019859
  prefixCap := 151509245190174501
  degCap := 259
  widCap := 4655

private def p_19_3_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_19_3_1_0_0_seedTab (i : ℕ) : Mass := p_19_3_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_3_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_3_1_0_0.cutWeight 0) i k = p_19_3_1_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_19_3_1_0_0.cutWeight 0) p_19_3_1_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_19_3_1_0_0_seedLimit_eq : p_19_3_1_0_0.seedLimit = (1061373495208 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_3_1_0_0.cutWeight 0) p_19_3_1_0_0.history p_19_3_1_0_0_seedTab p_19_3_1_0_0_seedRun]
  decide +kernel

private def p_19_3_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_19_3_1_0_0_pointTab (i : ℕ) : Mass := p_19_3_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_3_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_3_1_0_0.cutWeight 2) i k = p_19_3_1_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_19_3_1_0_0.cutWeight 2) p_19_3_1_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_19_3_1_0_0_pointLimit_eq : p_19_3_1_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_3_1_0_0.cutWeight 2) (fun _ => p_19_3_1_0_0.initialMass) p_19_3_1_0_0_pointTab p_19_3_1_0_0_pointRun]
  decide +kernel

private def p_19_3_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1375890289510, 98240730770, 25341676505, 173659890],
  ![1375890289510, 98240730770, 25341676505, 270555113],
  ![1553881764036, 104206397565, 25341676505, 391988604],
  ![1553881764036, 104206397565, 25341676505, 484869542],
  ![1553881764036, 104206397565, 25341676505, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1212156820],
  ![2118377585072, 196017507909, 29743522444, 1959858158],
  ![2118377585072, 308827238135, 29743522444, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3626022300],
  ![7256089440192, 694572886352, 100099109184, 4768820944],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![15516189394776, 1101989403972, 214048730952, 4910309064],
  ![18403482054825, 1340159375595, 288568030275, 4998224970],
  ![92448882240000, 1633171606400, 288568030275, 4998224970]
]
private def p_19_3_1_0_0_chTab (i : ℕ) : Mass := p_19_3_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_3_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_3_1_0_0.chargedWeight i k = p_19_3_1_0_0_chTab i k :=
  running_eq_table_fast 21 p_19_3_1_0_0.chargedWeight p_19_3_1_0_0_chTab (by decide) (by decide +kernel)

private def p_19_3_1_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 98240730770), (103917, 0), (50245, 5965666795), (48921, 0), (33662, 0), (19490, 83955838727), (19490, 0), (19490, 0), (11689, 7855271617), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4934, 292481683766), (4934, 93320406372), (4934, 0), (4655, 314096111248), (4655, 238169971623), (4655, 293012230805)], [(764383, 25341676505), (596992, 0), (509692, 0), (392432, 0), (237380, 0), (171633, 4401845939), (171633, 0), (167053, 0), (109108, 0), (75517, 0), (75517, 10384519548), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (46345, 51036833949), (46345, 35058581976), (46345, 0), (43183, 78891039792), (43183, 74519299323), (43183, 0)]⟩
private def p_19_3_1_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_19_3_1_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (33366154342207741913 / 807934273388544 : ℚ), 98240730770⟩,
  ⟨254691, (24428105870063260637 / 201983568347136 : ℚ), 104206397565⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 157775, (298312763831867950631 / 1036999407 : ℚ)⟩,
  ⟨592750, 157775, (351432018504344552999 / 1036999407 : ℚ)⟩,
  ⟨597330, 157775, (355132357476464084519 / 1036999407 : ℚ)⟩,
  ⟨655275, 158457, (401397097773512279591 / 1036999407 : ℚ)⟩,
  ⟨688866, 161048, (426443060248557143591 / 1036999407 : ℚ)⟩,
  ⟨697792, 161048, (433654681572823287335 / 1036999407 : ℚ)⟩,
  ⟨718038, 161048, (450012118871847749159 / 1036999407 : ℚ)⟩,
  ⟨721200, 161048, (452566807044302325287 / 1036999407 : ℚ)⟩,
  ⟨764383, 161048, (487455832772039820839 / 1036999407 : ℚ)⟩
]
private theorem p_19_3_1_0_0_pointwise : p_19_3_1_0_0.Pointwise :=
  pointwise_of_checked p_19_3_1_0_0 p_19_3_1_0_0_chTab p_19_3_1_0_0_chRun p_19_3_1_0_0_frame p_19_3_1_0_0_v0 p_19_3_1_0_0_rest 100703307299537371
    (by decide +kernel) (by decide +kernel) (by rw [p_19_3_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_3_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_3_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_3_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_3_1_0_0.history (i.val + 1) k :=
  history_step_of_fast p_19_3_1_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_19_3_1_0_0_valid : p_19_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_3_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_19_3_1_0_0 _ p_19_3_1_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_19_3_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_3_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_3_1_0_0
section Prof_p_22_6_4_0_0
def p_22_6_4_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5918⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 103917, 596992, 2876416],
    ![4175, 50245, 509692, 2683813],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [238173101, 155195700, 130127653, 87710811, 64570594, 74427944, 74427944, 75875638, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 71360625, 91331304, 104773404, 104773404, 130199958, 149130765, 184161120]
  heightRates := [1546473, 2482157, 2988392, 4533807, 6232497, 5377794, 5377794, 5274267, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5621740, 4351114, 3761978, 3761978, 2986806, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 4998224970]
  lossCap := 155795958866906148
  prefixCap := 157538415575464590
  degCap := 259
  widCap := 4655

private def p_22_6_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5918, 382, 109, 0],
  ![5918, 382, 109, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![6708, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_22_6_4_0_0_seedTab (i : ℕ) : Mass := p_22_6_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_22_6_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_22_6_4_0_0.cutWeight 0) i k = p_22_6_4_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_22_6_4_0_0.cutWeight 0) p_22_6_4_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_22_6_4_0_0_seedLimit_eq : p_22_6_4_0_0.seedLimit = (1034891778841 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_22_6_4_0_0.cutWeight 0) p_22_6_4_0_0.history p_22_6_4_0_0_seedTab p_22_6_4_0_0_seedRun]
  decide +kernel

private def p_22_6_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5918, 491],
  ![0, 0, 5918, 491],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 6708, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_22_6_4_0_0_pointTab (i : ℕ) : Mass := p_22_6_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_22_6_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_22_6_4_0_0.cutWeight 2) i k = p_22_6_4_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_22_6_4_0_0.cutWeight 2) p_22_6_4_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_22_6_4_0_0_pointLimit_eq : p_22_6_4_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_22_6_4_0_0.cutWeight 2) (fun _ => p_22_6_4_0_0.initialMass) p_22_6_4_0_0_pointTab p_22_6_4_0_0_pointRun]
  decide +kernel

private def p_22_6_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1409508411718, 100134151796, 25960868009, 168565557],
  ![1409508411718, 100134151796, 25960868009, 270555113],
  ![1409508411718, 100134151796, 25960868009, 445270408],
  ![1409508411718, 100134151796, 25960868009, 675537243],
  ![1409508411718, 100134151796, 25960868009, 928642053],
  ![1409508411718, 149702401952, 25960868009, 1602582612],
  ![1409508411718, 149702401952, 25960868009, 1602582612],
  ![1507041921956, 177218725444, 25960868009, 1602582612],
  ![1507041921956, 196017507909, 25960868009, 1959858158],
  ![1507041921956, 308827238135, 25960868009, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3626022300],
  ![7256089440192, 694572886352, 100099109184, 4768820944],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![8619707947080, 787893292724, 135157691160, 4852951620],
  ![15516189394776, 1101989403972, 214048730952, 4910309064],
  ![18403482054825, 1340159375595, 288568030275, 4998224970],
  ![92448882240000, 1633171606400, 288568030275, 4998224970]
]
private def p_22_6_4_0_0_chTab (i : ℕ) : Mass := p_22_6_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_22_6_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_22_6_4_0_0.chargedWeight i k = p_22_6_4_0_0_chTab i k :=
  running_eq_table_fast 21 p_22_6_4_0_0.chargedWeight p_22_6_4_0_0_chTab (by decide) (by decide +kernel)

private def p_22_6_4_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 100134151796), (103917, 0), (50245, 0), (37697, 0), (26010, 0), (15108, 49568250156), (15108, 0), (15108, 27516323492), (11689, 18798782465), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4934, 292481683766), (4934, 93320406372), (4934, 0), (4655, 314096111248), (4655, 238169971623), (4655, 293012230805)], [(795023, 25960868009), (596992, 0), (509692, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (109108, 0), (75517, 0), (75517, 14167173983), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (46345, 51036833949), (46345, 35058581976), (46345, 0), (43183, 78891039792), (43183, 74519299323), (43183, 0)]⟩
private def p_22_6_4_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_22_6_4_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (56157783997669398491 / 807934273388544 : ℚ), 100134151796⟩,
  ⟨285331, (126690446064489289691 / 807934273388544 : ℚ), 100134151796⟩,
  ⟨492817, 163903, (265741701534482187815 / 1036999407 : ℚ)⟩,
  ⟨557643, 163903, (318116848741167941159 / 1036999407 : ℚ)⟩,
  ⟨658239, 164585, (398840793732510926375 / 1036999407 : ℚ)⟩,
  ⟨663838, 164585, (403364417729213384231 / 1036999407 : ℚ)⟩,
  ⟨685915, 167176, (11327238512985474395 / 28027011 : ℚ)⟩,
  ⟨719506, 167176, (446247145157857134119 / 1036999407 : ℚ)⟩,
  ⟨728432, 167176, (453458766482123277863 / 1036999407 : ℚ)⟩,
  ⟨748678, 167176, (469816203781147739687 / 1036999407 : ℚ)⟩,
  ⟨751840, 167176, (472370891953602315815 / 1036999407 : ℚ)⟩,
  ⟨795023, 167176, (507259917681339811367 / 1036999407 : ℚ)⟩
]
private theorem p_22_6_4_0_0_pointwise : p_22_6_4_0_0.Pointwise :=
  pointwise_of_checked p_22_6_4_0_0 p_22_6_4_0_0_chTab p_22_6_4_0_0_chRun p_22_6_4_0_0_frame p_22_6_4_0_0_v0 p_22_6_4_0_0_rest 107338832132652338
    (by decide +kernel) (by decide +kernel) (by rw [p_22_6_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_22_6_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_22_6_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_22_6_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_22_6_4_0_0.history (i.val + 1) k :=
  history_step_of_fast p_22_6_4_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_22_6_4_0_0_valid : p_22_6_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_22_6_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_6_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_22_6_4_0_0 _ p_22_6_4_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_22_6_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_22_6_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_22_6_4_0_0
section Prof_p_30_4_0_0_0
def p_30_4_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 245685],
    ![273, 4934, 46345, 218181],
    ![273, 4655, 43183, 218181],
    ![273, 4655, 43183, 218181],
    ![(479528 / 1849 : ℚ), 4655, 43183, 218181]
  ]
  degreeRates := [256622690, 170784317, 147071435, 96891412, 68246670, 80755704, 80755704, 77089682, 54126560, 41686630, 67995016, 67995016, 66575496, 71622354, 66917436, 89018448, 104773404, 104773404, 126730674, 149130765, 184161120]
  heightRates := [1413180, 2224300, 2617324, 4088591, 5887378, 4940417, 4940417, 5190365, 7473837, 9761160, 5910199, 5910199, 6038926, 5600924, 6007918, 4467822, 3761978, 3761978, 3077419, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5059276836]
  lossCap := 161824985164580703
  prefixCap := 163567441873139145
  degCap := 259
  widCap := 4655

private def p_30_4_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![17744, 1042, 298, 0],
  ![17744, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_30_4_0_0_0_seedTab (i : ℕ) : Mass := p_30_4_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_30_4_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_30_4_0_0_0.cutWeight 0) i k = p_30_4_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_30_4_0_0_0.cutWeight 0) p_30_4_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_30_4_0_0_0_seedLimit_eq : p_30_4_0_0_0.seedLimit = (1066895744494 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_30_4_0_0_0.cutWeight 0) p_30_4_0_0_0.history p_30_4_0_0_0_seedTab p_30_4_0_0_0_seedRun]
  decide +kernel

private def p_30_4_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 17744, 1340],
  ![0, 0, 17744, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_30_4_0_0_0_pointTab (i : ℕ) : Mass := p_30_4_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_30_4_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_30_4_0_0_0.cutWeight 2) i k = p_30_4_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_30_4_0_0_0.cutWeight 2) p_30_4_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_30_4_0_0_0_pointLimit_eq : p_30_4_0_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_30_4_0_0_0.cutWeight 2) (fun _ => p_30_4_0_0_0.initialMass) p_30_4_0_0_0_pointTab p_30_4_0_0_0_pointRun]
  decide +kernel

private def p_30_4_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1845373763790, 108192044960, 27971873210, 154036620],
  ![1845373763790, 108192044960, 27971873210, 242448700],
  ![1845373763790, 108192044960, 27971873210, 389981276],
  ![1845373763790, 108192044960, 27971873210, 609200059],
  ![1845373763790, 108192044960, 27971873210, 877219322],
  ![1845373763790, 161257472104, 27971873210, 1472244266],
  ![1845373763790, 161257472104, 27971873210, 1472244266],
  ![1845373763790, 165718482870, 27971873210, 1472244266],
  ![1845373763790, 184306628528, 27971873210, 2047831338],
  ![1845373763790, 318638267050, 27971873210, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3109770988326, 406700353338, 46196418330, 3612595980],
  ![3109770988326, 406700353338, 46196418330, 3875107110],
  ![6318173365248, 657158605632, 97564219008, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![8619707947080, 787893292724, 135157691160, 4896732912],
  ![13492254476736, 1053801098436, 208345228056, 5059276836],
  ![18403482054825, 1340159375595, 288568030275, 5059276836],
  ![92448882240000, 1633171606400, 288568030275, 5059276836]
]
private def p_30_4_0_0_0_chTab (i : ℕ) : Mass := p_30_4_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_30_4_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_30_4_0_0_0.chargedWeight i k = p_30_4_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_30_4_0_0_0.chargedWeight p_30_4_0_0_0_chTab (by decide) (by decide +kernel)

private def p_30_4_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 108192044960), (116329, 0), (56327, 0), (40848, 0), (28158, 0), (16338, 53065427144), (16338, 0), (16338, 4461010766), (10936, 18588145658), (7704, 134331638522), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 65231750090), (6977, 0), (4934, 250458252294), (4934, 130734687092), (4934, 0), (4655, 265907805712), (4655, 286358277159), (4655, 293012230805)], [(795023, 27971873210), (596992, 0), (571432, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (109108, 0), (70870, 0), (70870, 9289395558), (70870, 0), (70870, 0), (61642, 8935149562), (61642, 0), (46345, 51367800678), (46345, 37593472152), (46345, 0), (43183, 73187536896), (43183, 80222802219), (43183, 0)]⟩
private def p_30_4_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_30_4_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (47801753564932044743 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨223591, (68452553592743229383 / 807934273388544 : ℚ), 108192044960⟩,
  ⟨467487, 164406, (244870335450035930663 / 1036999407 : ℚ)⟩,
  ⟨557643, 164406, (317710457801653503527 / 1036999407 : ℚ)⟩,
  ⟨651133, 165133, (392656864803995010599 / 1036999407 : ℚ)⟩,
  ⟨653769, 165133, (394786579548647212583 / 1036999407 : ℚ)⟩,
  ⟨685915, 165133, (420758434700995348007 / 1036999407 : ℚ)⟩,
  ⟨724153, 167176, (450001615726293698087 / 1036999407 : ℚ)⟩,
  ⟨733381, 167176, (457457233201123182119 / 1036999407 : ℚ)⟩,
  ⟨748678, 167176, (469816203781147739687 / 1036999407 : ℚ)⟩,
  ⟨751840, 167176, (472370891953602315815 / 1036999407 : ℚ)⟩,
  ⟨795023, 167176, (507259917681339811367 / 1036999407 : ℚ)⟩
]
private theorem p_30_4_0_0_0_pointwise : p_30_4_0_0_0.Pointwise :=
  pointwise_of_checked p_30_4_0_0_0 p_30_4_0_0_0_chTab p_30_4_0_0_0_chRun p_30_4_0_0_0_frame p_30_4_0_0_0_v0 p_30_4_0_0_0_rest 107338832132652338
    (by decide +kernel) (by decide +kernel) (by rw [p_30_4_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_30_4_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_30_4_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_30_4_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_30_4_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_30_4_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 21, some 20, none, none, none, none, none, none, none, some 29, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_30_4_0_0_0_valid : p_30_4_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_30_4_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_4_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_30_4_0_0_0 _ p_30_4_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_30_4_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_30_4_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_30_4_0_0_0
section Prof_p_25_9_8_0_0
def p_25_9_8_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4888⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 41135⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 48921, 392432, 2331103],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4934, 46345, 211338],
    ![273, 4934, 46345, 211338],
    ![273, 4934, 46345, 211338],
    ![273, 4655, 43183, 211338],
    ![273, 4655, 43183, 211338],
    ![(479528 / 1849 : ℚ), 4655, 43183, 211338]
  ]
  degreeRates := [264043706, 181854249, 164853474, 120412429, 77665318, 99810478, 99810478, 80490684, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 58413618, 83338956, 104773404, 104773404, 119796201, 149130765, 184161120]
  heightRates := [1375190, 2090723, 2321476, 3254158, 5150584, 3965309, 3965309, 4956164, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 6906210, 4786922, 3761978, 3761978, 3271396, 2583062, 2062886]
  retainedCredit := ![92448882240000, 1633171606400, 288568030275, 5378175024]
  lossCap := 159335809824209838
  prefixCap := 161012963049364480
  degCap := 259
  widCap := 4655

private def p_25_9_8_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 4566, 1290, 0],
  ![82270, 5730, 1644, 0],
  ![123405, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_25_9_8_0_0_seedTab (i : ℕ) : Mass := p_25_9_8_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 0) i k = p_25_9_8_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_25_9_8_0_0_seedLimit_eq : p_25_9_8_0_0.seedLimit = (1101451172982 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0.history p_25_9_8_0_0_seedTab p_25_9_8_0_0_seedRun]
  decide +kernel

private def p_25_9_8_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 5856],
  ![0, 0, 82270, 7374],
  ![0, 0, 123405, 8784],
  ![0, 0, 502000, 8784]
]
private def p_25_9_8_0_0_pointTab (i : ℕ) : Mass := p_25_9_8_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 2) i k = p_25_9_8_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_25_9_8_0_0.cutWeight 2) p_25_9_8_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_25_9_8_0_0_pointLimit_eq : p_25_9_8_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_25_9_8_0_0.cutWeight 2) (fun _ => p_25_9_8_0_0.initialMass) p_25_9_8_0_0_pointTab p_25_9_8_0_0_pointRun]
  decide +kernel

private def p_25_9_8_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2137433800070, 111996858742, 28780763954, 149895710],
  ![2137433800070, 111996858742, 28780763954, 227888807],
  ![2137433800070, 111996858742, 28780763954, 345899924],
  ![2137433800070, 111996858742, 28780763954, 484869542],
  ![2137433800070, 111996858742, 28780763954, 767437016],
  ![2137433800070, 188162236292, 29743522444, 1181662082],
  ![2137433800070, 188162236292, 29743522444, 1181662082],
  ![2137433800070, 188162236292, 29743522444, 1357988936],
  ![2137433800070, 188162236292, 29743522444, 2557327488],
  ![2137433800070, 330042516830, 29743522444, 2800824986],
  ![2137433800070, 330042516830, 32922163120, 3679614500],
  ![2137433800070, 330042516830, 32922163120, 3679614500],
  ![2137433800070, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4454505450],
  ![4181282100432, 558524262504, 91339495776, 5246466512],
  ![8619707947080, 787893292724, 135157691160, 5246466512],
  ![8619707947080, 787893292724, 135157691160, 5246466512],
  ![9711039441663, 951621405678, 196944954444, 5378175024],
  ![18403482054825, 1340159375595, 288568030275, 5378175024],
  ![92448882240000, 1633171606400, 288568030275, 5378175024]
]
private def p_25_9_8_0_0_chTab (i : ℕ) : Mass := p_25_9_8_0_0_chTabList.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_25_9_8_0_0.chargedWeight i k = p_25_9_8_0_0_chTab i k :=
  running_eq_table_fast 21 p_25_9_8_0_0.chargedWeight p_25_9_8_0_0_chTab (by decide) (by decide +kernel)

private def p_25_9_8_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 111996858742), (125143, 0), (60646, 0), (48921, 0), (33662, 0), (19490, 76165377550), (19490, 0), (19490, 0), (9087, 0), (6469, 141880280538), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4934, 137349335646), (4934, 229369030220), (4934, 0), (4655, 163728112954), (4655, 388537969917), (4655, 293012230805)], [(764383, 28780763954), (596992, 0), (596992, 0), (392432, 0), (237380, 0), (171633, 962758490), (171633, 0), (167053, 0), (91720, 0), (68451, 0), (68451, 3178640676), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (46345, 50628040056), (46345, 43818195384), (46345, 0), (43183, 61787263284), (43183, 91623075831), (43183, 0)]⟩
private def p_25_9_8_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_25_9_8_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (19101057792627629309 / 807934273388544 : ℚ), 111996858742⟩,
  ⟨371951, 146492, (182156861281070368295 / 1036999407 : ℚ)⟩,
  ⟨527003, 159513, (296908574064718661159 / 1036999407 : ℚ)⟩,
  ⟨592750, 160351, (349350779816095663655 / 1036999407 : ℚ)⟩,
  ⟨597330, 160351, (353051118788215195175 / 1036999407 : ℚ)⟩,
  ⟨672663, 160351, (413915231405394380327 / 1036999407 : ℚ)⟩,
  ⟨695932, 160351, (432715054012872410663 / 1036999407 : ℚ)⟩,
  ⟨711161, 161048, (444455954873754732071 / 1036999407 : ℚ)⟩,
  ⟨718038, 161048, (450012118871847749159 / 1036999407 : ℚ)⟩,
  ⟨721200, 161048, (452566807044302325287 / 1036999407 : ℚ)⟩,
  ⟨764383, 161048, (487455832772039820839 / 1036999407 : ℚ)⟩
]
private theorem p_25_9_8_0_0_pointwise : p_25_9_8_0_0.Pointwise :=
  pointwise_of_checked p_25_9_8_0_0 p_25_9_8_0_0_chTab p_25_9_8_0_0_chRun p_25_9_8_0_0_frame p_25_9_8_0_0_v0 p_25_9_8_0_0_rest 100703307299537371
    (by decide +kernel) (by decide +kernel) (by rw [p_25_9_8_0_0_seedLimit_eq]; decide +kernel)

private theorem p_25_9_8_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_25_9_8_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_25_9_8_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_25_9_8_0_0.history (i.val + 1) k :=
  history_step_of_fast p_25_9_8_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 21, none, none, none, none, none, none, none, none, none, none, some 7, some 42, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_25_9_8_0_0_valid : p_25_9_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_25_9_8_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_8_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_25_9_8_0_0 _ p_25_9_8_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_25_9_8_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_25_9_8_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_25_9_8_0_0
section Prof_p_23_16_0_0_0
def p_23_16_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [254027090, 170784317, 154068735, 110930016, 73868263, 92128262, 92128262, 85824601, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 69428058, 86441568, 95116842, 95116842, 122733192, 134496756, 180024055]
  heightRates := [1426468, 2224300, 2500906, 3548112, 5422306, 4310898, 4310898, 4639226, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5780246, 4602566, 4163538, 4163538, 3189240, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 155908688383287883
  prefixCap := 157621306685591325
  degCap := 259
  widCap := 4198

private def p_23_16_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_23_16_0_0_0_seedTab (i : ℕ) : Mass := p_23_16_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_23_16_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_23_16_0_0_0.cutWeight 0) i k = p_23_16_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_23_16_0_0_0.cutWeight 0) p_23_16_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_23_16_0_0_0_seedLimit_eq : p_23_16_0_0_0.seedLimit = (1074201558249 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_23_16_0_0_0.cutWeight 0) p_23_16_0_0_0.history p_23_16_0_0_0_seedTab p_23_16_0_0_0_seedRun]
  decide +kernel

private def p_23_16_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_23_16_0_0_0_pointTab (i : ℕ) : Mass := p_23_16_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_23_16_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_23_16_0_0_0.cutWeight 2) i k = p_23_16_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_23_16_0_0_0.cutWeight 2) p_23_16_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_23_16_0_0_0_pointLimit_eq : p_23_16_0_0_0.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_23_16_0_0_0.cutWeight 2) (fun _ => p_23_16_0_0_0.initialMass) p_23_16_0_0_0_pointTab p_23_16_0_0_0_pointRun]
  decide +kernel

private def p_23_16_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1826708804190, 107296079768, 27688952810, 155485012],
  ![1826708804190, 107296079768, 27688952810, 242448700],
  ![1826708804190, 107296079768, 27688952810, 372634994],
  ![1826708804190, 107296079768, 27688952810, 528668688],
  ![1826708804190, 107296079768, 27688952810, 807923594],
  ![1826708804190, 177732275084, 27688952810, 1284647604],
  ![1826708804190, 177732275084, 27688952810, 1284647604],
  ![1826708804190, 177732275084, 27688952810, 1284647604],
  ![1826708804190, 196017507909, 27688952810, 1959858158],
  ![1826708804190, 308827238135, 27688952810, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3728258670],
  ![6867609694464, 695871453328, 94739958528, 5044412336],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![6867609694464, 717890400828, 122700726180, 5370964020],
  ![14626359957024, 1083329299440, 201773367648, 5370964020],
  ![14626359957024, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_23_16_0_0_0_chTab (i : ℕ) : Mass := p_23_16_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_23_16_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_23_16_0_0_0.chargedWeight i k = p_23_16_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_23_16_0_0_0.chargedWeight p_23_16_0_0_0_chTab (by decide) (by decide +kernel)

private def p_23_16_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 107296079768), (116329, 0), (56327, 0), (45666, 0), (31443, 0), (18219, 70436195316), (18219, 0), (18219, 0), (11689, 18285232825), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4416, 293780250742), (4416, 22018947500), (4416, 0), (4198, 365438898612), (4198, 133363702620), (4198, 428114170415)], [(781023, 27688952810), (596992, 0), (571432, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (109108, 0), (75517, 0), (75517, 12439089182), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (43689, 45677683293), (43689, 27960767652), (43689, 0), (40234, 79072641468), (40234, 58477855212), (40234, 0)]⟩
private def p_23_16_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_23_16_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (37419789110289069887 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨209591, (58070589138100254527 / 807934273388544 : ℚ), 107296079768⟩,
  ⟨414753, 161103, (204933336382166812199 / 1036999407 : ℚ)⟩,
  ⟨543643, 161103, (309067984879216248359 / 1036999407 : ℚ)⟩,
  ⟨620575, 161103, (371223984399543715367 / 1036999407 : ℚ)⟩,
  ⟨624371, 161785, (373739891726875641383 / 1036999407 : ℚ)⟩,
  ⟨671915, 161785, (412152318820860577319 / 1036999407 : ℚ)⟩,
  ⟨705506, 164894, (436779771342290175527 / 1036999407 : ℚ)⟩,
  ⟨714432, 164894, (443991392666556319271 / 1036999407 : ℚ)⟩,
  ⟨737334, 164894, (462494703395700753959 / 1036999407 : ℚ)⟩,
  ⟨740789, 164894, (465286116310258173479 / 1036999407 : ℚ)⟩,
  ⟨781023, 164894, (497792543865772852775 / 1036999407 : ℚ)⟩
]
private theorem p_23_16_0_0_0_pointwise : p_23_16_0_0_0.Pointwise :=
  pointwise_of_checked p_23_16_0_0_0 p_23_16_0_0_0_chTab p_23_16_0_0_0_chRun p_23_16_0_0_0_frame p_23_16_0_0_0_v0 p_23_16_0_0_0_rest 102110926590446804
    (by decide +kernel) (by decide +kernel) (by rw [p_23_16_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_23_16_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_23_16_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_23_16_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_23_16_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_23_16_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_23_16_0_0_0_valid : p_23_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_23_16_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_16_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_23_16_0_0_0 _ p_23_16_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_23_16_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_23_16_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_23_16_0_0_0
section Prof_p_26_18_2_0_0
def p_26_18_2_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 17744⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 46260, 392432, 2305594],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 10936, 109108, 577297],
    ![522, 7704, 70870, 461163],
    ![407, 7704, 70870, 461163],
    ![407, 7704, 70870, 338109],
    ![367, 7704, 70870, 338109],
    ![367, 6977, 61642, 271583],
    ![273, 6977, 61642, 271583],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [226085939, 144982762, 138323767, 119026048, 77665318, 99810478, 99810478, 87168768, 54126560, 41686630, 67995016, 67995016, 66575496, 71622354, 64984869, 84128712, 95116842, 95116842, 119263908, 134496756, 180024055]
  heightRates := [1645918, 2662479, 2808574, 3292939, 5150584, 3965309, 3965309, 4561159, 7473837, 9761160, 5910199, 5910199, 6038926, 5600924, 6190006, 4739995, 4163538, 4163538, 3286285, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5597059095]
  lossCap := 151215856664500310
  prefixCap := 152958313373058752
  degCap := 259
  widCap := 4198

private def p_26_18_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![35488, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![70976, 3820, 1096, 0],
  ![70976, 4566, 1290, 0],
  ![70976, 4566, 1290, 0],
  ![106464, 5730, 1644, 0],
  ![106464, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_26_18_2_0_0_seedTab (i : ℕ) : Mass := p_26_18_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_26_18_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_26_18_2_0_0.cutWeight 0) i k = p_26_18_2_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_26_18_2_0_0.cutWeight 0) p_26_18_2_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_26_18_2_0_0_seedLimit_eq : p_26_18_2_0_0.seedLimit = (1036187952531 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_26_18_2_0_0.cutWeight 0) p_26_18_2_0_0.history p_26_18_2_0_0_seedTab p_26_18_2_0_0_seedRun]
  decide +kernel

private def p_26_18_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 35488, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 70976, 4916],
  ![0, 0, 70976, 5856],
  ![0, 0, 70976, 5856],
  ![0, 0, 106464, 7374],
  ![0, 0, 106464, 8784],
  ![0, 0, 502000, 8784]
]
private def p_26_18_2_0_0_pointTab (i : ℕ) : Mass := p_26_18_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_26_18_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_26_18_2_0_0.cutWeight 2) i k = p_26_18_2_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_26_18_2_0_0.cutWeight 2) p_26_18_2_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_26_18_2_0_0_pointLimit_eq : p_26_18_2_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_26_18_2_0_0.cutWeight 2) (fun _ => p_26_18_2_0_0.initialMass) p_26_18_2_0_0_pointTab p_26_18_2_0_0_pointRun]
  decide +kernel

private def p_26_18_2_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1149420913876, 94732675810, 24643367351, 179405062],
  ![1149420913876, 94732675810, 24643367351, 290210211],
  ![1467891815404, 101871269895, 24643367351, 418477526],
  ![1467891815404, 101871269895, 24643367351, 490647911],
  ![1467891815404, 101871269895, 24643367351, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1249757566],
  ![2118377585072, 188162236292, 29743522444, 2047831338],
  ![2118377585072, 318638267050, 29743522444, 2674557840],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 339611622672, 37261268768, 3238789052],
  ![2413007127808, 341468603248, 37261268768, 3309331448],
  ![3109770988326, 406700353338, 46196418330, 3612595980],
  ![3109770988326, 406700353338, 46196418330, 3992553870],
  ![5971119462912, 657797564960, 92205068352, 5195034520],
  ![6478598342304, 717890400828, 122700726180, 5370964020],
  ![6478598342304, 717890400828, 122700726180, 5370964020],
  ![12697312701312, 1033253239080, 196069864752, 5402652540],
  ![13741264567008, 1216693002060, 260251222860, 5597059095],
  ![90372075610000, 1644807172475, 260251222860, 5597059095]
]
private def p_26_18_2_0_0_chTab (i : ℕ) : Mass := p_26_18_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_26_18_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_26_18_2_0_0.chargedWeight i k = p_26_18_2_0_0_chTab i k :=
  running_eq_table_fast 21 p_26_18_2_0_0.chargedWeight p_26_18_2_0_0_chTab (by decide) (by decide +kernel)

private def p_26_18_2_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 94732675810), (95785, 0), (46260, 7138594085), (46260, 0), (33662, 0), (19490, 86290966397), (19490, 0), (19490, 0), (10936, 0), (7704, 130476030758), (7704, 20973355622), (7704, 0), (7704, 1856980576), (6977, 65231750090), (6977, 0), (4416, 251097211622), (4416, 60092835868), (4416, 0), (4198, 315362838252), (4198, 183439762980), (4198, 428114170415)], [(795023, 24643367351), (596992, 0), (469243, 0), (392432, 0), (237380, 0), (171633, 5100155093), (171633, 0), (167053, 0), (109108, 0), (70870, 0), (70870, 7517746324), (70870, 0), (70870, 0), (61642, 8935149562), (61642, 0), (43689, 46008650022), (43689, 30495657828), (43689, 0), (40234, 73369138572), (40234, 64181358108), (40234, 0)]⟩
private def p_26_18_2_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_26_18_2_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (61759111392076138793 / 807934273388544 : ℚ), 94732675810⟩,
  ⟨325780, 152620, (139902706717122905639 / 1036999407 : ℚ)⟩,
  ⟨402591, (130143747540332065259 / 807934273388544 : ℚ), 188162236292⟩,
  ⟨557643, 164406, (317710457801653503527 / 1036999407 : ℚ)⟩,
  ⟨623390, 165133, (370242344257376634407 / 1036999407 : ℚ)⟩,
  ⟨627970, 165133, (373942683229496165927 / 1036999407 : ℚ)⟩,
  ⟨685915, 165133, (420758434700995348007 / 1036999407 : ℚ)⟩,
  ⟨724153, 167694, (449583105772678432295 / 1036999407 : ℚ)⟩,
  ⟨733381, 167694, (457038723247507916327 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_26_18_2_0_0_pointwise : p_26_18_2_0_0.Pointwise :=
  pointwise_of_checked p_26_18_2_0_0 p_26_18_2_0_0_chTab p_26_18_2_0_0_chRun p_26_18_2_0_0_frame p_26_18_2_0_0_v0 p_26_18_2_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_26_18_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_26_18_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_26_18_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_26_18_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_26_18_2_0_0.history (i.val + 1) k :=
  history_step_of_fast p_26_18_2_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, none, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 12, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_26_18_2_0_0_valid : p_26_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_26_18_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_18_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_26_18_2_0_0 _ p_26_18_2_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_26_18_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_26_18_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_26_18_2_0_0
section Prof_p_28_28_0_0_0
def p_28_28_0_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [269724362, 181854249, 153130074, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1346110, 2090723, 2516523, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 163943550879187665
  prefixCap := 165686007587746107
  degCap := 259
  widCap := 4198

private def p_28_28_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_28_28_0_0_0_seedTab (i : ℕ) : Mass := p_28_28_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_28_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_28_0_0_0.cutWeight 0) i k = p_28_28_0_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_28_28_0_0_0.cutWeight 0) p_28_28_0_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_28_28_0_0_0_seedLimit_eq : p_28_28_0_0_0.seedLimit = (1070400626374 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_28_0_0_0.cutWeight 0) p_28_28_0_0_0.history p_28_28_0_0_0_seedTab p_28_28_0_0_0_seedRun]
  decide +kernel

private def p_28_28_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def p_28_28_0_0_0_pointTab (i : ℕ) : Mass := p_28_28_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_28_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_28_0_0_0.cutWeight 2) i k = p_28_28_0_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_28_28_0_0_0.cutWeight 2) p_28_28_0_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_28_28_0_0_0_pointLimit_eq : p_28_28_0_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_28_0_0_0.cutWeight 2) (fun _ => p_28_28_0_0_0.initialMass) p_28_28_0_0_0_pointTab p_28_28_0_0_0_pointRun]
  decide +kernel

private def p_28_28_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2183418710390, 113931466734, 29399955458, 146725990],
  ![2183418710390, 113931466734, 29399955458, 227888807],
  ![2183418710390, 113931466734, 29399955458, 374961927],
  ![2183418710390, 113931466734, 29399955458, 609200059],
  ![2183418710390, 113931466734, 29399955458, 877219322],
  ![2183418710390, 161257472104, 29399955458, 1472244266],
  ![2183418710390, 161257472104, 29399955458, 1472244266],
  ![2183418710390, 161257472104, 29399955458, 1503454166],
  ![2183418710390, 169397855993, 29399955458, 2320875352],
  ![2183418710390, 326998453920, 29399955458, 2767347940],
  ![2183418710390, 326998453920, 34352005816, 3521327440],
  ![2183418710390, 326998453920, 34352005816, 3521327440],
  ![2183418710390, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def p_28_28_0_0_0_chTab (i : ℕ) : Mass := p_28_28_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_28_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_28_0_0_0.chargedWeight i k = p_28_28_0_0_0_chTab i k :=
  running_eq_table_fast 21 p_28_28_0_0_0.chargedWeight p_28_28_0_0_0_chTab (by decide) (by decide +kernel)

private def p_28_28_0_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 113931466734), (125143, 0), (60646, 0), (40848, 0), (28158, 0), (16338, 47326005370), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(795023, 29399955458), (596992, 0), (596992, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 4952050358), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def p_28_28_0_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_28_28_0_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (41849976588771156725 / 807934273388544 : ℚ), 113931466734⟩,
  ⟨467487, 165152, (244267616482088076839 / 1036999407 : ℚ)⟩,
  ⟨557643, 165152, (317107738833705649703 / 1036999407 : ℚ)⟩,
  ⟨651133, 165946, (392000014239730124327 / 1036999407 : ℚ)⟩,
  ⟨653769, 165946, (394129728984382326311 / 1036999407 : ℚ)⟩,
  ⟨695915, (134613395130984088595 / 807934273388544 : ℚ), 412383063852⟩,
  ⟨726572, 167694, (451537498780005320231 / 1036999407 : ℚ)⟩,
  ⟨736629, 167694, (459662893767473907239 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_28_28_0_0_0_pointwise : p_28_28_0_0_0.Pointwise :=
  pointwise_of_checked p_28_28_0_0_0 p_28_28_0_0_0_chTab p_28_28_0_0_0_chRun p_28_28_0_0_0_frame p_28_28_0_0_0_v0 p_28_28_0_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_28_28_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_28_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_28_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_28_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_28_0_0_0.history (i.val + 1) k :=
  history_step_of_fast p_28_28_0_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_28_28_0_0_0_valid : p_28_28_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_28_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_28_28_0_0_0 _ p_28_28_0_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_28_28_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_28_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_28_0_0_0
section Prof_p_28_24_8_0_0
def p_28_24_8_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 9480⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 45666, 366270, 2082440],
    ![2333, 31443, 237380, 1278615],
    ![1336, 18219, 160448, 944967],
    ![1336, 18219, 160448, 944967],
    ![1284, 18219, 156652, 944967],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4416, 43689, 211338],
    ![273, 4416, 43689, 211338],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [269724362, 181854249, 160127374, 110930016, 73868263, 92128262, 92128262, 76427005, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 56481051, 78449220, 95116842, 95116842, 112329435, 134496756, 180024055]
  heightRates := [1346110, 2090723, 2400106, 3548112, 5422306, 4310898, 4310898, 5236163, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7154092, 5096409, 4163538, 4163538, 3499500, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5753178000]
  lossCap := 163956358515555089
  prefixCap := 165698815224113531
  degCap := 259
  widCap := 4198

private def p_28_24_8_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![9480, 521, 149, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![18960, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_28_24_8_0_0_seedTab (i : ℕ) : Mass := p_28_24_8_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_24_8_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_24_8_0_0.cutWeight 0) i k = p_28_24_8_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_28_24_8_0_0.cutWeight 0) p_28_24_8_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_28_24_8_0_0_seedLimit_eq : p_28_24_8_0_0.seedLimit = (1086962601963 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_24_8_0_0.cutWeight 0) p_28_24_8_0_0.history p_28_24_8_0_0_seedTab p_28_24_8_0_0_seedRun]
  decide +kernel

private def p_28_24_8_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 9480, 670],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 18960, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def p_28_24_8_0_0_pointTab (i : ℕ) : Mass := p_28_24_8_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_24_8_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_24_8_0_0.cutWeight 2) i k = p_28_24_8_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_28_24_8_0_0.cutWeight 2) p_28_24_8_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_28_24_8_0_0_pointLimit_eq : p_28_24_8_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_24_8_0_0.cutWeight 2) (fun _ => p_28_24_8_0_0.initialMass) p_28_24_8_0_0_pointTab p_28_24_8_0_0_pointRun]
  decide +kernel

private def p_28_24_8_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2183418710390, 113931466734, 29399955458, 146725990],
  ![2183418710390, 113931466734, 29399955458, 227888807],
  ![2183418710390, 113931466734, 29399955458, 357615794],
  ![2183418710390, 113931466734, 29399955458, 528668688],
  ![2183418710390, 113931466734, 29399955458, 807923594],
  ![2183418710390, 177732275084, 29399955458, 1284647604],
  ![2183418710390, 177732275084, 29399955458, 1284647604],
  ![2183418710390, 177732275084, 29399955458, 1434708662],
  ![2183418710390, 177732275084, 29399955458, 2557327488],
  ![2183418710390, 330042516830, 29399955458, 2800824986],
  ![2183418710390, 330042516830, 32922163120, 3679614500],
  ![2183418710390, 330042516830, 32922163120, 3679614500],
  ![2183418710390, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4614389340],
  ![3935954265840, 555373052748, 85980345120, 5585664264],
  ![6478598342304, 717890400828, 122700726180, 5585664264],
  ![6478598342304, 717890400828, 122700726180, 5585664264],
  ![9105760989405, 927327631050, 184669591140, 5753178000],
  ![13741264567008, 1216693002060, 260251222860, 5753178000],
  ![90372075610000, 1644807172475, 260251222860, 5753178000]
]
private def p_28_24_8_0_0_chTab (i : ℕ) : Mass := p_28_24_8_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_24_8_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_24_8_0_0.chargedWeight i k = p_28_24_8_0_0_chTab i k :=
  running_eq_table_fast 21 p_28_24_8_0_0.chargedWeight p_28_24_8_0_0_chTab (by decide) (by decide +kernel)

private def p_28_24_8_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 113931466734), (125143, 0), (60646, 0), (45666, 0), (31443, 0), (18219, 63800808350), (18219, 0), (18219, 0), (9087, 0), (6469, 152310241746), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4416, 134198125890), (4416, 162517348080), (4416, 0), (4198, 209437230222), (4198, 289365371010), (4198, 428114170415)], [(795023, 29399955458), (596992, 0), (596992, 0), (366270, 0), (237380, 0), (160448, 0), (160448, 0), (156652, 0), (91720, 0), (68451, 0), (68451, 3522207662), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (43689, 45268889400), (43689, 36720381060), (43689, 0), (40234, 61968864960), (40234, 75581631720), (40234, 0)]⟩
private def p_28_24_8_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_28_24_8_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (41849976588771156725 / 807934273388544 : ℚ), 113931466734⟩,
  ⟨428753, 165641, (212578010476969215527 / 1036999407 : ℚ)⟩,
  ⟨557643, 165641, (316712658974018651687 / 1036999407 : ℚ)⟩,
  ⟨634575, 166479, (378191609573246518823 / 1036999407 : ℚ)⟩,
  ⟨638371, 166479, (381258528075029431847 / 1036999407 : ℚ)⟩,
  ⟨703303, 166479, (433719316314694370855 / 1036999407 : ℚ)⟩,
  ⟨726572, 167694, (451537498780005320231 / 1036999407 : ℚ)⟩,
  ⟨741801, 167694, (463841529829439456807 / 1036999407 : ℚ)⟩,
  ⟨751334, 167694, (471543567257652446759 / 1036999407 : ℚ)⟩,
  ⟨754789, 167694, (474334980172209866279 / 1036999407 : ℚ)⟩,
  ⟨795023, 167694, (506841407727724545575 / 1036999407 : ℚ)⟩
]
private theorem p_28_24_8_0_0_pointwise : p_28_24_8_0_0.Pointwise :=
  pointwise_of_checked p_28_24_8_0_0 p_28_24_8_0_0_chTab p_28_24_8_0_0_chRun p_28_24_8_0_0_frame p_28_24_8_0_0_v0 p_28_24_8_0_0_rest 105193346162000701
    (by decide +kernel) (by decide +kernel) (by rw [p_28_24_8_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_24_8_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_24_8_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_24_8_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_24_8_0_0.history (i.val + 1) k :=
  history_step_of_fast p_28_24_8_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, none, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_28_24_8_0_0_valid : p_28_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_24_8_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_24_8_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_28_24_8_0_0 _ p_28_24_8_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_28_24_8_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_24_8_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_24_8_0_0
section Prof_p_20_20_20_0_0
def p_20_20_20_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 6626⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 19862⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 172110, 795023, 4287145],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 11689, 109108, 623602],
    ![522, 8207, 75517, 516210],
    ![407, 8207, 75517, 516210],
    ![407, 8207, 75517, 378467],
    ![367, 8207, 75517, 378467],
    ![367, 7525, 66591, 287654],
    ![273, 7525, 66591, 287654],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [269724362, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 75875638, 56491361, 43440273, 73226354, 73226354, 71637394, 76065543, 68162430, 82527148, 87954612, 87954612, 118111686, 125229006, 177461700]
  heightRates := [1346110, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 5274267, 7152767, 9359068, 5473357, 5473357, 5599728, 5261143, 5895018, 4835159, 4521504, 4521504, 3318516, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 162453681638868476
  prefixCap := 164196138347426918
  degCap := 259
  widCap := 3899

private def p_20_20_20_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![19862, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![39724, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![79448, 3820, 1096, 0],
  ![79448, 4566, 1290, 0],
  ![79448, 4566, 1290, 0],
  ![119172, 5730, 1644, 0],
  ![119172, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_20_20_20_0_0_seedTab (i : ℕ) : Mass := p_20_20_20_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_20_20_20_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_20_20_20_0_0.cutWeight 0) i k = p_20_20_20_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_20_20_20_0_0.cutWeight 0) p_20_20_20_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_20_20_20_0_0_seedLimit_eq : p_20_20_20_0_0.seedLimit = (1074274841515 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_20_20_20_0_0.cutWeight 0) p_20_20_20_0_0.history p_20_20_20_0_0_seedTab p_20_20_20_0_0_seedRun]
  decide +kernel

private def p_20_20_20_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 19862, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 39724, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 79448, 4916],
  ![0, 0, 79448, 5856],
  ![0, 0, 79448, 5856],
  ![0, 0, 119172, 7374],
  ![0, 0, 119172, 8784],
  ![0, 0, 502000, 8784]
]
private def p_20_20_20_0_0_pointTab (i : ℕ) : Mass := p_20_20_20_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_20_20_20_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_20_20_20_0_0.cutWeight 2) i k = p_20_20_20_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_20_20_20_0_0.cutWeight 2) p_20_20_20_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_20_20_20_0_0_pointLimit_eq : p_20_20_20_0_0.pointLimit = 436759827680 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_20_20_20_0_0.cutWeight 2) (fun _ => p_20_20_20_0_0.initialMass) p_20_20_20_0_0_pointTab p_20_20_20_0_0_pointRun]
  decide +kernel

private def p_20_20_20_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2183418710390, 113931466734, 29399955458, 146725990],
  ![2183418710390, 113931466734, 29399955458, 227888807],
  ![2183418710390, 113931466734, 29399955458, 386305297],
  ![2183418710390, 113931466734, 29399955458, 675537243],
  ![2183418710390, 113931466734, 29399955458, 928642053],
  ![2183418710390, 149702401952, 29399955458, 1602582612],
  ![2183418710390, 149702401952, 29399955458, 1602582612],
  ![2183418710390, 177218725444, 29399955458, 1602582612],
  ![2183418710390, 196017507909, 29399955458, 1959858158],
  ![2183418710390, 308827238135, 29399955458, 2564384632],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 357285969608, 40128041992, 2999399636],
  ![2908843686296, 359271017612, 40128041992, 3068650944],
  ![3302689811517, 402091202586, 49062275235, 3393437235],
  ![3302689811517, 402091202586, 49062275235, 3802286610],
  ![6556616854304, 699397417592, 90449754208, 5299334264],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![6556616854304, 699397417592, 113461449480, 5832740160],
  ![14075605843992, 1072254149532, 194175611784, 5832740160],
  ![14075605843992, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_20_20_20_0_0_chTab (i : ℕ) : Mass := p_20_20_20_0_0_chTabList.getD i (fun _ => 0)
private theorem p_20_20_20_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_20_20_20_0_0.chargedWeight i k = p_20_20_20_0_0_chTab i k :=
  running_eq_table_fast 21 p_20_20_20_0_0.chargedWeight p_20_20_20_0_0_chTab (by decide) (by decide +kernel)

private def p_20_20_20_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172110, 795023, [(172110, 113931466734), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 35770935218), (15108, 0), (15108, 27516323492), (11689, 18798782465), (8207, 112809730226), (8207, 48458731473), (8207, 0), (8207, 1985048004), (7525, 42820184974), (7525, 0), (4077, 297306215006), (4077, 0), (4077, 0), (3899, 372856731940), (3899, 60759763062), (3899, 518999755906)], [(795023, 29399955458), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (109108, 0), (75517, 0), (75517, 10728086534), (75517, 0), (75517, 0), (66591, 8934233243), (66591, 0), (41299, 41387478973), (41299, 23011695272), (41299, 0), (38465, 80714162304), (38465, 48142514826), (38465, 0)]⟩
private def p_20_20_20_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_20_20_20_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨198031, (41849976588771156725 / 807934273388544 : ℚ), 113931466734⟩,
  ⟨492817, 163903, (265741701534482187815 / 1036999407 : ℚ)⟩,
  ⟨557643, 163903, (318116848741167941159 / 1036999407 : ℚ)⟩,
  ⟨658239, 164585, (398840793732510926375 / 1036999407 : ℚ)⟩,
  ⟨663838, 164585, (403364417729213384231 / 1036999407 : ℚ)⟩,
  ⟨685915, 168033, (418415425308168570407 / 1036999407 : ℚ)⟩,
  ⟨719506, 168033, (445554745485563151911 / 1036999407 : ℚ)⟩,
  ⟨728432, 168033, (452766366809829295655 / 1036999407 : ℚ)⟩,
  ⟨753724, 168033, (473200640452372350503 / 1036999407 : ℚ)⟩,
  ⟨756558, 168033, (475490326183155484199 / 1036999407 : ℚ)⟩,
  ⟨795023, 168033, (506567518009045829159 / 1036999407 : ℚ)⟩
]
private theorem p_20_20_20_0_0_pointwise : p_20_20_20_0_0.Pointwise :=
  pointwise_of_checked p_20_20_20_0_0 p_20_20_20_0_0_chTab p_20_20_20_0_0_chRun p_20_20_20_0_0_frame p_20_20_20_0_0_v0 p_20_20_20_0_0_rest 103934070317332262
    (by decide +kernel) (by decide +kernel) (by rw [p_20_20_20_0_0_seedLimit_eq]; decide +kernel)

private theorem p_20_20_20_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_20_20_20_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_20_20_20_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_20_20_20_0_0.history (i.val + 1) k :=
  history_step_of_fast p_20_20_20_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 4, some 4, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 8, some 2, none, none, none, none, some 1, some 13, some 11, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_20_20_20_0_0_valid : p_20_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_20_20_20_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_20_20_20_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_20_20_20_0_0 _ p_20_20_20_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_20_20_20_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_20_20_20_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_20_20_20_0_0
section Prof_p_31_29_29_0_0
def p_31_29_29_0_0 : Profile where
  helperShape := ![⟨310, 430, 95, 4210⟩, ⟨354, 491, 109, 7191⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14493, 165982, 764383, 3916401],
    ![8521, 116329, 596992, 3048984],
    ![4175, 56327, 571432, 3048984],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [250942034, 170784317, 142495635, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 55215423, 74534800, 87954612, 87954612, 107707929, 125229006, 177461700]
  heightRates := [1442261, 2224300, 2717045, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7318558, 5369295, 4521504, 4521504, 3660040, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 150137741213545524
  prefixCap := 151814894438700166
  degCap := 259
  widCap := 3899

private def p_31_29_29_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7191, 382, 109, 0],
  ![7191, 382, 109, 0],
  ![7191, 521, 149, 0],
  ![7191, 521, 149, 0],
  ![7191, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def p_31_29_29_0_0_seedTab (i : ℕ) : Mass := p_31_29_29_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_29_29_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_29_29_0_0.cutWeight 0) i k = p_31_29_29_0_0_seedTab i k :=
  running_eq_table_fast 21 (p_31_29_29_0_0.cutWeight 0) p_31_29_29_0_0_seedTab (by decide) (by decide +kernel)
private theorem p_31_29_29_0_0_seedLimit_eq : p_31_29_29_0_0.seedLimit = (1018331507703 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_31_29_29_0_0.cutWeight 0) p_31_29_29_0_0.history p_31_29_29_0_0_seedTab p_31_29_29_0_0_seedRun]
  decide +kernel

private def p_31_29_29_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 491],
  ![0, 0, 7191, 670],
  ![0, 0, 7191, 670],
  ![0, 0, 7191, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def p_31_29_29_0_0_pointTab (i : ℕ) : Mass := p_31_29_29_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_29_29_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_29_29_0_0.cutWeight 2) i k = p_31_29_29_0_0_pointTab i k :=
  running_eq_table_fast 21 (p_31_29_29_0_0.cutWeight 2) p_31_29_29_0_0_pointTab (by decide) (by decide +kernel)
private theorem p_31_29_29_0_0_pointLimit_eq : p_31_29_29_0_0.pointLimit = 418121932384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_31_29_29_0_0.cutWeight 2) (fun _ => p_31_29_29_0_0.initialMass) p_31_29_29_0_0_pointTab p_31_29_29_0_0_pointRun]
  decide +kernel

private def p_31_29_29_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1804524166494, 106231155839, 27352681706, 157206449],
  ![1804524166494, 106231155839, 27352681706, 242448700],
  ![1804524166494, 106231155839, 27352681706, 404839705],
  ![1804524166494, 106231155839, 27352681706, 675537243],
  ![1804524166494, 106231155839, 27352681706, 928642053],
  ![1804524166494, 149702401952, 27352681706, 1602582612],
  ![1804524166494, 149702401952, 27352681706, 1602582612],
  ![1804524166494, 149702401952, 27352681706, 1657087062],
  ![1804524166494, 158663020996, 27352681706, 2557327488],
  ![1804524166494, 330042516830, 27352681706, 2800824986],
  ![1804524166494, 330042516830, 32922163120, 3679614500],
  ![1804524166494, 330042516830, 32922163120, 3679614500],
  ![1804524166494, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4720469910],
  ![3739559985600, 554111204740, 81690140800, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![8731127848527, 913860255690, 177071835276, 6017105760],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def p_31_29_29_0_0_chTab (i : ℕ) : Mass := p_31_29_29_0_0_chTabList.getD i (fun _ => 0)
private theorem p_31_29_29_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_31_29_29_0_0.chargedWeight i k = p_31_29_29_0_0_chTab i k :=
  running_eq_table_fast 21 p_31_29_29_0_0.chargedWeight p_31_29_29_0_0_chTab (by decide) (by decide +kernel)

private def p_31_29_29_0_0_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 165982, 764383, [(165982, 106231155839), (116329, 0), (56327, 0), (37697, 0), (26010, 0), (15108, 43471246113), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4077, 132936277882), (4077, 113534849012), (4077, 0), (3899, 246214201938), (3899, 219153656904), (3899, 518999755906)], [(764383, 27352681706), (596992, 0), (571432, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 5569481414), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (41299, 40978685080), (41299, 31771308680), (41299, 0), (38465, 63610385796), (38465, 65246291334), (38465, 0)]⟩
private def p_31_29_29_0_0_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def p_31_29_29_0_0_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨167391, (12540044141988403915 / 403967136694272 : ℚ), 106231155839⟩,
  ⟨192951, (22865444155893996235 / 403967136694272 : ℚ), 106231155839⟩,
  ⟨462177, 159513, (244533426858032907815 / 1036999407 : ℚ)⟩,
  ⟨527003, 159513, (296908574064718661159 / 1036999407 : ℚ)⟩,
  ⟨627599, 160351, (377506481309413033511 / 1036999407 : ℚ)⟩,
  ⟨633198, 160351, (382030105306115491367 / 1036999407 : ℚ)⟩,
  ⟨672663, 160351, (413915231405394380327 / 1036999407 : ℚ)⟩,
  ⟨695932, 160351, (432715054012872410663 / 1036999407 : ℚ)⟩,
  ⟨711161, 161905, (443763555201460749863 / 1036999407 : ℚ)⟩,
  ⟨723084, 161905, (453396555543072359975 / 1036999407 : ℚ)⟩,
  ⟨725918, 161905, (455686241273855493671 / 1036999407 : ℚ)⟩,
  ⟨764383, 161905, (486763433099745838631 / 1036999407 : ℚ)⟩
]
private theorem p_31_29_29_0_0_pointwise : p_31_29_29_0_0.Pointwise :=
  pointwise_of_checked p_31_29_29_0_0 p_31_29_29_0_0_chTab p_31_29_29_0_0_chRun p_31_29_29_0_0_frame p_31_29_29_0_0_v0 p_31_29_29_0_0_rest 97238904656779687
    (by decide +kernel) (by decide +kernel) (by rw [p_31_29_29_0_0_seedLimit_eq]; decide +kernel)

private theorem p_31_29_29_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_31_29_29_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_31_29_29_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_31_29_29_0_0.history (i.val + 1) k :=
  history_step_of_fast p_31_29_29_0_0 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem p_31_29_29_0_0_valid : p_31_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_31_29_29_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_29_29_0_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast p_31_29_29_0_0 _ p_31_29_29_0_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := p_31_29_29_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_31_29_29_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_31_29_29_0_0
section Prof_pk1_28_28_28
def pk1_28_28_28 : Profile where
  helperShape := ![⟨354, 491, 109, 8095⟩, ⟨354, 491, 109, 8095⟩, ⟨483, 670, 149, 6708⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14961, 181374, 839165, 4642643],
    ![8521, 125143, 596992, 3432280],
    ![4175, 60646, 596992, 3290596],
    ![3435, 37697, 302206, 1473524],
    ![2333, 26010, 237380, 1164241],
    ![1336, 15108, 136784, 690008],
    ![1336, 15108, 136784, 690008],
    ![1284, 15108, 131185, 690008],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [281863148, 181854249, 148554274, 87710811, 64570594, 74427944, 74427944, 66478042, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 55215423, 74534800, 87954612, 87954612, 107707929, 125229006, 177461700]
  heightRates := [1283969, 2090723, 2592653, 4533807, 6232497, 5377794, 5377794, 6047763, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7318558, 5369295, 4521504, 4521504, 3660040, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 175076806052212098
  prefixCap := 176913350429912719
  degCap := 259
  widCap := 3899

private def pk1_28_28_28_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8095, 382, 109, 0],
  ![8095, 382, 109, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![8095, 521, 149, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![13416, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def pk1_28_28_28_seedTab (i : ℕ) : Mass := pk1_28_28_28_seedTabList.getD i (fun _ => 0)
private theorem pk1_28_28_28_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_28.cutWeight 0) i k = pk1_28_28_28_seedTab i k :=
  running_eq_table_fast 21 (pk1_28_28_28.cutWeight 0) pk1_28_28_28_seedTab (by decide) (by decide +kernel)
private theorem pk1_28_28_28_seedLimit_eq : pk1_28_28_28.seedLimit = (1076271976942 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_28_28_28.cutWeight 0) pk1_28_28_28.history pk1_28_28_28_seedTab pk1_28_28_28_seedRun]
  decide +kernel

private def pk1_28_28_28_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 491],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 8095, 670],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 13416, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def pk1_28_28_28_pointTab (i : ℕ) : Mass := pk1_28_28_28_pointTabList.getD i (fun _ => 0)
private theorem pk1_28_28_28_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_28.cutWeight 2) i k = pk1_28_28_28_pointTab i k :=
  running_eq_table_fast 21 (pk1_28_28_28.cutWeight 2) pk1_28_28_28_pointTab (by decide) (by decide +kernel)
private theorem pk1_28_28_28_pointLimit_eq : pk1_28_28_28.pointLimit = 462041806112 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_28_28_28.cutWeight 2) (fun _ => pk1_28_28_28.initialMass) pk1_28_28_28_pointTab pk1_28_28_28_pointRun]
  decide +kernel

private def pk1_28_28_28_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2281682183060, 118065451591, 30723083132, 139952621],
  ![2281682183060, 118065451591, 30723083132, 227888807],
  ![2281682183060, 118065451591, 30723083132, 386305297],
  ![2281682183060, 118065451591, 30723083132, 675537243],
  ![2281682183060, 118065451591, 30723083132, 928642053],
  ![2281682183060, 149702401952, 30723083132, 1602582612],
  ![2281682183060, 149702401952, 30723083132, 1602582612],
  ![2281682183060, 149702401952, 30723083132, 1657087062],
  ![2281682183060, 158663020996, 30723083132, 2557327488],
  ![2281682183060, 330042516830, 30723083132, 2800824986],
  ![2281682183060, 330042516830, 32922163120, 3679614500],
  ![2281682183060, 330042516830, 32922163120, 3679614500],
  ![2281682183060, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4720469910],
  ![3739559985600, 554111204740, 81690140800, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![8731127848527, 913860255690, 177071835276, 6017105760],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def pk1_28_28_28_chTab (i : ℕ) : Mass := pk1_28_28_28_chTabList.getD i (fun _ => 0)
private theorem pk1_28_28_28_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_28_28_28.chargedWeight i k = pk1_28_28_28_chTab i k :=
  running_eq_table_fast 21 pk1_28_28_28.chargedWeight pk1_28_28_28_chTab (by decide) (by decide +kernel)

private def pk1_28_28_28_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 181374, 839165, [(181374, 118065451591), (125143, 0), (60646, 0), (37697, 0), (26010, 0), (15108, 31636950361), (15108, 0), (15108, 0), (9087, 8960619044), (6469, 171379495834), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4077, 132936277882), (4077, 113534849012), (4077, 0), (3899, 246214201938), (3899, 219153656904), (3899, 518999755906)], [(839165, 30723083132), (596992, 0), (596992, 0), (302206, 0), (237380, 0), (136784, 0), (136784, 0), (131185, 0), (91720, 0), (68451, 0), (68451, 2199079988), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (41299, 40978685080), (41299, 31771308680), (41299, 0), (38465, 63610385796), (38465, 65246291334), (38465, 0)]⟩
private def pk1_28_28_28_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def pk1_28_28_28_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨242173, (36613435719716143087 / 403967136694272 : ℚ), 118065451591⟩,
  ⟨536959, 174905, (292516643354578535975 / 1036999407 : ℚ)⟩,
  ⟨601785, 175743, (344214741640164689447 / 1036999407 : ℚ)⟩,
  ⟨702381, 175743, (425489697805958661671 / 1036999407 : ℚ)⟩,
  ⟨707980, 175743, (430013321802661119527 / 1036999407 : ℚ)⟩,
  ⟨747445, 177297, (460642918041094211111 / 1036999407 : ℚ)⟩,
  ⟨770714, 177297, (479442740648572241447 / 1036999407 : ℚ)⟩,
  ⟨785943, 177297, (491746771698006378023 / 1036999407 : ℚ)⟩,
  ⟨797866, 177297, (501379772039617988135 / 1036999407 : ℚ)⟩,
  ⟨800700, 177297, (503669457770401121831 / 1036999407 : ℚ)⟩,
  ⟨839165, 177297, (534746649596291466791 / 1036999407 : ℚ)⟩
]
private theorem pk1_28_28_28_pointwise : pk1_28_28_28.Pointwise :=
  pointwise_of_checked pk1_28_28_28 pk1_28_28_28_chTab pk1_28_28_28_chRun pk1_28_28_28_frame pk1_28_28_28_v0 pk1_28_28_28_rest 114240354157865492
    (by decide +kernel) (by decide +kernel) (by rw [pk1_28_28_28_seedLimit_eq]; decide +kernel)

private theorem pk1_28_28_28_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_28_28_28.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_28_28_28.movingShape j) (WideData.reserve j) true k) ≤
      pk1_28_28_28.history (i.val + 1) k :=
  history_step_of_fast pk1_28_28_28 [some 0, some 0, some 0, some 0, some 0, some 0, none, some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem pk1_28_28_28_valid : pk1_28_28_28.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_28_28_28_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_28_28_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk1_28_28_28 _ pk1_28_28_28_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk1_28_28_28_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_28_28_28_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_28_28_28
section Prof_pk1_26_26_26
def pk1_26_26_26 : Profile where
  helperShape := ![⟨354, 491, 109, 5084⟩, ⟨354, 491, 109, 5084⟩, ⟨483, 670, 149, 10612⟩, ⟨886, 1229, 274, 12543⟩, ⟨2100, 2928, 645, 29420⟩]
  historyTable := [
    ![14961, 169370, 779145, 3916401],
    ![8521, 95785, 596992, 2876416],
    ![4175, 46260, 469243, 2305594],
    ![3435, 46260, 392432, 2305594],
    ![2333, 33662, 237380, 1431294],
    ![1336, 19490, 171633, 1057805],
    ![1336, 19490, 171633, 1057805],
    ![1284, 19490, 167053, 1057805],
    ![777, 9087, 91720, 476509],
    ![522, 6469, 68451, 378072],
    ![407, 6469, 68451, 378072],
    ![407, 6469, 68451, 261227],
    ![367, 6469, 68451, 261227],
    ![367, 5631, 53222, 211338],
    ![273, 5631, 53222, 211338],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 194200],
    ![273, 4077, 41299, 173561],
    ![273, 3899, 38465, 173561],
    ![273, 3899, 38465, 173561],
    ![(479528 / 1849 : ℚ), 3899, 38465, 173561]
  ]
  degreeRates := [225687869, 144982762, 138323767, 119026048, 77665318, 99810478, 99810478, 80490684, 43555276, 39844399, 60076940, 60076940, 59073500, 63118536, 55215423, 74534800, 87954612, 87954612, 107707929, 125229006, 177461700]
  heightRates := [1649193, 2662479, 2808574, 3292939, 5150584, 3965309, 3965309, 4956164, 9333312, 10221989, 6714625, 6714625, 6830204, 6381430, 7318558, 5369295, 4521504, 4521504, 3660040, 3119425, 2143726]
  retainedCredit := ![89085773400000, 1652013668500, 242318126610, 6036087375]
  lossCap := 146708640414690314
  prefixCap := 148417263282146285
  degCap := 259
  widCap := 3899

private def pk1_26_26_26_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5084, 382, 109, 0],
  ![5084, 382, 109, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![10612, 521, 149, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![21224, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![28565, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![50172, 3820, 1096, 0],
  ![58840, 4566, 1290, 0],
  ![58840, 4566, 1290, 0],
  ![81063, 5730, 1644, 0],
  ![88260, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def pk1_26_26_26_seedTab (i : ℕ) : Mass := pk1_26_26_26_seedTabList.getD i (fun _ => 0)
private theorem pk1_26_26_26_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_26.cutWeight 0) i k = pk1_26_26_26_seedTab i k :=
  running_eq_table_fast 21 (pk1_26_26_26.cutWeight 0) pk1_26_26_26_seedTab (by decide) (by decide +kernel)
private theorem pk1_26_26_26_seedLimit_eq : pk1_26_26_26.seedLimit = (1021288319412 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_26_26_26.cutWeight 0) pk1_26_26_26.history pk1_26_26_26_seedTab pk1_26_26_26_seedRun]
  decide +kernel

private def pk1_26_26_26_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5084, 491],
  ![0, 0, 5084, 491],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 10612, 670],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 21224, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 28565, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 50172, 4916],
  ![0, 0, 58840, 5856],
  ![0, 0, 58840, 5856],
  ![0, 0, 81063, 7374],
  ![0, 0, 88260, 8784],
  ![0, 0, 502000, 8784]
]
private def pk1_26_26_26_pointTab (i : ℕ) : Mass := pk1_26_26_26_pointTabList.getD i (fun _ => 0)
private theorem pk1_26_26_26_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_26.cutWeight 2) i k = pk1_26_26_26_pointTab i k :=
  running_eq_table_fast 21 (pk1_26_26_26.cutWeight 2) pk1_26_26_26_pointTab (by decide) (by decide +kernel)
private theorem pk1_26_26_26_pointLimit_eq : pk1_26_26_26.pointLimit = 425532456384 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_26_26_26.cutWeight 2) (fun _ => pk1_26_26_26.initialMass) pk1_26_26_26_pointTab pk1_26_26_26_pointRun]
  decide +kernel

private def pk1_26_26_26_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1147397125996, 94597263170, 24599977721, 179762037],
  ![1147397125996, 94597263170, 24599977721, 290210211],
  ![1467891815404, 101871269895, 24599977721, 418477526],
  ![1467891815404, 101871269895, 24599977721, 490647911],
  ![1467891815404, 101871269895, 24599977721, 767437016],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1181662082],
  ![2118377585072, 188162236292, 29743522444, 1357988936],
  ![2118377585072, 188162236292, 29743522444, 2557327488],
  ![2118377585072, 330042516830, 29743522444, 2800824986],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3679614500],
  ![2118377585072, 330042516830, 32922163120, 3742951792],
  ![2740543714584, 421174926858, 40711455720, 4116022350],
  ![2740543714584, 421174926858, 40711455720, 4720469910],
  ![3739559985600, 554111204740, 81690140800, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![5175249370080, 667646053752, 113461449480, 5884747320],
  ![8731127848527, 913860255690, 177071835276, 6017105760],
  ![11052712069560, 1133013912594, 242318126610, 6036087375],
  ![89085773400000, 1652013668500, 242318126610, 6036087375]
]
private def pk1_26_26_26_chTab (i : ℕ) : Mass := pk1_26_26_26_chTabList.getD i (fun _ => 0)
private theorem pk1_26_26_26_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_26_26_26.chargedWeight i k = pk1_26_26_26_chTab i k :=
  running_eq_table_fast 21 pk1_26_26_26.chargedWeight pk1_26_26_26_chTab (by decide) (by decide +kernel)

private def pk1_26_26_26_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169370, 779145, [(169370, 94597263170), (95785, 0), (46260, 7274006725), (46260, 0), (33662, 0), (19490, 86290966397), (19490, 0), (19490, 0), (9087, 0), (6469, 141880280538), (6469, 0), (6469, 0), (6469, 0), (5631, 91132410028), (5631, 0), (4077, 132936277882), (4077, 113534849012), (4077, 0), (3899, 246214201938), (3899, 219153656904), (3899, 518999755906)], [(779145, 24599977721), (596992, 0), (469243, 0), (392432, 0), (237380, 0), (171633, 5143544723), (171633, 0), (167053, 0), (91720, 0), (68451, 0), (68451, 3178640676), (68451, 0), (68451, 0), (53222, 7789292600), (53222, 0), (41299, 40978685080), (41299, 31771308680), (41299, 0), (38465, 63610385796), (38465, 65246291334), (38465, 0)]⟩
private def pk1_26_26_26_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def pk1_26_26_26_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨182153, (49071153826593141641 / 807934273388544 : ℚ), 94597263170⟩,
  ⟨309902, 149880, (129288066233344214567 / 1036999407 : ℚ)⟩,
  ⟨386713, 149880, (191346305706591667751 / 1036999407 : ℚ)⟩,
  ⟨541765, 162901, (306098018490239960615 / 1036999407 : ℚ)⟩,
  ⟨607512, 163739, (358540224241616963111 / 1036999407 : ℚ)⟩,
  ⟨612092, 163739, (362240563213736494631 / 1036999407 : ℚ)⟩,
  ⟨687425, 163739, (423104675830915679783 / 1036999407 : ℚ)⟩,
  ⟨710694, 165293, (440648968577547912743 / 1036999407 : ℚ)⟩,
  ⟨725923, 165293, (452952999626982049319 / 1036999407 : ℚ)⟩,
  ⟨737846, 165293, (462585999968593659431 / 1036999407 : ℚ)⟩,
  ⟨740680, 165293, (464875685699376793127 / 1036999407 : ℚ)⟩,
  ⟨779145, 165293, (495952877525267138087 / 1036999407 : ℚ)⟩
]
private theorem pk1_26_26_26_pointwise : pk1_26_26_26.Pointwise :=
  pointwise_of_checked pk1_26_26_26 pk1_26_26_26_chTab pk1_26_26_26_chRun pk1_26_26_26_frame pk1_26_26_26_v0 pk1_26_26_26_rest 100624313233958522
    (by decide +kernel) (by decide +kernel) (by rw [pk1_26_26_26_seedLimit_eq]; decide +kernel)

private theorem pk1_26_26_26_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_26_26_26.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_26_26_26.movingShape j) (WideData.reserve j) true k) ≤
      pk1_26_26_26.history (i.val + 1) k :=
  history_step_of_fast pk1_26_26_26 [some 0, some 0, some 0, some 0, some 0, some 0, some 1, some 1, some 0, none, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 8, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 22, none, none, none, none, none, none, none, some 32, none, some 7, some 44, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem pk1_26_26_26_valid : pk1_26_26_26.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_26_26_26_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_26_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk1_26_26_26 _ pk1_26_26_26_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk1_26_26_26_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_26_26_26_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_26_26_26
section Prof_h1p_na_hvy
def h1p_na_hvy : Profile where
  helperShape := ![⟨310, 430, 95, 5926⟩, ⟨370, 515, 113, 6501⟩, ⟨483, 670, 149, 7804⟩, ⟨886, 1229, 274, 14601⟩, ⟨2100, 2928, 645, 34056⟩]
  historyTable := [
    ![14493, 169310, 781023, 4117745],
    ![8892, 111297, 596992, 2876416],
    ![4357, 53837, 548851, 2876416],
    ![3435, 40848, 327536, 1714279],
    ![2333, 28158, 237380, 1164241],
    ![1336, 16338, 143890, 777903],
    ![1336, 16338, 143890, 777903],
    ![1284, 16338, 141254, 777903],
    ![777, 9818, 99108, 554692],
    ![522, 6958, 68451, 405451],
    ![407, 6958, 68451, 405451],
    ![407, 6958, 68451, 304087],
    ![367, 6958, 68451, 304087],
    ![367, 6164, 58394, 239725],
    ![273, 6164, 58394, 239725],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 213702],
    ![273, 4416, 43689, 191103],
    ![273, 4198, 40234, 191103],
    ![273, 4198, 40234, 191103],
    ![(479528 / 1849 : ℚ), 4198, 40234, 191103]
  ]
  degreeRates := [250537212, 170008382, 143829904, 96891412, 68246670, 80755704, 80755704, 73054070, 47876759, 40311394, 62686142, 62686142, 61518062, 67671315, 61033830, 80696556, 95116842, 95116842, 114115674, 134496756, 180024055]
  heightRates := [1444750, 2235711, 2687772, 4088591, 5887378, 4940417, 4940417, 5487059, 8470348, 10099810, 6425780, 6425780, 6548633, 5939553, 6604408, 4943931, 4163538, 4163538, 3437451, 2892537, 2112807]
  retainedCredit := ![90372075610000, 1644807172475, 260251222860, 5651169444]
  lossCap := 152953134376014171
  prefixCap := 154665759261826401
  degCap := 259
  widCap := 4198

private def h1p_na_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6501, 402, 113, 0],
  ![6501, 402, 113, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![7804, 521, 149, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![15608, 1042, 298, 0],
  ![28565, 1042, 298, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![29202, 1910, 548, 0],
  ![43419, 2283, 645, 0],
  ![43419, 2283, 645, 0],
  ![58404, 3820, 1096, 0],
  ![68112, 4566, 1290, 0],
  ![68112, 4566, 1290, 0],
  ![87606, 5730, 1644, 0],
  ![102168, 6849, 1935, 0],
  ![502000, 6849, 1935, 0]
]
private def h1p_na_hvy_seedTab (i : ℕ) : Mass := h1p_na_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_na_hvy.cutWeight 0) i k = h1p_na_hvy_seedTab i k :=
  running_eq_table_fast 21 (h1p_na_hvy.cutWeight 0) h1p_na_hvy_seedTab (by decide) (by decide +kernel)
private theorem h1p_na_hvy_seedLimit_eq : h1p_na_hvy.seedLimit = (1034778831512 / 1849 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_na_hvy.cutWeight 0) h1p_na_hvy.history h1p_na_hvy_seedTab h1p_na_hvy_seedRun]
  decide +kernel

private def h1p_na_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6501, 515],
  ![0, 0, 6501, 515],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 7804, 670],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 15608, 1340],
  ![0, 0, 28565, 1340],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 29202, 2458],
  ![0, 0, 43419, 2928],
  ![0, 0, 43419, 2928],
  ![0, 0, 58404, 4916],
  ![0, 0, 68112, 5856],
  ![0, 0, 68112, 5856],
  ![0, 0, 87606, 7374],
  ![0, 0, 102168, 8784],
  ![0, 0, 502000, 8784]
]
private def h1p_na_hvy_pointTab (i : ℕ) : Mass := h1p_na_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_na_hvy.cutWeight 2) i k = h1p_na_hvy_pointTab i k :=
  running_eq_table_fast 21 (h1p_na_hvy.cutWeight 2) h1p_na_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_na_hvy_pointLimit_eq : h1p_na_hvy.pointLimit = 428243818080 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_na_hvy.cutWeight 2) (fun _ => h1p_na_hvy.initialMass) h1p_na_hvy_pointTab h1p_na_hvy_pointRun]
  decide +kernel

private def h1p_na_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1628742415212, 110108278974, 28310704956, 163256750],
  ![1628742415212, 110108278974, 28310704956, 252635343],
  ![1628742415212, 110108278974, 28310704956, 400478028],
  ![1628742415212, 110108278974, 28310704956, 609200059],
  ![1628742415212, 110108278974, 28310704956, 877219322],
  ![1628742415212, 161257472104, 28310704956, 1472244266],
  ![1628742415212, 161257472104, 28310704956, 1472244266],
  ![1628742415212, 161257472104, 28310704956, 1503454166],
  ![1628742415212, 169397855993, 28310704956, 2320875352],
  ![1628742415212, 326998453920, 28310704956, 2767347940],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3521327440],
  ![1830560718684, 326998453920, 34352005816, 3588650884],
  ![2938220825985, 412383063852, 43647998175, 3831011685],
  ![2938220825985, 412383063852, 43647998175, 4259843160],
  ![4713001656624, 597006190044, 88443425376, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![6478598342304, 717890400828, 122700726180, 5418548376],
  ![9997217736444, 955024144326, 187606168056, 5651169444],
  ![13741264567008, 1216693002060, 260251222860, 5651169444],
  ![90372075610000, 1644807172475, 260251222860, 5651169444]
]
private def h1p_na_hvy_chTab (i : ℕ) : Mass := h1p_na_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_na_hvy.chargedWeight i k = h1p_na_hvy_chTab i k :=
  running_eq_table_fast 21 h1p_na_hvy.chargedWeight h1p_na_hvy_chTab (by decide) (by decide +kernel)

private def h1p_na_hvy_frame : Koala6976.Band2351.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 169310, 781023, [(169310, 110108278974), (111297, 0), (53837, 0), (40848, 0), (28158, 0), (16338, 51149193130), (16338, 0), (16338, 0), (9818, 8140383889), (6958, 157600597927), (6958, 0), (6958, 0), (6958, 0), (6164, 85384609932), (6164, 0), (4416, 184623126192), (4416, 120884210784), (4416, 0), (4198, 237133743498), (4198, 261668857734), (4198, 428114170415)], [(781023, 28310704956), (596992, 0), (548851, 0), (327536, 0), (237380, 0), (143890, 0), (143890, 0), (141254, 0), (99108, 0), (68451, 0), (68451, 6041300860), (68451, 0), (68451, 0), (58394, 9295992359), (58394, 0), (43689, 44795427201), (43689, 34257300804), (43689, 0), (40234, 64905441876), (40234, 72645054804), (40234, 0)]⟩
private def h1p_na_hvy_v0 : Koala6976.Band2351.ExactRank.Vertex := ⟨0, 0, (807937162626599 / 1036999407 : ℚ)⟩
private def h1p_na_hvy_rest : List Koala6976.Band2351.ExactRank.Vertex := [
  ⟨184031, (34503540201301199045 / 807934273388544 : ℚ), 110108278974⟩,
  ⟨232172, (73398304056499095749 / 807934273388544 : ℚ), 110108278974⟩,
  ⟨453487, 162352, (235218752620136384039 / 1036999407 : ℚ)⟩,
  ⟨543643, 162352, (308058874971753956903 / 1036999407 : ℚ)⟩,
  ⟨637133, 163146, (382951150377778431527 / 1036999407 : ℚ)⟩,
  ⟨639769, 163146, (385080865122430633511 / 1036999407 : ℚ)⟩,
  ⟨681915, 163146, (419132063008664208935 / 1036999407 : ℚ)⟩,
  ⟨712572, 164894, (442488634918053627431 / 1036999407 : ℚ)⟩,
  ⟨722629, 164894, (450614029905522214439 / 1036999407 : ℚ)⟩,
  ⟨737334, 164894, (462494703395700753959 / 1036999407 : ℚ)⟩,
  ⟨740789, 164894, (465286116310258173479 / 1036999407 : ℚ)⟩,
  ⟨781023, 164894, (497792543865772852775 / 1036999407 : ℚ)⟩
]
private theorem h1p_na_hvy_pointwise : h1p_na_hvy.Pointwise :=
  pointwise_of_checked h1p_na_hvy h1p_na_hvy_chTab h1p_na_hvy_chRun h1p_na_hvy_frame h1p_na_hvy_v0 h1p_na_hvy_rest 102110926590446804
    (by decide +kernel) (by decide +kernel) (by rw [h1p_na_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_na_hvy_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_na_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_na_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_na_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_na_hvy [some 0, some 0, some 0, some 0, some 0, some 0, some 1, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2, none, none, none, none, some 0, none, some 3, none, some 0, some 0, some 5, some 5, some 1, some 1, some 7, some 7, some 1, none, none, none, none, none, none, some 9, some 2, none, none, none, none, some 1, some 14, some 13, some 3, none, none, none, none, some 3, some 22, some 21, none, none, none, none, none, none, none, some 31, none, some 7, some 43, none, none, none, none, none, some 11, none, none, none] (by decide +kernel) i k

theorem h1p_na_hvy_valid : h1p_na_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_na_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_na_hvy_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_na_hvy _ h1p_na_hvy_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_na_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_na_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_na_hvy
end
end Koala6976.Band2351.WideProfiles

end
