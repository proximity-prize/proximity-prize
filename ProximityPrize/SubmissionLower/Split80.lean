import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Sum80
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false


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
open Koala6978.Band78A1.WideShrink


open Band78A1.C10
open K1_14_3_2 (ProperPair)
open K1_14_2_2_2 (residualBudget)
open P0_10R_1 (section_bound component_height)

open K1_14_2_2_4 (pairCap)
open P1_7_4_1 (caps_iff)
open K1_14_2_2_2_1 (divisor_caps)
open Band78A1.C18 (chargeE)
open K1_14_2_2_2 (length_le_mass)
abbrev Trip := Fin 3 → ℕ
def mul3 (v d : Trip) := ∑ j, v j * d j
def project (W : Vec) (s : Shape) : Trip := fun j => ∑ k, W k * introWeight s k j
theorem project_eq (W : Vec) (s : Shape) (d : Trip) :
    dot W (classMass s d) = mul3 (project W s) d := by
  simp only [dot,classMass,mul3,project,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm
def max3 (v w : Trip) : Trip := fun j => max (v j) (w j)
def delta (v w : Trip) : Trip := fun j => v j - w j
def shrink (v : Trip) (i : Fin 25) : Trip := fun j => min (v j) (retainCap i j)

theorem step3 (v w cap d r tot : Trip) (bound : ∀ j, tot j ≤ cap j)
    (split : ∀ j, d j + r j = tot j) :
    mul3 v d + mul3 (max3 v w) r ≤ mul3 (delta v w) cap + mul3 w tot := by
  unfold mul3
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hm := Nat.mul_le_mul_left ((delta v w) j) (bound j)
  have hd : v j ≤ max3 v w j := le_max_left .. 
  have eq : max3 v w j = delta v w j + w j := by unfold delta max3;omega
  calc
    _ ≤ max3 v w j * (d j + r j) := by rw [mul_add];exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
    _ = delta v w j * tot j + w j * tot j := by rw [split j,eq,add_mul]
    _ ≤ _ := Nat.add_le_add_right hm _
theorem dot_add (u v w : Vec) : dot u (add v w) = dot u v + dot u w := by simp [dot,add,mul_add,sum_add_distrib]
theorem class_le (s : Shape) {d c : Trip} (le : ∀ j,d j ≤ c j) :
    dom (classMass s d) (classMass s c) :=
  fun _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le j)
theorem ord_le {d c : Trip} (le : ∀ j,d j ≤ c j) :
    dom (ordinaryBudget (d 2) (d 0)) (ordinaryBudget (c 2) (c 0)) := by
  intro k
  fin_cases k
  · exact le 0
  · exact le 2
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (le 2)) (le 0)
  · exact Nat.mul_le_mul (le 2) (le 2)

abbrev Menu := Option (Fin 25) → Vec
def charge (prof : Profile) (B : Menu) : List (Fin 25) → Trip → Trip → ℕ
  | [],cap,old =>
    mul3 (delta (project (B none) (prof.movingShape 0)) old) cap +
    dot (B none) (ordinaryBudget (cap 2) (cap 0))
  | i::is,cap,old =>
    let v := project (B (some i)) (freeShape i)
    mul3 (delta v old) cap + charge prof B is (shrink cap i) (max3 v old)

def Accepted (prof : Profile) (L : Ledger) (B : Menu) : List (Fin 25) → Trip → Prop
  | [],cap => Permit prof L false (terminalMass (prof.movingShape 0) cap) (B none)
  | i::is,cap => Permit prof L (decide (i ∈ early)) (classMass (freeShape i) cap) (B (some i)) ∧
      Accepted prof L B is (shrink cap i)

variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
def extra (Xr : Root R) (L : Ledger) (I : Ideal Ambient) :=
  if I ∈ rootSet Xr.ini then excess Xr L I else 0

theorem charge_bound (Xr : Root R) (ctx : Context M F D) (L : Ledger) (B : Menu)
    {is : List (Fin 25)} {d : Trip} {cs} (sp : Split (prof.movingShape 0) is d cs)
    (tr : Traces (free R) Xr.factors is cs) (cap old : Trip)
    (le : ∀ j, d j ≤ cap j) (ok : Accepted prof L B is cap) :
    ∑ I ∈ unionAll cs, extra Xr L I ≤ charge prof B is cap old + mul3 old d := by
  induction sp generalizing cap old with
  | nil tot S geom fit =>
    simp only [unionAll, Finset.union_empty, charge]
    let s := prof.movingShape 0
    have bound : dom (mass S) (terminalMass s cap) :=
      fun k => (fit k).trans (Nat.add_le_add (class_le s le k) (ord_le le k))
    have base : ∑ I ∈ S, extra Xr L I ≤ dot (B none) (mass S) := by
      rw [← sum_dot]
      apply sum_le_sum
      intro I m
      unfold extra
      split
      next hr =>
        exact permit_pay Xr ctx (pre:=false) (cap:=terminalMass s cap) ok hr
          (fun k => (length_le_mass m k).trans (bound k)) (by simp)
      next => exact Nat.zero_le _
    have sa := step3 (project (B none) s) old cap tot (fun _ => 0) tot le (fun _ => Nat.add_zero _)
    simp only [mul3,mul_zero,Finset.sum_const_zero,add_zero] at sa
    have ub : dot (B none) (mass S) ≤ dot (B none) (classMass s tot) +
        dot (B none) (ordinaryBudget (cap 2) (cap 0)) := by
      rw [← dot_add]
      exact dot_dom (fun k => (fit k).trans (Nat.add_le_add_left (ord_le le k) _)) _
    rw [project_eq] at ub
    exact base.trans (ub.trans ((Nat.add_le_add_right sa _).trans_eq (by unfold s mul3;ac_rfl)))
  | cons i is tot d rest S cs split ret geom fit tail ih =>
    change (∀ I ∈ S, Through (free R) Xr.factors i I) ∧ _ at tr
    rw [Accepted] at ok
    have small : ∀ j, d j ≤ cap j := fun j => (Nat.le_add_right _ _).trans ((split j).le.trans (le j))
    have rs : ∀ j, rest j ≤ shrink cap i j := fun j =>
      le_min ((Nat.le_add_left _ _).trans ((split j).le.trans (le j))) (ret j)
    have base : ∑ I ∈ S, extra Xr L I ≤ dot (B (some i)) (mass S) := by
      rw [← sum_dot]
      apply sum_le_sum
      intro I m
      unfold extra
      split
      next hr =>
        refine permit_pay Xr ctx ok.1 hr (fun k => (length_le_mass m k).trans ((fit k).trans
          (class_le (freeShape i) small k))) ?_
        exact fun hi => ⟨i,of_decide_eq_true hi,tr.1 I m⟩
      next => exact Nat.zero_le _
    have p := base.trans ((dot_dom fit _).trans_eq (project_eq _ _ _))
    let v := project (B (some i)) (freeShape i)
    have q := ih tr.2 (shrink cap i) (max3 v old) rs ok.2
    have ss := step3 v old cap d rest tot le split
    rw [charge,unionAll]
    exact (sum_union_le _ _ _).trans ((Nat.add_le_add p q).trans (by
      change mul3 v d + (_ + mul3 (max3 v old) rest) ≤ mul3 (delta v old) cap + _ + mul3 old tot
      unfold v at *; omega))

end
end Band78A1.Early80
