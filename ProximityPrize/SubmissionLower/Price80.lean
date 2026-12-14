import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Initial80
import ProximityPrize.SubmissionLower.Band78A1_ClassCert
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
abbrev Vec := Fin 4 → ℕ
def add (u v : Vec) : Vec := fun k => u k + v k
def dom (u v : Vec) : Prop := ∀ k, u k ≤ v k
instance (x y : Vec) : Decidable (dom x y) := by unfold dom; infer_instance
theorem add_dot (u v w : Vec) : dot (add u v) w = dot u w + dot v w := by
  simp [dot,add,add_mul,sum_add_distrib]
theorem dom_dot {u v : Vec} (d : dom u v) (w : Vec) : dot u w ≤ dot v w :=
  sum_le_sum fun k _ => Nat.mul_le_mul_right _ (d k)
theorem dot_dom {u v : Vec} (d : dom u v) (w : Vec) : dot w u ≤ dot w v :=
  sum_le_sum fun k _ => Nat.mul_le_mul_left _ (d k)
def normalFee (s : Shape) (a h : ℕ) : Vec := fun k =>
  (a+1)*weight s 0 k + h*weight s 1 k + weight s 2 k
structure Rated (s : Shape) (cap W : Vec) (a h : ℕ) : Prop where
  rate : Band.near.RateOK a h
  small : a < K1.p
  deg : dot (weight s 0) cap ≤ a
  pay : dom (normalFee s a h) W

variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
def atParent (R : Rows prof F Crt) (I : Ideal Ambient) :=
  R.marks.filter (OnMark R.family I)
theorem rate_pay {I : Ideal Ambient} {s : Shape} {cap W : Vec} {a h : ℕ}
    (valid : Rated s cap W a h) (hi : M.overhead.toNat ≤ Band.near.last)
    (act : Active I) (fit : dom (sectionDegree I) cap)
    (jb : s.J ≤ s.B)
    (cut : ∃ C : Jet, RowCaps C s ∧ toJet C ∉ I ∧
      ∀ γ ∈ R.marks, OnMark R.family I γ → jetAt C (M.label γ) (R.family.scalar γ) = 0) :
    (atParent R I).card ≤ dot W (sectionDegree I) := by
  obtain ⟨P,pc,proper,zero⟩ := cut
  let G : Family M (atParent R I) :=
    ⟨R.family.scalar,fun γ hγ => R.family.mark γ (mem_filter.mp hγ).1,
      R.family.distinct.mono (filter_subset _ _)⟩
  obtain ⟨C,cost,cover⟩ := proper_cut G s jb act pc proper
    (fun γ hγ=>zero γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
  have deg := (cost 0).trans ((dot_dom fit _).trans valid.deg)
  have cnt := Band.near.curve_count R.family hi valid.rate C
    ((Nat.cast_le (α:=ℚ)).mpr deg) (min_le_left ..) (deg.trans_lt valid.small)
  have c : (curveMarks R.family C).card ≤ a*C.cost 0 + h*C.cost 1 + C.cost 0 := by
    exact_mod_cast cnt
  have sub : atParent R I ⊆ C.direct ∪ curveMarks R.family C := by
    intro γ m
    rcases cover γ m (mem_filter.mp m).2 with d | ⟨Q,hQ,on⟩
    · exact mem_union_left _ d
    · exact mem_union_right _ (mem_curveMarks (mem_filter.mp m).1 hQ on)
  apply le_trans _ (dom_dot valid.pay _)
  have eq : dot (normalFee s a h) (sectionDegree I) =
      dot (weight s 2) (sectionDegree I) +
      (a * dot (weight s 0) (sectionDegree I) + h * dot (weight s 1) (sectionDegree I) +
      dot (weight s 0) (sectionDegree I)) := by
    simp only [dot,normalFee,add_mul,sum_add_distrib,mul_assoc,one_mul,← Finset.mul_sum]
    <;> ring
  rw [eq]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (cost 2) (c.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ (cost 0)) (Nat.mul_le_mul_left _ (cost 1))) (cost 0)))))

def Tangent (cap W : Vec) (piv xw yw : ℕ) : Prop :=
  1200000 ≤ W 0 ∧ xw+780003 ≤ W 1 ∧ yw+780004+cap 2 ≤ W 2 ∧
  390000*piv^2 ≤ yw*cap 2 ∧
  780000*cap 2*cap 1 + 390000*piv^2 ≤ xw*cap 1 + yw*cap 2 + 780000*piv*cap 1

theorem tangent_pay {cap W : Vec} {piv a h : ℕ} (ok : Tangent cap W piv a h)
    {x y : ℕ} (hx : x ≤ cap 1) (hy : y ≤ cap 2) (xy : x ≤ y) :
    Band.near.fixedFee (y+2) (min (x+1) (y+2)) ≤ 1200000 + W 1*x + W 2*y := by
  obtain ⟨_,ca,ch,lo,up⟩ := ok
  have bd : 780000*y*x ≤ a*x+h*y+390000*x^2 := by
    have wh : 780000*cap 2*x + 390000*piv^2 ≤ a*x+h*cap 2+780000*piv*x := by
      by_cases hs : 780000*cap 2 ≤ a+780000*piv
      · nlinarith only [Nat.mul_le_mul_right x hs,lo]
      · nlinarith only [Nat.mul_le_mul_right (cap 1 - x) (le_of_not_ge hs),up,
          Nat.sub_add_cancel hx,congrArg (fun n => (a+780000*piv)*n) (Nat.sub_add_cancel hx),
          congrArg (fun n => (780000*cap 2)*n) (Nat.sub_add_cancel hx)]
    have sqr : 2*piv*x ≤ piv^2+x^2 := by nlinarith [sq_nonneg ((piv:ℤ)-x)]
    by_cases hs : 780000*x ≤ h
    · nlinarith only [Nat.mul_le_mul_right y hs]
    · nlinarith only [wh,sqr,Nat.mul_le_mul_right (cap 2-y) (le_of_not_ge hs),
        congrArg (fun n => h*n) (Nat.sub_add_cancel hy),
        congrArg (fun n => 780000*x*n) (Nat.sub_add_cancel hy)]
  have lim : Band.near.lambda ≤ 195000 := by decide +kernel
  have lm : Band.near.mu ≤ 3 := by decide +kernel
  have hxy : (x : ℚ) ≤ y := by exact_mod_cast xy
  have h0 : (0 : ℚ) ≤ x := by positivity
  have hp : (0 : ℚ) ≤ 4*((y:ℚ)+2)*(x+1)-2*(x+1)^2 := by nlinarith
  have high := mul_le_mul_of_nonneg_left lim hp
  have hm := mul_le_mul_of_nonneg_left lm (show (0:ℚ) ≤ x+1 by positivity)
  have h1 : (780000:ℚ)*y*x ≤ a*(x:ℚ)+h*(y:ℚ)+390000*(x:ℚ)^2 := by exact_mod_cast bd
  have h2 : ((a:ℚ)+780003)*x ≤ W 1*(x:ℚ) := by exact_mod_cast Nat.mul_le_mul_right x ca
  have h3 : ((h:ℚ)+780004+cap 2)*y ≤ W 2*(y:ℚ) := by exact_mod_cast Nat.mul_le_mul_right y ch
  have yy : (y:ℚ)*y ≤ cap 2*(y:ℚ) := by exact_mod_cast Nat.mul_le_mul_right y hy
  apply (Nat.cast_le (α:=ℚ)).mp
  apply le_trans (C10.fixed_le_rank_near x y xy)
  unfold Koala6978.Band2429.ExactRank.rank
  push_cast
  linarith only [high,hm,h1,h2,h3,yy]

end
end Band78A1.Early80
