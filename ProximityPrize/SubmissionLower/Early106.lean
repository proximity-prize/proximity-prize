import ProximityPrize.SubmissionLower.Initial80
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
variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
    {I : Ideal Ambient} {j : Fin 25}

def first106 (R : Rows prof F Crt) (I : Ideal Ambient) : Prop :=
  ∀ i ∈ early, Native I (reserve i+1) (free R i)

theorem firstCut106 (fail : ¬ first106 R I) :
    ∃ C : Jet, RowCaps C (freeShape 4) ∧ toJet C ∉ I ∧
    ∀ γ ∈ R.marks, OnMark R.family I γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  unfold first106 at fail
  push Not at fail
  obtain ⟨i,hi,hn⟩ := fail
  obtain ⟨C,c,h,z⟩ := PrefixStage.failed_contact (free_cap R i) hn
  exact ⟨C,enlarge (early_fit i hi) c,h,fun γ m _ => z _ _ (R.main_contact i γ m).1⟩

def Staged106 (Xr:Root R) (I:Ideal Ambient) (j:Fin 25) :=
  j∈early ∧ Through (free R) Xr.factors j I

theorem staged106_system (Xr : Root R) (h : Staged106 Xr I j) (root:I∈rootSet Xr.ini)
    (test:first106 R I) : System {I} (freeShape j) := by
  have cap:Included (freeShape 0) (freeShape j):=by
    have d:=h.1
    simp only [early,List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl|rfl <;> intro k <;> fin_cases k <;> decide +kernel
  apply system_of_traces (free_nz R 0) Xr.good (enlarge cap (free_cap R 0)) (free_cap R) [j]
  · intro l hl
    obtain rfl:=List.mem_singleton.mp hl
    intro k;exact le_rfl
  · intro J HJ
    obtain rfl:=mem_singleton.mp HJ
    exact ⟨j,List.mem_singleton_self j,h.2⟩
  intro J HJ i hi k a ha
  obtain rfl:=mem_singleton.mp HJ
  obtain rfl:=List.mem_singleton.mp hi
  exact Cheap80.lowered (Xr.live root).1 (Nat.lt_of_succ_lt (reserve_small i)) (test i h.1) k a ha [] (by simp)

def firstCap106 (j:Fin 25) (k:Fin 4) :=
  max (pairCap (⟨0,74,16,855⟩:Shape) (freeShape j) k) (pairCap (freeShape 3) (freeShape 4) k / 3)
def secondCap106 (j:Fin 25) (k:Fin 4) :=
  max (pairCap (⟨0,70,15,968⟩:Shape) (freeShape j) k) (pairCap (freeShape 4) (freeShape 14) k / 6)
def thirdCap106 (j:Fin 25) (k:Fin 4) := pairCap (freeShape 19) (freeShape j) k / 17

theorem first106_bound (Xr : Root R) (h : Staged106 Xr I j) (root:I∈rootSet Xr.ini)
    (test:first106 R I) : ∀ k,sectionDegree I k≤firstCap106 j k := by
  have sys := staged106_system Xr h root test
  have live:=Xr.live root
  exact sys.point (r:=2) (e:=3) (free_ode_guard j).jb (mem_singleton_self I) live.1
    (free_nz R 3) (free_cap R 3) (by decide) (free_seed_small 3)
    (R.fixedFree 3) (live.2.1 3).1 (free_nz R 4) (free_cap R 4)
    (by decide) (free_seed_small 4) (by decide) (test 3 (by decide)) (test 4 (by decide))
    ⟨0,74,16,855⟩ (by decide) (by intro k;fin_cases k <;> decide +kernel)

theorem second106_bound (Xr : Root R) (h : Staged106 Xr I j) (root:I∈rootSet Xr.ini)
    (test:MiniPre R I) : ∀ k,sectionDegree I k≤secondCap106 j k := by
  have sys:= staged106_system Xr h root (fun i hi=>test i ((show early ⊆ miniTests by decide) hi))
  have live:=Xr.live root
  exact sys.point (r:=5) (e:=4) (free_ode_guard j).jb (mem_singleton_self I) live.1
    (free_nz R 4) (free_cap R 4) (by decide) (free_seed_small 4)
    (R.fixedFree 4) (live.2.1 4).1 (free_nz R 14) (free_cap R 14)
    (by decide) (free_seed_small 14) (by decide) (test 4 (by decide)) (test 14 (by decide))
    ⟨0,70,15,968⟩ (by decide) (by intro k;fin_cases k <;> decide +kernel)

theorem third106_bound (Xr : Root R) (h : Staged106 Xr I j) (root:I∈rootSet Xr.ini)
    (test:Pre R I) (du:dual I) : ∀ k,sectionDegree I k≤thirdCap106 j k := by
  have sys := staged106_system Xr h root (fun i hi=>test i ((show early ⊆ tests by decide) hi))
  have act:=(Xr.live root).1
  have live (J) (m:J∈({I}:Finset (Ideal Ambient))) : Active J ∧ dual J ∧ orderOn J (free R 19) 17 := by
    obtain rfl:=mem_singleton.mp m
    exact ⟨act,du, Rank80.order_all act (free_cap R 19) (free_seed_small 19)
      (Nat.lt_of_succ_lt (reserve_small 19)) (test 19 (by decide))⟩
  intro k
  rw [thirdCap106,Nat.le_div_iff_mul_le (by decide : 0 < 17),Nat.mul_comm]
  simpa only [mass,Finset.sum_singleton] using
    sys.dual_bound (free_ode_guard j).jb (free_nz R 19) (free_cap R 19) (by decide) (by decide) live k

end
end Band78A1.Early80
