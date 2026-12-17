import ProximityPrize.SubmissionLower.Two80
import ProximityPrize.SubmissionLower.Band78A1_RootIntro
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
theorem clean_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (S : Finset (Ideal Ambient)) (geom : SectionGeometry S) (fit : Fits S prof.initialCap)
    (content : Seeds) (cn : content≠0) (cc : content.totalDegree≤(freeShape 0).U)
    (cover : ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨
      ∃ J∈S,OnMark R.family J γ) :
    ∃ ini : Initial R, ini.rankExit ∪ ini.parents ⊆ S ∧ ∀ J ∈ ini.rankExit, R.Clean J := by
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
    rank,parents,?_,?_,?_,?_,?_⟩,?_,?_⟩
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
          · exact Or.inl (fixed_of_not_clean R hγ on clean)
        · have mem : J∈constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
            mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))))
  · exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))


  · exact fun _ h => (mem_filter.mp h).2.1

variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

def free (R : Rows prof F Crt) (i : Fin 25) := (R.slot (helperIdx i)).out.free i

structure Root (R : Rows prof F Crt) extends InitialC R where
  factors : Finset Jet
  good : IntroFactors (free R 0) factors
  trace : Traces prof (free R) factors introIndices cs
  lift : ∀ J ∈ ini.rankExit ∪ ini.parents, Lift88 prof J
  clean : ∀ J ∈ ini.rankExit, R.Clean J

theorem get_root (R : Rows prof F Crt) (ac : Access103 (Zmarks103 R)) (ext:Outer103 (prof.movingShape 0)) : Nonempty (Root R) := by
  obtain ⟨A,total,cs,g,tr,lift,le,sp,fit,ct,cn,cc,cover⟩ := sections_traced R ac ext
  obtain ⟨ini,sub,clean⟩ := clean_initial R (unionAll cs) (split_geom sp) fit ct cn cc cover
  exact ⟨⟨⟨ini,total,le,cs,sp,sub⟩,A,g,tr,fun I h => lift I (sub h),clean⟩⟩

variable {R : Rows prof F Crt}

def rootSet (ini : Initial R) := ini.rankExit ∪ ini.parents
theorem Root.live (Xr : Root R) {J} (h : J ∈ rootSet Xr.ini) : Active J ∧ R.Clean J := by
  rcases mem_union.mp h with h|h
  · exact ⟨(Xr.ini.rank_geom _ h).1,Xr.clean J h⟩
  · exact ⟨(Xr.ini.parent_geom _ h).1,(Xr.ini.parent_geom _ h).2.2.2⟩

def early : List (Fin 25) := [1,3,4]
def tests : List (Fin 25) := [1,3,4,14,19]
def Pre (R : Rows prof F Crt) (J : Ideal Ambient) : Prop :=
    ∀ i ∈ tests, Native J (reserve i+1) (free R i)
def touched (Xr : Root R) (J : Ideal Ambient) : Prop :=
    ∃ i ∈ early, Through (free R) Xr.factors i J
def batch (Xr : Root R) :=
  (rootSet Xr.ini).filter (fun J => touched Xr J ∧ Pre R J)
def dualBatch (Xr : Root R) := (batch Xr).filter dual
theorem free_cap (R : Rows prof F Crt) (i : Fin 25) :
    RowCaps (free R i) (freeShape i) := (R.slot (helperIdx i)).out.free_caps i
theorem free_nz (R : Rows prof F Crt) (i : Fin 25) :
    free R i ≠ 0 := (R.slot (helperIdx i)).out.free_ne i
theorem early_fit : ∀ i ∈ early, Included (freeShape i) (freeShape 4) := by
  simp only [early,List.mem_cons,List.not_mem_nil,or_false]
  intro i h
  rcases h with rfl|rfl|rfl <;> intro j <;> fin_cases j <;> decide +kernel
theorem tests_fit : ∀ i ∈ tests, Included (freeShape i) (freeShape 19) := by
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false]
  intro i h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> intro j <;> fin_cases j <;> decide +kernel

theorem root_system (Xr : Root R) {S : Finset (Ideal Ambient)} (sub : S ⊆ batch Xr) :
    System S (freeShape 4) := by
  apply system_of_traces (free_nz R 0) Xr.good (enlarge (by intro j;fin_cases j <;> decide +kernel)
    (free_cap R 0)) (free_cap R) early early_fit (fun I h => (mem_filter.mp (sub h)).2.1)
  intro J h i hi j a ha
  have m := mem_filter.mp (sub h)
  have he : i ∈ tests := by
    simp only [early,tests,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    tauto
  have test := Cheap80.lowered (Xr.live m.1).1 (Nat.lt_of_succ_lt (reserve_small i)) (m.2.2 i he) j a ha
  exact test [] (by simp)

def dualCap (k : Fin 4) := pairCap (freeShape 19) (freeShape 4) k / 17
theorem batch_bound (Xr : Root R) : Fits (dualBatch Xr) dualCap := by
  have sys := root_system Xr (S := dualBatch Xr) (filter_subset ..)
  have live (J) (m : J ∈ dualBatch Xr) : Active J ∧ dual J ∧ orderOn J (free R 19) 17 := by
    have a := mem_filter.mp (mem_filter.mp m).1
    have act := (Xr.live a.1).1
    exact ⟨act,(mem_filter.mp m).2, Rank80.order_all act (free_cap R 19) (free_seed_small 19)
      (Nat.lt_of_succ_lt (reserve_small 19)) (a.2.2 19 (by decide))⟩
  intro k
  rw [dualCap,Nat.le_div_iff_mul_le (by decide : 0 < 17),Nat.mul_comm]
  exact sys.dual_bound (by decide) (free_nz R 19) (free_cap R 19) (by decide) (by decide) live k

def ptCap (k : Fin 4) :=
  max (pairCap (⟨0,63,14,739⟩ : Shape) (freeShape 4) k)
    (pairCap (freeShape 14) (freeShape 19) k / 10)
theorem point_bound (Xr : Root R) {I} (h : I ∈ batch Xr) : ∀ k, sectionDegree I k ≤ ptCap k := by
  have sys := root_system Xr (S := batch Xr) (fun _ m => m)
  have m := mem_filter.mp h
  have live := Xr.live m.1
  exact sys.point (r:=9) (e:=7) (by decide) h live.1
    (free_nz R 14) (free_cap R 14) (by decide) (free_seed_small 14)
    (R.fixedFree 14) (live.2.1 14).1 (free_nz R 19) (free_cap R 19)
    (by decide) (free_seed_small 19) (by decide) (m.2.2 14 (by decide)) (m.2.2 19 (by decide))
    ⟨0,63,14,739⟩ (by decide) (by intro j;fin_cases j <;> decide +kernel)

theorem pre_cut {I} (fail : ¬ Pre R I) :
    ∃ C : Jet, RowCaps C (freeShape 19) ∧ toJet C ∉ I ∧
    ∀ γ ∈ R.marks, OnMark R.family I γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  unfold Pre at fail
  push Not at fail
  obtain ⟨i,hi,hn⟩ := fail
  obtain ⟨C,c,h,z⟩ := PrefixStage.failed_contact (free_cap R i) hn
  exact ⟨C,enlarge (tests_fit i hi) c,h,fun γ m _ => z _ _ (R.main_contact i γ m).1⟩
def miniTests : List (Fin 25) := [1,3,4,14]
def MiniPre (R : Rows prof F Crt) (J : Ideal Ambient) : Prop :=
    ∀ i ∈ miniTests, Native J (reserve i+1) (free R i)
def miniBatch (Xr : Root R) :=
  (rootSet Xr.ini).filter (fun J => touched Xr J ∧ MiniPre R J)
theorem miniTests_fit : ∀ i ∈ miniTests, Included (freeShape i) (freeShape 14) := by
  simp only [miniTests,List.mem_cons,List.not_mem_nil,or_false]
  intro i h
  rcases h with rfl|rfl|rfl|rfl <;> intro j <;> fin_cases j <;> decide +kernel

theorem mini_system (Xr : Root R) {S : Finset (Ideal Ambient)} (sub : S ⊆ miniBatch Xr) :
    System S (freeShape 4) := by
  apply system_of_traces (free_nz R 0) Xr.good (enlarge (by intro j;fin_cases j <;> decide +kernel)
    (free_cap R 0)) (free_cap R) early early_fit (fun I h => (mem_filter.mp (sub h)).2.1)
  intro J h i hi j a ha
  have m := mem_filter.mp (sub h)
  have he : i ∈ miniTests := by
    simp only [early,miniTests,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    tauto
  have test := Cheap80.lowered (Xr.live m.1).1 (Nat.lt_of_succ_lt (reserve_small i)) (m.2.2 i he) j a ha
  exact test [] (by simp)

def miniCap (k : Fin 4) :=
  max (pairCap (⟨0,70,15,968⟩ : Shape) (freeShape 4) k)
    (pairCap (freeShape 4) (freeShape 14) k / 6)
theorem mini_bound (Xr : Root R) {I} (h : I ∈ miniBatch Xr) : ∀ k, sectionDegree I k ≤ miniCap k := by
  have sys := mini_system Xr (S := miniBatch Xr) (fun _ m => m)
  have m := mem_filter.mp h
  have live := Xr.live m.1
  exact sys.point (r:=5) (e:=4) (by decide) h live.1
    (free_nz R 4) (free_cap R 4) (by decide) (free_seed_small 4)
    (R.fixedFree 4) (live.2.1 4).1 (free_nz R 14) (free_cap R 14)
    (by decide) (free_seed_small 14) (by decide) (m.2.2 4 (by decide)) (m.2.2 14 (by decide))
    ⟨0,70,15,968⟩ (by decide) (by intro j;fin_cases j <;> decide +kernel)

theorem mini_cut {I} (fail : ¬ MiniPre R I) :
    ∃ C : Jet, RowCaps C (freeShape 14) ∧ toJet C ∉ I ∧
    ∀ γ ∈ R.marks, OnMark R.family I γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  unfold MiniPre at fail
  push Not at fail
  obtain ⟨i,hi,hn⟩ := fail
  obtain ⟨C,c,h,z⟩ := PrefixStage.failed_contact (free_cap R i) hn
  exact ⟨C,enlarge (miniTests_fit i hi) c,h,fun γ m _ => z _ _ (R.main_contact i γ m).1⟩

end
end Band78A1.Early80
