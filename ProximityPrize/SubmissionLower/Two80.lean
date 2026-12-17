import ProximityPrize.SubmissionLower.Trace80

section MergedAvoid80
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
set_option maxSynthPendingDepth 10
def Included (s t : Shape) : Prop := ∀ j, degreeVector s j ≤ degreeVector t j
theorem enlarge {s t : Shape} (h : Included s t) {Xr : Jet} (c : RowCaps Xr s) : RowCaps Xr t :=
  (caps_iff Xr t).mpr (fun j => ((caps_iff Xr s).mp c j).trans (h j))

structure System (S : Finset (Ideal Ambient)) (t : Shape) : Prop where
  avoids : ∀ G : Jet, Irreducible G →
    ∃ Q : Jet, RowCaps Q t ∧ (∀ I ∈ S, toJet Q ∈ I) ∧ ¬ G ∣ Q
  nonzero : ∃ Q : Jet, RowCaps Q t ∧ (∀ I ∈ S, toJet Q ∈ I) ∧ Q ≠ 0

theorem system_of_traces {later : Fin 25 → Jet} {P : Jet} (pn : P ≠ 0)
    {D : Finset Jet} (facts : IntroFactors P D)
    {t : Shape} (pc : RowCaps P t)
    (rows : ∀ i, RowCaps (later i) (freeShape i))
    (is : List (Fin 25)) (fit : ∀ i ∈ is, Included (freeShape i) t)
    {S : Finset (Ideal Ambient)}
    (hit : ∀ I ∈ S, ∃ i ∈ is, Through later D i I)
    (tests : ∀ I ∈ S, ∀ i ∈ is, ∀ j a, a ≤ reserve i → toJet (seedHasse j a (later i)) ∈ I) :
    System S t := by
  let E := D.filter (fun f => ∃ i ∈ is, Breaks later i f)
  let Xr := ∏ f ∈ E, f
  have sub : E ⊆ D := filter_subset .. 
  have dvd : Xr ∣ P := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro f hf g hg hne
      exact facts.pairwise (sub hf) (sub hg) hne
    · intro f hf
      exact (facts.factors f (sub hf)).2.1
  have cap := divisor_caps pn pc dvd
  have mem : ∀ I ∈ S, toJet Xr ∈ I := by
    intro I hI
    obtain ⟨i,hi,f,hf,hg,br⟩ := hit I hI
    exact I.mem_of_dvd (map_dvd toJet (Finset.dvd_prod_of_mem (fun f : Jet => f)
      (show f ∈ E from mem_filter.mpr ⟨hf,i,hi,br⟩))) hg
  refine ⟨?_,Xr,cap,mem,ne_zero_of_dvd_ne_zero pn dvd⟩
  intro G ir
  by_cases d : G ∣ Xr
  · obtain ⟨f,hf,dvd⟩ := (Prime.dvd_finsetProd_iff ir.prime (fun f : Jet => f)).mp d
    obtain ⟨_,i,hi,j,a,ha,br⟩ := mem_filter.mp hf
    have ass := ir.associated_of_dvd (facts.factors f (sub hf)).1 dvd
    exact ⟨_,enlarge (fit i hi) (P1_7_4_1_2.proof _ _ (rows i) j a),
      fun I m => tests I m i hi j a ha, fun h => br (ass.dvd'.trans h)⟩
  · exact ⟨Xr,cap,mem,d⟩

theorem System.single {S : Finset (Ideal Ambient)} {t : Shape} (sys : System S t)
    (jt : t.J ≤ t.B) {I : Ideal Ambient} (m : I ∈ S) (act : Active I)
    {G : Jet} (ir : Irreducible G) (onG : toJet G ∈ I)
    {s : Shape} (js : s.J ≤ s.B) (c : RowCaps G s) :
    ∀ k, sectionDegree I k ≤ pairCap s t k := by
  obtain ⟨Q,qc,onQ,d⟩ := sys.avoids G ir
  have pr := irreducible_cut ir d
  intro k
  have h := P1_7_4_2.sections G Q s t {I} k 1 pr.left_ne pr.right_ne
    (K1_14_2_2R.toJet_relPrime_of_properPair pr) js jt c qc (by decide) (by
      intro J hJ
      have eq : J = I := mem_singleton.mp hJ
      subst J
      refine ⟨act,fun _ => ?_⟩
      have a : orderOn I G 1 := ⟨1, act.prime.one_notMem, by
        rw [one_mul,pow_one];exact Submodule.mem_sup_left onG⟩
      have b : orderOn I Q 1 := ⟨1, act.prime.one_notMem, by
        rw [one_mul,pow_one];exact Submodule.mem_sup_left (onQ I m)⟩
      simpa using K1_14_2_2_4_4.proof G Q _ act 1 (by decide) a b)
  simpa [mass] using h

theorem System.dual_bound {S : Finset (Ideal Ambient)} {t : Shape} (sys : System S t)
    (jt : t.J ≤ t.B) {P : Jet} {s : Shape} (pn : P ≠ 0) (c : RowCaps P s)
    (js : s.J ≤ s.B) {n : ℕ} (pos : 0 < n)
    (live : ∀ I ∈ S, Active I ∧ dual I ∧ orderOn I P n) :
    ∀ k, n * mass S k ≤ pairCap s t k :=
  Tight80.gather pos pn c js jt live (fun G ir _ => sys.avoids G ir) sys.nonzero

end
end Band78A1.Early80

end MergedAvoid80

section MergedTwo80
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
open Tight80
open K1_14_2 (UsesSeed)
open P1_7_4_1 (hasse_power factorDegree_dvd factorDegree_pow)
set_option maxSynthPendingDepth 10

theorem two_orders {I : Ideal Ambient} (act : Active I)
    {P V : Jet} {s v : Shape} (nz : P ≠ 0) (cap : RowCaps P s) (jb : s.J ≤ s.B)
    (small : s.U < K1.p) (A : FixedPart P s) (clean : ¬ fixedOn A.equation I)
    (vn : V ≠ 0) (vc : RowCaps V v) (vj : v.J ≤ v.B) (vs : v.U < K1.p)
    {r e : ℕ} (rs : r+e < K1.p) (nat : Native I (r+1) P) (nV : Native I (r+e+1) V) :
    (∃ f : Jet, Irreducible f ∧ toJet f ∈ I ∧
      ∀ j, (e+1)*factorDegree f j ≤ degreeVector v j) ∨
    (∀ k, wt I (r+1) * sectionDegree I k ≤ pairCap s v k) := by
  obtain ⟨R,U,eq,out,inside⟩ := splitRow act P nz
  have nr : R ≠ 0 := fun h => nz (by rw [eq,h,mul_zero])
  have cr := divisor_caps nz cap (show R ∣ P from ⟨U,eq.trans (mul_comm ..)⟩)
  have native : Native I (r+1) R :=
    DifferentialContact.native_strip act.prime _ out (eq ▸ nat)
  by_cases low : ∃ f : Jet, Irreducible f ∧ toJet f ∈ I ∧
      ∀ j, (e+1)*factorDegree f j ≤ degreeVector v j
  · exact Or.inl low
  right
  have rr := Rank80.order_all act cr small (show r < K1.p by omega) native
  have vv : V ∈ space act v (r+1) :=
    ⟨vc,Rank80.order_all act vc vs (by omega) (fun w hw => nV w (by omega))⟩
  obtain ⟨Q,hQ,nq,avoid⟩ := choose_proper R nr (space act v (r+1)) ⟨V,vv,vn⟩ (by
    intro G irr div
    have mem := inside G irr div
    have seed : UsesSeed G := by
      by_contra hn
      obtain ⟨g,hg⟩ := K1_14_3R.fixed_of_no_seed G hn
      have dg := div.trans (show R ∣ P from ⟨U,eq.trans (mul_comm ..)⟩)
      rw [A.factorization] at dg
      rcases irr.prime.dvd_or_dvd dg with dl | dr
      · exact clean (I.mem_of_dvd (map_dvd toJet dl) mem)
      · rw [←hg] at irr dr
        exact A.stripped g irr dr
    by_contra none
    have leaves (i : Fin 2) (a : ℕ) (ha : a ≤ e) : G ∣ seedHasse i a V := by
      by_contra nd
      have cc := P1_7_4_1_2.proof v V vc i a
      exact none ⟨_,⟨cc,Rank80.order_all act cc vs (by omega)
        (fun w hw => Cheap80.lowered act rs nV i a (by omega) w (by omega))⟩,nd⟩
    have pw := hasse_power irr seed vn vc vs leaves
    apply low
    refine ⟨G,irr,mem,?_⟩
    intro j
    have h := (factorDegree_dvd vn pw j).trans ((caps_iff V v).mp vc j)
    rwa [factorDegree_pow irr.ne_zero] at h)
  have prop : ProperPair R Q := ⟨nr,nq,avoid⟩
  intro k
  have pos : 0 < wt I (r+1) := by unfold wt;split <;> positivity
  have bound := P1_7_4_2.sections R Q s v {I} k _ nr nq
    (K1_14_2_2R.toJet_relPrime_of_properPair prop) jb vj cr hQ.1 pos (by
      intro J mem
      obtain rfl := Finset.mem_singleton.mp mem
      refine ⟨act,fun _ => ?_⟩
      simpa only [wt] using K1_14_2_2_4_4.proof R Q _ act (r+1) (Nat.succ_pos _) rr hQ.2)
  simpa only [K1_14_2_2.mass,Finset.sum_singleton] using bound

theorem System.point {S : Finset (Ideal Ambient)} {t : Shape} (sys : System S t)
    (jt : t.J ≤ t.B) {I : Ideal Ambient} (m : I ∈ S) (act : Active I)
    {P V : Jet} {s v : Shape} (nz : P ≠ 0) (cap : RowCaps P s) (jb : s.J ≤ s.B)
    (small : s.U < K1.p) (A : FixedPart P s) (clean : ¬ fixedOn A.equation I)
    (vn : V ≠ 0) (vc : RowCaps V v) (vj : v.J ≤ v.B) (vs : v.U < K1.p)
    {r e : ℕ} (rs : r+e < K1.p) (nat : Native I (r+1) P) (nV : Native I (r+e+1) V)
    (u : Shape) (ju : u.J ≤ u.B) (fit : ∀ j, degreeVector v j / (e+1) ≤ degreeVector u j) :
    ∀ k, sectionDegree I k ≤ max (pairCap u t k) (pairCap s v k / (r+1)) := by
  rcases two_orders act nz cap jb small A clean vn vc vj vs rs nat nV with ⟨f,irr,hf,c⟩|h
  · have hu : RowCaps f u := (caps_iff f u).mpr (fun j =>
      ((Nat.le_div_iff_mul_le (Nat.succ_pos e)).mpr (by rw [Nat.mul_comm];exact c j)).trans (fit j))
    exact fun k => (sys.single jt m act irr hf ju hu k).trans (le_max_left ..)
  · intro k
    have d : r+1 ≤ wt I (r+1) := by
      unfold wt;split
      · rw [sq];exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      · exact le_rfl
    apply le_trans _ (le_max_right ..)
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ d).trans (h k)

end
end Band78A1.Early80

end MergedTwo80
