import ProximityPrize.SubmissionLower.Two80
import ProximityPrize.SubmissionLower.Fibre87
import ProximityPrize.SubmissionLower.Energy87

section MergedFibrePair87
namespace Band78A1.Early80
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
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


open P1_7_4_1 (factorDegree_add ownShape)

/-- A proper first seed cut through an irreducible moving row
retains every order except for at most one. -/
theorem fibre_self87 {I : Ideal Ambient} (act:Active I)
    {f:Jet} (irr:Irreducible f) (uses:UsesSeed f)
    (small:(ownShape f).U < K1.p)
    {n:ℕ} (few:n ≤ 10) (two:2 ≤ n) (nat:Native I n f) (k:Fin 4) :
    (n-1)*sectionDegree I k ≤ pairCap (ownShape f) (ownShape f) k:=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le' two
  have rs:r+1<K1.p:=lt_of_lt_of_le (by omega:r+1<10) (by decide)
  have pick : ∃ i a,a ≤ 1 ∧ ¬ f ∣ seedHasse i a f:=by
    by_contra! h
    have d:=hasse_power irr uses irr.ne_zero (own_caps f) small h
    rw [pow_succ',pow_one] at d
    have hd:f*f ∣ f*1:=by simpa using d
    exact irr.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left irr.ne_zero).mp hd))
  obtain ⟨i,a,ha,hd⟩:=pick
  have prop:=irreducible_cut irr hd
  have jb:=own_J_le_B irr.ne_zero
  have bound:=P1_7_4_1_2.proof _ _ (own_caps f) i a
  have h1:orderOn I f (r+1):=Rank80.order_all act (own_caps f) small
    (by omega) (fun w hw=>nat w (by omega))
  have h2:orderOn I (seedHasse i a f) (r+1):=Rank80.order_all act bound small
    (by omega) (fun w hw=>Cheap80.lowered act rs nat i a (by omega) w (by omega))
  have positive:0<wt I (r+1):=by unfold wt; split <;> positivity
  have pair:=P1_7_4_2.sections f (seedHasse i a f) _ _ {I} k _
    prop.left_ne prop.right_ne (K1_14_2_2R.toJet_relPrime_of_properPair prop) jb jb
    (own_caps f) bound positive (by
      intro J mem
      obtain rfl:=Finset.mem_singleton.mp mem
      refine ⟨act,fun _ => ?_⟩
      simpa only [wt] using K1_14_2_2_4_4.proof _ _ _ act (r+1) (Nat.succ_pos _) h1 h2)
  have le:r+2-1 ≤ wt I (r+1):=by
    unfold wt;split
    · simp [sq]
    · omega
  apply (Nat.mul_le_mul_right _ le).trans
  simpa only [K1_14_2_2.mass,Finset.sum_singleton] using pair

end
end Band78A1.Early80


end MergedFibrePair87

section MergedMoment87
namespace Band78A1.Early80
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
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


open P1_7_4_1 (factorDegree_add ownShape)

/-- Quadratic bound from one row of order ten and a system avoiding
each irreducible factor of the row. -/
theorem System.moment87 {S:Finset (Ideal Ambient)} {t:Shape} (sys:System S t)
    (jt:t.J ≤ t.B) {I:Ideal Ambient} (mem:I∈S) (act:Active I) (nd:¬dual I)
    {P:Jet} {s:Shape} (nz:P≠0) (cap:RowCaps P s) (small:s.U<K1.p)
    (A:FixedPart P s) (clean:¬fixedOn A.equation I) (contact:Native I 10 P)
    (k:Fin 4) (j:Fin 3) (axis:(k=1 ∧ j=1) ∨ (k=2 ∧ j=0))
    (bp:0<degreeVector s j) (up:0<s.U)
    (bt:9*degreeVector t j ≤ 10*degreeVector s j) (ut:9*t.U ≤ 10*s.U) :
    9*sectionDegree I k ≤ 2*degreeVector s j*s.U:=by
  by_contra! h
  let size (Q:Jet):=10*(factorDegree Q j*s.U+degreeVector s j*factorDegree Q 2)
  let unit:=2*degreeVector s j*s.U
  have one (f:Jet) (ir:Irreducible f) (dvd:f∣P) (m:ℕ) (pos:0<m) (le:m≤10)
      (hm:Native I m f) : unit*m < size f:=by
    have onf:toJet f ∈ I:=hm [] (by simpa using pos)
    have uses:UsesSeed f:=by
      by_contra hf
      obtain ⟨g,hg⟩:=K1_14_3R.fixed_of_no_seed f hf
      rw [A.factorization] at dvd
      rcases ir.prime.dvd_or_dvd dvd with dl | dr
      · exact clean (I.mem_of_dvd (map_dvd toJet dl) onf)
      · rw [←hg] at ir dr
        exact A.stripped g ir dr
    have small':(ownShape f).U < K1.p:=
      ((caps_iff _ _).mp (divisor_caps nz cap dvd) 2).trans_lt small
    refine Rank87.energy (a:=factorDegree f j) (y:=factorDegree f 2) h bp up bt ut pos le ?_ ?_
    · have value:=sys.single jt mem act ir onf (own_J_le_B ir.ne_zero) (own_caps f) k
      rcases axis with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact value
    intro two
    have value:=fibre_self87 act ir uses small' le two hm k
    rcases axis with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact value
  have all (Q:Jet) (dvd:Q∣P) (n:ℕ) (le:n ≤ 10) (test:Native I n Q)
      (pos:0<n) : unit*n < size Q:=by
    induction Q using UniqueFactorizationMonoid.induction_on_prime generalizing n with
    | h₁ => exact False.elim (nz (zero_dvd_iff.mp dvd))
    | h₂ v hu =>
      have hin:toJet v ∈ I:=test [] (by simpa using pos)
      exact False.elim (act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ hin (hu.map toJet)))
    | h₃ Q f nq pf ih =>
      have fd:f∣P:=(dvd_mul_right _ _).trans dvd
      have qd:Q∣P:=(dvd_mul_left _ _).trans dvd
      obtain ⟨a,b,eq,hf,hq⟩:=Rank87.distribute act nd (divisor_caps nz cap dvd) small le test
      have ha:0<a → unit*a < size f:=fun h => one f pf.irreducible fd a h (by omega) hf
      have hb:0<b → unit*b < size Q:=fun h => ih qd b (by omega) hq h
      have add:size (f*Q)=size f+size Q:=by
        unfold size
        rw [factorDegree_add pf.ne_zero nq,factorDegree_add pf.ne_zero nq]
        ring
      rw [add,←eq,mul_add]
      by_cases hz:a=0
      · rw [hz,mul_zero,zero_add]
        exact (hb (by omega)).trans_le (Nat.le_add_left _ _)
      by_cases hw:b=0
      · rw [hw,mul_zero,add_zero]
        exact (ha (by omega)).trans_le (Nat.le_add_right _ _)
      exact Nat.add_lt_add (ha (by omega)) (hb (by omega))
  have hd:=all P (dvd_refl P) 10 le_rfl contact (by decide)
  have hc:=Nat.mul_le_mul_right s.U ((caps_iff P s).mp cap j)
  have hu:=Nat.mul_le_mul_left (degreeVector s j) ((caps_iff P s).mp cap 2)
  change degreeVector s j*factorDegree P 2 ≤ degreeVector s j*s.U at hu
  unfold unit size at hd
  nlinarith only [hc,hu,hd]

end
end Band78A1.Early80


end MergedMoment87
