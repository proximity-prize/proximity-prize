import ProximityPrize.SubmissionLower.Rise88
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


open Gate88
open K1_14_2 (UsesSeed)
open Lower6960.HelperSource (WidthGuard cutoffCount)
variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
    {I : Ideal Ambient}


open K1_14 (Equation)
open P1_7_4_1 (ownShape hasse_power)
open K1_14_2_2_4_3 (ordinaryIncl ordinary_contraction)
open K1_14_2_2_2_1 (rowCaps_iff)
namespace Gate88
variable {P f : Jet}
theorem single {t : Shape}
    (jt : t.J ≤ t.B) (act : Active I)
    {G : Jet} (ir : Irreducible G) (onG : toJet G ∈ I)
    {s : Shape} (js : s.J ≤ s.B) (c : RowCaps G s)
    (choice:∃ Q : Jet, RowCaps Q t ∧ toJet Q ∈ I ∧ ¬ G ∣ Q) :
    ∀ k, sectionDegree I k ≤ pairCap s t k := by
  obtain ⟨Q,qc,onQ,d⟩ := choice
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
        rw [one_mul,pow_one];exact Submodule.mem_sup_left onQ⟩
      simpa using K1_14_2_2_4_4.proof G Q _ act 1 (by decide) a b)
  simpa [mass] using h


theorem ordinary (act:Active I) (comp:chainCompatible P P I)
    (ir:Irreducible f) (dvd:f∣P) (z:f.natDegree=0) (sm:(ownShape f).B<K1.p)
    (onf:toJet f∈I) :
    0 < (ownShape f).B ∧
    ∃ Q : Jet, RowCaps Q (chainShape (ownShape f)) ∧ toJet Q∈I ∧ ¬f∣Q := by
  let e:=f.coeff 0
  have eq:(C e:Jet)=f:=(eq_C_of_natDegree_eq_zero z).symm
  have ei:Irreducible e:=by
    have hc:Irreducible (C e:Jet):=eq.symm ▸ ir
    refine ⟨fun hh=>hc.not_isUnit (hh.map C),?_⟩
    intro x y he
    exact (hc.isUnit_or_isUnit (show C e=C x*C y by rw [he,map_mul])).imp isUnit_C.mp isUnit_C.mp
  have he:ordinaryIncl e ∈ I := by rw [K1_14_2_2_4_3.ordinaryIncl_apply,eq];exact onf
  have ep:0<e.natDegree:=by
    have hmem:e∈I.comap ordinaryIncl:=he
    have hn:I.comap ordinaryIncl ≠ ⊥:=fun hz=>ei.ne_zero (by simpa [hz] using hmem)
    obtain ⟨g,_,gp,hg⟩:=ordinary_contraction act hn
    rw [hg,Ideal.mem_span_singleton] at hmem
    exact gp.trans_le (natDegree_le_of_dvd hmem ei.ne_zero)
  have be:(ownShape f).B=e.natDegree:=by
    rw [←eq];exact K1_14_2_2_2_1.jetDegree_C e
  have bd:0<(ownShape f).B:=be.symm ▸ ep
  have jz:(ownShape f).J=0:=z
  obtain ⟨g,u,clr,hpair,_⟩:=K1_14_3R.ordinary_graph e ei ep (be ▸ sm)
  let t:Shape:={ownShape f with J:=1}
  have c1:RowCaps f t:=by
    intro v y hy
    obtain ⟨hb,hj,hu⟩:=own_caps f v y hy
    exact ⟨hb,hj.trans (show (ownShape f).J≤1 by omega),hu⟩
  have ed:C e ∣ P:=eq.symm ▸ dvd
  have hx:=comp e ei ep ed ed he g u clr

  have ct:=K1_14_3R.chainCutter_caps_of_dvd ir.ne_zero c1 (by exact le_rfl) (dvd_of_eq eq) clr
  rw [eq] at hpair
  exact ⟨bd,_,ct,hx,hpair.no_common f ir (dvd_refl _)⟩

theorem once (act:Active I) (du:dual I) (ir:Irreducible f) (us:UsesSeed f)
    (z:f.natDegree=0) (small:(ownShape f).U<K1.p) (onf:toJet f∈I)
    {a:ℕ} (h:orderOn I f a) : a ≤ 1 := by
  letI := act.prime
  by_contra! stronger
  let e:=f.coeff 0
  have eq:(C e:Jet)=f:=(eq_C_of_natDegree_eq_zero z).symm
  have ei:Irreducible e:=by
    have hc:Irreducible (C e:Jet):=eq.symm ▸ ir
    refine ⟨fun hh=>hc.not_isUnit (hh.map C),?_⟩
    intro x y he
    exact (hc.isUnit_or_isUnit (show C e=C x*C y by rw [he,map_mul])).imp isUnit_C.mp isUnit_C.mp
  have he:ordinaryIncl e ∈ I := by rw [K1_14_2_2_4_3.ordinaryIncl_apply,eq];exact onf
  have hmem:e∈I.comap ordinaryIncl:=he
  have hn:I.comap ordinaryIncl ≠ ⊥:=fun hz=>ei.ne_zero (by simpa [hz] using hmem)
  obtain ⟨g,gi,gp,hg⟩:=ordinary_contraction act hn
  rw [hg,Ideal.mem_span_singleton] at hmem
  have hd:e∣g:=(gi.associated_of_dvd ei hmem).dvd'
  have all (i:Fin 2) (n:ℕ) (le:n ≤ 1) : f ∣ seedHasse i n f:=by
    let H:=seedHasse i n f
    have low:RowCaps H (ownShape f):=P1_7_4_1_2.proof _ _ (own_caps f) i n
    have deg:H.natDegree=0:=Nat.eq_zero_of_le_zero
      (((caps_iff H _).mp low 1).trans (show (ownShape f).J≤0 from z.le))
    have co:(C (H.coeff 0):Jet)=H:=(eq_C_of_natDegree_eq_zero deg).symm
    have mh:toJet H∈I:=by
      rcases Nat.eq_zero_or_pos n with hz|pos
      · subst n
        have h0:toJet f=toJet (seedHasse i 0 f):=by
          simpa using K1_14_2_6_2.seed_iter i 0 f
        exact h0 ▸ onf
      · obtain rfl:n=1:=by omega
        exact Aux88.shift88 du f a h stronger i
    have ml:H.coeff 0∈I.comap ordinaryIncl:=by
      change ordinaryIncl _∈I
      rw [K1_14_2_2_4_3.ordinaryIncl_apply,co]
      exact mh
    rw [hg,Ideal.mem_span_singleton] at ml
    have he:=(map_dvd (C:Equation→+*Jet) (hd.trans ml))
    rw [eq,co] at he
    exact he
  have d:=hasse_power ir us ir.ne_zero (own_caps f) small all
  rw [pow_succ',pow_one] at d
  have hd:f*f ∣ f*1:=by simpa using d
  exact ir.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left ir.ne_zero).mp hd))

end Gate88
end
end Band78A1.Early80
