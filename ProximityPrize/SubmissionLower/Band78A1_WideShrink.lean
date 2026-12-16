import ProximityPrize.SubmissionLower.JetClean88
import ProximityPrize.SubmissionLower.WidePass86

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideShrink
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
open Koala6978.ShaveS2Core (squareBox axisRowMap AxisQuotient axisLength)
open Koala6978.ShaveS2Weighted (axisRowMap_deg0_of_rect axisRowMap_deg0_dvd axisRowMap_deg0_pow_half paired_stage_axis)

theorem aux_envelope {C : Jet} {s : Shape} (hB:5069≤s.B) (hJ:1114≤s.J)
    (hU:335910≤s.U) (h:RowCaps C Profile.auxEnvelope) : RowCaps C s :=
  fun j i hij => let h0 := h j i hij;
                  ⟨h0.1.trans hB,
                   h0.2.1.trans hJ,h0.2.2.trans hU⟩

theorem Initial.final_axis_bound {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (ax : Fin 2) :
    (∀ J ∈ ini.final, Module.Finite K1_14_2.SeedField (AxisQuotient ax J)) ∧
    ∑ J ∈ ini.final, axisLength ax J ≤ prof.widCap / 2 := by
  let a := R.axis ax
  have bound : (∀ J ∈ ini.final, Module.Finite K1_14_2.SeedField (AxisQuotient ax J)) ∧
      2 * ((∑ J ∈ ini.final, axisLength ax J : ℕ) : ℚ) ≤ prof.auxAxis := by
    refine Axis82.axisCap86 ax Profile.auxShape Profile.axisPower
      31500 (6 * prof.xLimit) 242
      (a.full.free (.inr ax)) (a.full.helper ^ 3)
      (by decide) (by decide) (by decide) (by decide)
      (a.full.free_ne (.inr ax)) (pow_ne_zero _ a.full.helper_ne)
      (a.full.free_caps (.inr ax)) (a.full.moving_caps (.inr ax))
      ?_ ?_ (a.full.no_moving (.inr ax)) (R.fixedAux ax) a.fixed
      ini.final ?_ ?_ 487 1 59049 (by decide +kernel)
    · apply a.free_ax.trans
      change (if ax = ax then 14924 else 320986) ≤ 31500 / 2
      simp
    · apply (Koala6978.ShaveS2Weighted.axisRowMap_deg0_pow a.helper_ax 3).trans
      omega
    · intro J mem; exact (ini.kept_geom (mem_filter.mp mem).1).2.1
    · intro J mem
      have h24 := (mem_filter.mp mem).1
      have geom := ini.kept_geom h24
      have pass := ((mem_filter.mp h24).2 24 (by decide) (by decide)).2.1 rfl ax
      have clean := geom.2.2.2
      exact ⟨geom.1,pass.2.2.1,clean.2 ax,JetClean88.clean geom.2.1 (pow_ne_zero _ a.full.helper_ne) a.fixed,pass.1,pass.2.1⟩

  refine ⟨bound.1, ?_⟩
  have ex (I) (h:I∈ini.final):=
    ((mem_filter.mp (mem_filter.mp h).1).2 24 (by decide) (by decide)).2.1 rfl ax
  have key: Layer89.Key Crt (word M) 4 (prof.tr 4) a.full.exception:=by
    rw [show a.full.exception=(R.slot 4).out.exception from R.same89 ax]
    exact (R.key89 4 (by decide)).2
  have safe:=Layer89.lower_moving (a.full.no_moving (.inr ax)) (by decide : 0 < (3:ℕ))
  have data:Layer89.Dir.AxHolds ini.final (a.full.free (.inr ax)) Crt (word M)
      Layer89.axisBank ax (Layer89.side4 (prof.tr 4)) 81 (Layer89.target (prof.tr 4)) a.full.helper:=by
    refine ⟨Layer89.ready_axis R.lo89 R.hi89 key a.full.kind a.full.helper_mem safe ax,
      ?_,a.full.free_ne (.inr ax),?_,safe,fun I h=>(ex I h).2.2.2.1,fun I h=>(ex I h).2.2.2.2.2⟩
    · exact Layer89.makeStage (fun I h=>⟨(ini.kept_geom (mem_filter.mp h).1).1,
          (ini.kept_geom (mem_filter.mp h).1).2.1⟩) (by decide : (1114:ℕ) ≤ 5069) (a.full.free_ne (.inr ax))
          (a.full.free_caps (.inr ax)) (by decide : (4280:ℕ) < K1.p) (R.fixedAux ax)
          (fun I h=>(ini.kept_geom (mem_filter.mp h).1).2.2.2.2 ax)
          (fun I h=>(ex I h).2.2.2.2.1)
    · exact ⟨a.helper_ax,Koala6978.ShaveS2Weighted.axisRowMap_deg1_of_rowCaps ax (s:=Profile.axisShape) a.helper_cap⟩
  refine (Layer89.bound_axis data ?_ ?_ (fun I h=>(ex I h).1)).trans
    (Nat.div_le_div_right R.valid.aux_bound)
  · apply a.free_ax.trans
    change (if ax = ax then 14924 else 320986) ≤ 14924
    simp
  · exact ((K1_14_2_2_2_1.rowCaps_iff ..).mp (a.full.free_caps (.inr ax))).2.1


/-- Every failing parent has a marked cutter with the exact prof.stage envelope.
The terminal failure uses a row of the common full bank. -/
theorem Initial.marked_cutter {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i<25) (mem : J∈ini.lost i) :
    ∃ C : Jet,RowCaps C (prof.cutShape i) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  obtain ⟨prev,lost⟩ := mem_sdiff.mp mem
  rw [Initial.live,ite_eq_left hi] at prev
  by_cases hn : i+1<25
  · let j : Fin 25 := ⟨i+1,hn⟩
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
    rcases cap with cap | ⟨eq,haux⟩
    · exact envelope_caps (s:=prof.stage j) (free_ode_guard j).jb (R.valid.moving_ode_guard j).jb cap
    · change RowCaps C (HighCore82258_3.envelope (prof.stage j))
      rw [eq]
      apply aux_envelope _ _ _ haux
      · change 5069 ≤ max (3245 - 718) (3 * (prof.helperShape 4).B - 3 * (prof.helperShape 4).J) +
          max 718 (3 * (prof.helperShape 4).J)
        rw [R.valid.aux_fit.1,R.valid.aux_fit.2]; decide
      · change 1114 ≤ max 718 (3 * (prof.helperShape 4).J)
        rw [R.valid.aux_fit.2]; decide
      · exact le_max_left _ _
  · have eq : i=24 := by omega
    subst i
    have hf : ¬ TerminalPass Crt (word M) J := fun p =>
      lost (mem_filter.mpr ⟨prev,p⟩)
    obtain ⟨s,C,sm,inside,cap,proper⟩ := terminal_failure Crt (word M) hf
    refine ⟨C,cap,proper,?_⟩
    intro γ hγ _
    apply zero_of_contact (r:=0)
    exact contact_at_mark R.family Crt noPole
      (fun δ hd=>residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<179555)) (by decide : 0<1)) γ hγ

theorem Initial.cutCover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} (hi : i<25) :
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
    J∈ini.final ∨ ∃ i<25,J∈ini.lost i := by
  by_cases h : ∃ i<25,J∈ini.lost i
  · exact Or.inr h
  · have alive : ∀ n≤25,J∈ini.live n := by
      intro n hn
      induction n with
      | zero => exact ini.live_zero.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
    exact Or.inl (by simpa [Initial.live] using alive 25 le_rfl)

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


theorem Initial.boost89 {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (i:Fin 25) (hi:0 < i.val) (k:Fin 4) (sel:Layer89.boost i) :
    massQ (ini.kept i.val) k ≤ ↑((Layer89.fresh i (prof.tr (helperIdx i))).get k) := by
  let a := (R.slot (helperIdx i)).out
  let j := helperIdx i
  have act:=Layer89.boost_active sel
  have eq:prof.helperShape j=(Layer89.deck j (prof.tr j)).shape:=(R.key89 j act).1
  have avoid := Layer89.lower_moving (a.no_moving i) (copiesPos89 i)
  have ex (I) (h:I∈ini.kept i.val) := ((mem_filter.mp h).2 i hi le_rfl).2.2 sel
  have data:Layer89.Dir.Holds (ini.kept i.val) (a.free i) Crt (word M)
      (Layer89.deck j (prof.tr j)) (helperReserve j+1) (Layer89.target (prof.tr j)) a.helper:=by
    refine ⟨Layer89.ready_deck R.lo89 R.hi89 (R.key89 j act).2 a.kind a.helper_mem avoid,
      ?_,a.free_ne i,?_,avoid,fun I h=>(ex I h).1,?_⟩
    · refine Layer89.makeStage (fun I h=>⟨(ini.kept_geom h).1,(ini.kept_geom h).2.1⟩)
          ?_ (a.free_ne i) (a.free_caps i) (free_ode_guard i).small (R.fixedFree i)
          (fun I h=>((ini.kept_geom h).2.2.2.1 i).1) (fun I h=>(ex I h).2.1)
      have fit (jj:Fin 5) (d:Fin 4) : (Layer89.deck jj d).shape.J ≤ (Layer89.deck jj d).shape.B := by
        fin_cases jj <;>fin_cases d <;>decide
      exact fit .. 
    · rw [←eq]; exact rootCaps89 a.helper_ne (copiesPos89 i) (a.moving_caps i)
    · rw [←eq]; exact fun I h=>(ex I h).2.2
  exact (Nat.cast_le (α:=ℚ)).mpr (Layer89.boost_limit sel data (a.free_caps i)
    (fun I h=>((mem_filter.mp h).2 i hi le_rfl).1.1) k)

theorem Initial.cap_kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<25) (k : Fin 4) : massQ (ini.kept i) k≤prof.history i k := by
  induction i with
  | zero => rw [R.valid.history_zero]; exact ini.cap_initial _ _
  | succ i ih =>
    have hl : i<24 := by omega

    rcases R.valid.history_step_le ⟨i,hl⟩ k with hstep|⟨u',v,D',ok,bnd⟩|⟨sel,new⟩
    · exact (le_min ((massQ_mono (ini.kept_anti (Nat.le_succ i)) k).trans (ih (by omega)))
        (ini.stage_mass ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k)).trans hstep
    · exact (ini.new_stage ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k u' v D' ok).trans bnd
    · exact (ini.boost89 ⟨i+1,hi⟩ (Nat.succ_pos _) k sel).trans new

theorem Initial.cap_live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<25) (k : Fin 4) : massQ (ini.live i) k≤prof.history i k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_kept hi k

theorem Initial.live_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<25) (k : Fin 4) : massQ (ini.live i) k ≤ prof.initialMass k := by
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
  have combine {a b k n:ℕ} (h:2*k≤n) (x:a≤k) (y:b≤k) : a+b≤n := by omega
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Band.near.fixed_count R.family hi (free_ode_guard i) _ (R.fixedFree i).equation_caps
      (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2)
  · split
    · next eq =>
      subst i
      have guard : ODEGuard Profile.auxShape.B Profile.auxShape.J :=
        ⟨by decide,by decide,by decide,by decide +kernel⟩
      have c (ax : Fin 2) : (R.fixedMarksOf (R.fixedAux ax).equation).card ≤
          Band.near.fixedFee Profile.auxShape.B Profile.auxShape.J :=
        Band.near.fixed_count R.family hi guard _ (R.fixedAux ax).equation_caps
          (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2)
      apply (card_union_le _ _).trans
      exact combine R.valid.aux_fee (c 0) (c 1)
    · exact Band.near.fixed_count R.family hi (R.valid.moving_ode_guard i) _ (R.fixedMoving i).equation_caps
        (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2)

structure CutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) where
  cover : ℕ→CutCover
  cost : ∀ i<25,∀ fee,(cover i).cost fee ≤ dot (weight (prof.cutShape i) fee) (mass (ini.lost i))
  covers : ∀ i<25,∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) →
    γ∈(cover i).direct ∨ ∃ Q∈(cover i).curves,OnMark R.family Q γ

theorem Initial.cutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutBooks ini) := by
  have pick (i : ℕ) : ∃ C : CutCover,i<25 →
      (∀ fee,C.cost fee ≤ dot (weight (prof.cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    by_cases hi : i<25
    · obtain ⟨C,cap,cover⟩ := ini.cutCover noPole residues hi
      exact ⟨C,fun _=>⟨cap,cover⟩⟩
    · exact ⟨emptyCut,fun h=>(hi h).elim⟩
  choose C hC using pick
  exact ⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩

theorem CutBooks.costQ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) {i : ℕ} (hi : i<25) (fee : Fin 3) :
    ((C.cover i).cost fee : ℚ)≤dotQ (prof.cutWeight fee i) (massQ (ini.lost i)) := by
  have bound := (Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
  simpa only [Profile.cutWeight,dotQ,dot,massQ,Nat.cast_sum,Nat.cast_mul] using bound

theorem CutBooks.seed_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : (∑ i∈range 25,((C.cover i).cost 0 : ℚ))≤prof.seedLimit :=
  (sum_le_sum fun _ h=>C.costQ (mem_range.mp h) 0).trans
    (bill_bound 25 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.cap_live hi))

def CutBooks.pointMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K := (range 25).biUnion fun i=>(C.cover i).direct

theorem CutBooks.point_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : (C.pointMarks.card : ℚ) ≤ prof.pointLimit := by
  calc
    _ ≤ ∑ i∈range 25,((C.cover i).cost 2 : ℚ) := by
      exact_mod_cast (show C.pointMarks.card ≤ ∑ i∈range 25,(C.cover i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range 25,dotQ (prof.cutWeight 2 i) (massQ (ini.lost i)) :=
      sum_le_sum fun i h=>C.costQ (mem_range.mp h) 2
    _ ≤ _ := bill_bound 25 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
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
    {R : Rows prof F Crt} (ini : Initial R) {i : ℕ} (hi : i < 25) (k : Fin 4) :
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

def CutBooks.lossMarks {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  ini.rankMarks ∪ (range 25).biUnion (fun i => curveMarks R.family (C.cover i))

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


end

section FastCertHelpers
open _root_.Lower6960 _root_.Research6969 Research6966
open P1_7_4 (Mass dotQ)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)


private def checkCurveRangeNear (a h : ℕ) : ℕ → Bool
  | 0 => true
  | g + 1 =>
    let g1 := Nat.add g 1
    (Nat.ble 2130706434 (Nat.mul a g1) ||
      Nat.ble (Nat.mul (Nat.sub 2130706434 (Nat.mul a g1))
        (Nat.sub (Nat.mul 6433611381880254 g1) 3216782618481737))
        (Nat.mul (Nat.mul h 8243190495) 2130706434)) &&
    checkCurveRangeNear a h g

-- Adapted from RKursatV PR #811 (2e8a9191), using this proof's rate constants.
private def curveQ (a h g1 : ℕ) : Bool :=
  Nat.ble 2130706434 (Nat.mul a g1) ||
    Nat.ble (Nat.mul (Nat.sub 2130706434 (Nat.mul a g1))
      (Nat.sub (Nat.mul 6433611381880254 g1) 3216782618481737))
      (Nat.mul (Nat.mul h 8243190495) 2130706434)

private def curveVtx (a : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul 2130706434 6433611381880254) (Nat.mul a 3216782618481737))
    (Nat.mul (Nat.mul 2 a) 6433611381880254)

private def checkCurveFast (a h : ℕ) : Bool :=
  curveQ a h (max 1 (min (curveVtx a) 80)) && curveQ a h (max 1 (min (curveVtx a + 1) 80))

private def curveX (a : ℕ) (c : ℤ) : ℤ :=
  (2130706434 - (a : ℤ) * c) * (6433611381880254 * c - 3216782618481737)

private theorem curveQ_of_vertex (a h : ℕ) (ha : 0 < a)
    (h0 : curveQ a h (max 1 (min (curveVtx a) 80)) = true)
    (h1 : curveQ a h (max 1 (min (curveVtx a + 1) 80)) = true) :
    ∀ g : ℕ, 1 ≤ g → g ≤ 80 → curveQ a h g = true := by
  intro g hg1 hg80
  -- floor facts for the vertex
  set M : ℕ := 2130706434 * 6433611381880254 + a * 3216782618481737 with hMdef
  set N : ℕ := 2 * a * 6433611381880254 with hNdef
  have hN : 0 < N := by positivity
  have hv : curveVtx a = M / N := rfl
  obtain ⟨q, hq⟩ : ∃ q, curveVtx a = q := ⟨_, rfl⟩
  rw [hq] at h0 h1
  have hdm := Nat.div_add_mod M N
  have hmod := Nat.mod_lt M hN
  rw [← hv, hq] at hdm
  have hfl1 : N * q ≤ M := Nat.le.intro hdm
  have hfl2 : M < N * (q + 1) := by rw [mul_add, mul_one]; omega
  -- the integer quadratic
  let QX : ℤ → ℤ := curveX a
  have key : ∀ c d : ℤ, QX c - QX d = (c - d) *
      (2130706434 * 6433611381880254 + (a : ℤ) * 3216782618481737 - (a : ℤ) * 6433611381880254 * (c + d)) := by
    intro c d; simp only [QX, curveX]; ring
  have hM' : ((M : ℕ) : ℤ) = 2130706434 * 6433611381880254 + (a : ℤ) * 3216782618481737 := by
    simp [hMdef]
  have hN' : ((N : ℕ) : ℤ) = 2 * (a : ℤ) * 6433611381880254 := by simp [hNdef]
  have hfl1' : 2 * (a : ℤ) * 6433611381880254 * (q : ℤ) ≤
      2130706434 * 6433611381880254 + (a : ℤ) * 3216782618481737 := by
    rw [← hM', ← hN']; exact_mod_cast hfl1
  have hfl2' : 2130706434 * 6433611381880254 + (a : ℤ) * 3216782618481737 <
      2 * (a : ℤ) * 6433611381880254 * ((q : ℤ) + 1) := by
    rw [← hM', ← hN']; exact_mod_cast hfl2
  -- unpack curveQ at a point with a * c < C into the integer inequality
  have unpack : ∀ c : ℕ, 1 ≤ c → curveQ a h c = true →
      ¬ (2130706434 ≤ a * c) → QX c ≤ (h : ℤ) * 8243190495 * 2130706434 := by
    intro c hc hQ hlt
    simp only [curveQ, Bool.or_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq] at hQ
    rcases hQ with hQ | hQ
    · exact absurd hQ hlt
    · have hc1 : 3216782618481737 ≤ 6433611381880254 * c := by omega
      have hc2 : a * c ≤ 2130706434 := by omega
      have := (Int.ofNat_le.mpr hQ)
      push_cast [Nat.cast_sub hc1, Nat.cast_sub hc2] at this
      simpa [QX, curveX] using this
  have Xpos : ∀ c : ℕ, 1 ≤ c → ¬ (2130706434 ≤ a * c) → 0 < QX c := by
    intro c hc hlt
    have e1 : (0 : ℤ) < 2130706434 - (a : ℤ) * c := by
      have : a * c < 2130706434 := by omega
      have : ((a * c : ℕ) : ℤ) < 2130706434 := by exact_mod_cast this
      push_cast at this; linarith
    have e2 : (0 : ℤ) < 6433611381880254 * (c : ℤ) - 3216782618481737 := by
      have : (1 : ℤ) ≤ c := by exact_mod_cast hc
      linarith
    exact mul_pos e1 e2
  have Xnonpos : ∀ c : ℕ, 1 ≤ c → 2130706434 ≤ a * c → QX c ≤ 0 := by
    intro c hc hge
    have e1 : 2130706434 - (a : ℤ) * c ≤ 0 := by
      have : ((2130706434 : ℕ) : ℤ) ≤ ((a * c : ℕ) : ℤ) := by exact_mod_cast hge
      push_cast at this; linarith
    have e2 : (0 : ℤ) ≤ 6433611381880254 * (c : ℤ) - 3216782618481737 := by
      have : (1 : ℤ) ≤ c := by exact_mod_cast hc
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg e1 e2
  -- main
  by_cases hge : 2130706434 ≤ a * g
  · simp [curveQ, Nat.ble_eq, Nat.mul_eq, hge]
  have hXg := Xpos g hg1 hge
  -- the comparison point
  have hcmp : ∃ c : ℕ, 1 ≤ c ∧ curveQ a h c = true ∧ QX g ≤ QX c := by
    by_cases hle : g ≤ q
    · refine ⟨max 1 (min q 80), by omega, h0, ?_⟩
      have hc : max 1 (min q 80) = min q 80 := by omega
      rw [hc]
      have hk := key ((min q 80 : ℕ) : ℤ) (g : ℤ)
      have hgc : (g : ℤ) ≤ ((min q 80 : ℕ) : ℤ) := by exact_mod_cast (by omega : g ≤ min q 80)
      have hcq : ((min q 80 : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast (Nat.min_le_left q 80)
      have hgq : (g : ℤ) ≤ (q : ℤ) := by exact_mod_cast hle
      have ha' : (0 : ℤ) ≤ (a : ℤ) := by positivity
      have hf : 0 ≤ 2130706434 * 6433611381880254 + (a : ℤ) * 3216782618481737 -
          (a : ℤ) * 6433611381880254 * (((min q 80 : ℕ) : ℤ) + g) := by
        have : (a : ℤ) * 6433611381880254 * (((min q 80 : ℕ) : ℤ) + g) ≤
            (a : ℤ) * 6433611381880254 * (2 * (q : ℤ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        nlinarith
      have := mul_nonneg (sub_nonneg.mpr hgc) hf
      linarith
    · have hc : max 1 (min (q + 1) 80) = q + 1 := by omega
      refine ⟨q + 1, by omega, hc ▸ h1, ?_⟩
      have hk := key (((q + 1 : ℕ)) : ℤ) (g : ℤ)
      have hgc : (((q + 1 : ℕ)) : ℤ) ≤ (g : ℤ) := by exact_mod_cast (by omega : q + 1 ≤ g)
      have hf : 2130706434 * 6433611381880254 + (a : ℤ) * 3216782618481737 -
          (a : ℤ) * 6433611381880254 * ((((q + 1 : ℕ)) : ℤ) + g) < 0 := by
        have : (a : ℤ) * 6433611381880254 * (2 * ((q : ℤ) + 1)) ≤
            (a : ℤ) * 6433611381880254 * ((((q + 1 : ℕ)) : ℤ) + g) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); push_cast at hgc ⊢; linarith
        nlinarith
      have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hgc) hf.le
      linarith
  obtain ⟨c, hc1, hQc, hXc⟩ := hcmp
  by_cases hgec : 2130706434 ≤ a * c
  · have := Xnonpos c hc1 hgec; linarith
  · have hbound := unpack c hc1 hQc hgec
    have hb : QX g ≤ (h : ℤ) * 8243190495 * 2130706434 := le_trans hXc hbound
    have hc1' : 3216782618481737 ≤ 6433611381880254 * g := by omega
    have hc2' : a * g ≤ 2130706434 := by omega
    simp only [curveQ, Bool.or_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq]
    right
    have : (((2130706434 - a * g) * (6433611381880254 * g - 3216782618481737) : ℕ) : ℤ) ≤
        ((h * 8243190495 * 2130706434 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hc1', Nat.cast_sub hc2']
      simpa [QX, curveX] using hb
    exact_mod_cast this

private theorem checkCurveRangeNear_of_fast (a h : ℕ) (ha : 0 < a)
    (hf : checkCurveFast a h = true) : ∀ n, n ≤ 80 → checkCurveRangeNear a h n = true := by
  simp only [checkCurveFast, Bool.and_eq_true] at hf
  have hall := curveQ_of_vertex a h ha hf.1 hf.2
  intro n
  induction n with
  | zero => intro _; simp [checkCurveRangeNear]
  | succ m ih =>
    intro hm
    have hq := hall (m + 1) (by omega) hm
    simp only [checkCurveRangeNear, Bool.and_eq_true]
    exact ⟨hq, ih (by omega)⟩

def checkRateOKListNear : List ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | a :: as, h :: hs, n + 1 =>
    Nat.ble 2130706434 (Nat.mul 81 a) && checkCurveFast a h && checkRateOKListNear as hs n
  | _, _, _ + 1 => false

private theorem curveUnit_near_eq_nat (g : ℕ) (hg : 0 < g) :
    Band.near.curveUnit g =
      (((6433611381880254 * g - 3216782618481737 : ℕ) : ℚ) / (8243190495 : ℚ)) := by
  have h0 : Band.near.curveUnit 0 = -(3216782618481737 : ℚ) / 8243190495 := by decide +kernel
  have h1 : Band.near.curveUnit 1 = (3216828763398517 : ℚ) / 8243190495 := by decide +kernel
  have hlin : Band.near.curveUnit g =
      (g : ℚ) * (Band.near.curveUnit 1 - Band.near.curveUnit 0) + Band.near.curveUnit 0 := by
    change Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit g =
      (g : ℚ) * (Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 1 -
        Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 0) +
      Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit 0
    unfold Research6970.Height2313.Lower6960.Prefix6969Rates.curveUnit
    push_cast; ring
  have hsub : 3216782618481737 ≤ 6433611381880254 * g := by omega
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
          have hnat : (2130706434 - a * (m + 1)) * (6433611381880254 * (m + 1) - 3216782618481737) ≤
              h * 8243190495 * 2130706434 := by
            have := Nat.le_of_ble_eq_true hle_nat
            simpa [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using this
          have hq : ((2130706434 : ℚ) - (a : ℚ) * ((m + 1 : ℕ) : ℚ)) *
              (((6433611381880254 * (m + 1) - 3216782618481737 : ℕ) : ℚ)) ≤
              (h : ℚ) * (8243190495 : ℚ) * (2130706434 : ℚ) := by
            have hq0 : (((2130706434 - a * (m + 1)) * (6433611381880254 * (m + 1) - 3216782618481737) : ℕ) : ℚ) ≤
                ((h * 8243190495 * 2130706434 : ℕ) : ℚ) := by exact_mod_cast hnat
            rw [Nat.cast_mul, Nat.cast_sub hlt', Nat.cast_mul] at hq0
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using hq0
          have hmul : (1 - (a : ℚ) * ((m + 1 : ℕ) : ℚ) / (2130706434 : ℚ)) *
              (((6433611381880254 * (m + 1) - 3216782618481737 : ℕ) : ℚ) / (8243190495 : ℚ)) =
              ((2130706434 : ℚ) - (a : ℚ) * ((m + 1 : ℕ) : ℚ)) *
              (((6433611381880254 * (m + 1) - 3216782618481737 : ℕ) : ℚ)) / ((8243190495 : ℚ) * (2130706434 : ℚ)) := by
            ring
          rw [hmul, div_le_iff₀ (by norm_num : (0 : ℚ) < 8243190495 * 2130706434)]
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
          refine ⟨?_, Nat.cast_nonneg h, checkCurveRangeNear_sound a h 80
            (checkCurveRangeNear_of_fast a h (by
              have := Nat.le_of_ble_eq_true hchk.1.1
              simp only [Nat.mul_eq] at this; omega) hchk.1.2 80 le_rfl)⟩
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
    (hr : checkRateOKListNear prof.degreeRates prof.heightRates 25 = true)
    (hd : (List.range 25).all (fun i =>
      decide (min sLim (dot4 (prof.cutWeight 0 i) (prof.history i)) ≤ (prof.degreeRate i : ℚ))) = true) :
    ∀ i : Fin 25,
      Band.near.RateOK (prof.degreeRate i.val) (prof.heightRate i.val) ∧
      min prof.seedLimit (dotQ (prof.cutWeight 0 i.val) (prof.history i.val)) ≤ prof.degreeRate i.val := by
  intro i
  refine ⟨checkRateOKListNear_sound 25 prof.degreeRates prof.heightRates hr i.val i.isLt, ?_⟩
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

def checkHistStepK (prof : Profile) (i : ℕ) (hi : i + 1 < 25) (k : Fin 4) (w : Option (ℕ × ℕ × ℕ)) : Bool :=
  let j : Fin 25 := ⟨i + 1, hi⟩
  match w with
  | none => decide (prof.history i k ≤ prof.history (i + 1) k)

  | some (r,v,D) => if D=0 then decide (Layer89.boost j ∧ (↑((Layer89.fresh j (prof.tr (WideData.helperIdx j))).get k):ℚ)≤prof.history j.val k) else
    decide (Weighted82.validRate (WideData.reserve j+1) k r v D) &&
      decide (Weighted82.bound (WideData.freeShape j) (prof.movingShape j) k ((r:ℚ)/D) ((v:ℚ)/D) ≤ prof.history (i+1) k)

def checkHistSteps (prof : Profile) (wits : List (Option (ℕ × ℕ × ℕ))) : Bool :=
  (List.range 24).all fun i =>
    if hi : i + 1 < 25 then
      checkHistStepK prof i hi 0 (wits.getD (4 * i) none) &&
      checkHistStepK prof i hi 1 (wits.getD (4 * i + 1) none) &&
      checkHistStepK prof i hi 2 (wits.getD (4 * i + 2) none) &&
      checkHistStepK prof i hi 3 (wits.getD (4 * i + 3) none)
    else false

private theorem checkHistStepK_sound (prof : Profile) (i : ℕ) (hi : i + 1 < 25) (k : Fin 4) (w : Option (ℕ × ℕ × ℕ))
    (h : checkHistStepK prof i hi k w = true) :

    prof.Step82 i hi k := by
  cases w with
  | none =>
    simp only [checkHistStepK] at h
    exact Or.inl ((min_le_left _ _).trans (of_decide_eq_true h))
  | some x =>
    obtain ⟨r,v,D⟩ := x
    by_cases zero : D=0
    · simp only [checkHistStepK,zero,ite_true] at h
      have ok:=of_decide_eq_true h
      exact Or.inr (Or.inr ok)
    · simp only [checkHistStepK, ite_eq_right zero, Bool.and_eq_true] at h
      exact Or.inr (Or.inl ⟨r,v,D,of_decide_eq_true h.1,of_decide_eq_true h.2⟩)
theorem history_step_of_fast (prof : Profile) (wits : List (Option (ℕ × ℕ × ℕ)))
    (h : checkHistSteps prof wits = true) :
    ∀ (i : Fin 24) (k : Fin 4), prof.Step82 i.val (by have := i.isLt; omega) k := by
  intro i k
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have hlt : i.val + 1 < 25 := by have := i.isLt; omega
  simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at hi
  fin_cases k
  · exact checkHistStepK_sound prof i.val hlt 0 _ hi.1.1.1
  · exact checkHistStepK_sound prof i.val hlt 1 _ hi.1.1.2
  · exact checkHistStepK_sound prof i.val hlt 2 _ hi.1.2
  · exact checkHistStepK_sound prof i.val hlt 3 _ hi.2

end FastCertHelpers

end Koala6978.Band78A1.WideShrink

