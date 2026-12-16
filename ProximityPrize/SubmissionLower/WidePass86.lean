import ProximityPrize.SubmissionLower.WidePrep86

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

def Rows.Extra {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (P H : Jet) (s:Shape) (n:ℕ) (J : Ideal Ambient) : Prop :=
  orderOn J H (n+1) ∧ chainCompatible P P J ∧ Layer89.Dir.Reserve Crt (word M) s J

theorem Rows.extra_cut {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {P H:Jet} {s t:Shape} {n:ℕ}
    (cp:RowCaps P s) (ch:RowCaps H t) (np:P≠0) (slope:1≤s.J)
    (width : 2*2619*t.J < t.m*179516) (bj:t.J<K1.p) (sm:n<K1.p)
    (hh:∀γ∈Γ,Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (n+1) H)
    {J : Ideal Ambient} (active:Active J) (dualJ:dual J) :
    R.Extra P H t n J ∨ ∃ C : Jet, (RowCaps C s ∨ RowCaps C t) ∧ toJet C ∉ J ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  by_cases hp : Native J (n+1) H
  · by_cases compat : chainCompatible P P J
    · by_cases res:Layer89.Dir.Reserve Crt (word M) t J
      · exact Or.inl ⟨HelperPrefix.dual_order_of_tests active dualJ H n sm
            (fun w hw=>hp w (Nat.lt_succ_of_le hw)), compat,res⟩
      · unfold Layer89.Dir.Reserve at res
        push Not at res
        obtain ⟨r,pos,bnd,Q,mem,bad⟩:=res
        obtain _|r:=r
        · omega
        have nq:¬Native J (r+1) Q:=fun q=>bad
          (HelperPrefix.dual_order_of_tests active dualJ Q r (by omega)
            (fun w hw=>q w (Nat.lt_succ_of_le hw)))
        have wt:Layer89.ceiling t (r+1) M.overhead.toNat - 1 + 2*M.overhead.toNat*r <
            t.m*179516:=by
          change t.m*179516-2*M.overhead.toNat*r-1+2*M.overhead.toNat*r<t.m*179516
          have base:= Nat.mul_le_mul (Nat.mul_le_mul_left 2 R.hi89) (show r≤t.J by omega)
          omega
        obtain ⟨C,c,out,zero⟩:=PrefixStage.failed_contact (evaluated_shape Crt (word M) mem) nq
        exact Or.inr ⟨C,Or.inr c,out,fun γ h _=>zero _ _
          (contact_at_mark F Crt R.noPole89 R.res89 mem wt γ (mem_filter.mp h).1)⟩
    · unfold chainCompatible at compat
      push Not at compat
      obtain ⟨f, _, _, divP, _, mem, g, a, clear, proper⟩ := compat
      refine Or.inr ⟨K1_14_3R.chainCutter g,
        Or.inl (K1_14_3R.chainCutter_caps_of_dvd np cp slope divP clear), proper, ?_⟩
      intro γ h on
      apply K1_14_3R.chainCutter_zero clear
      have hz := RingHom.mem_ker.mp (on mem)
      simpa only [K1_14_2.eval_toJet, jetAt, eval₂_C, coe_eval₂RingHom, K1_14.atMark] using hz
  · obtain ⟨C,c,out,zero⟩:=PrefixStage.failed_contact ch hp
    exact Or.inr ⟨C,Or.inr c,out,fun γ h _=>zero _ _ (hh γ (mem_filter.mp h).1)⟩

theorem rootCaps89 {H : Jet} {hs : Shape} (hn : H ≠ 0) {k : ℕ} (hk : 0 < k)
    (cap : RowCaps (H ^ k) (timesShape k hs)) : RowCaps H hs := by
  open K1_14_2_2_2_1 in
    obtain ⟨hb, hj, hu⟩ := (rowCaps_iff (H ^ k) (timesShape k hs)).mp cap
    apply (rowCaps_iff ..).mpr
    have b : jetDegree (H ^ k) = k * jetDegree H := P1_7_4_1.factorDegree_pow hn k 0
    have u : seedDegree (H ^ k) = k * seedDegree H := P1_7_4_1.factorDegree_pow hn k 2
    rw [b] at hb
    rw [u] at hu
    rw [natDegree_pow] at hj
    exact ⟨Nat.le_of_mul_le_mul_left hb hk, Nat.le_of_mul_le_mul_left hj hk,
      Nat.le_of_mul_le_mul_left hu hk⟩

theorem copiesPos89 (i : Fin 25) : 0 < copies i :=
  Nat.pos_of_ne_zero (fun h => by have := copies_fit i; rw [h, Nat.zero_mul] at this; omega)

def Rows.AuxPass {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (ax : Fin 2) (J : Ideal Ambient) : Prop :=
  orderOn J ((R.axis ax).full.free (.inr ax)) 243 ∧
  orderOn J ((R.axis ax).full.helper ^ 3) 243 ∧
  chainCompatible ((R.axis ax).full.free (.inr ax)) ((R.axis ax).full.helper ^ 3) J ∧
  R.Extra ((R.axis ax).full.free (.inr ax)) ((R.axis ax).full.helper) (Layer89.axisBank (prof.tr 4)).shape 80 J

def Rows.Passes {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 25) (J : Ideal Ambient) : Prop :=
  (orderOn J (((R.slot (helperIdx i)).out).free i) (reserve i + 1) ∧
  orderOn J (((R.slot (helperIdx i)).out).helper ^ copies i) (reserve i + 1) ∧
  chainCompatible (((R.slot (helperIdx i)).out).free i) (((R.slot (helperIdx i)).out).helper ^ copies i) J) ∧
  (i = 24 → ∀ ax, R.AuxPass ax J) ∧
  (prof.selected i → R.Extra ((R.slot (helperIdx i)).out.free i) (R.slot (helperIdx i)).out.helper
    (prof.helperShape (helperIdx i)) (helperReserve (helperIdx i)) J)

theorem axis_root_cut88 {J : Ideal Ambient} (active : Active J) (dualJ : dual J)
    {r n k : ℕ} (small : r < K1.p) (fit : r + 1 ≤ k * n)
    {P H : Jet} {s t : Shape}
    (cp : RowCaps P s) (ch : RowCaps H t) (np : P ≠ 0) (slope : 1 ≤ s.J) :
    (orderOn J P (r+1) ∧ orderOn J (H ^ k) (r+1) ∧ chainCompatible P (H ^ k) J) ∨
      ∃ C : Jet, (RowCaps C s ∨ RowCaps C t) ∧ toJet C ∉ J ∧
        ∀ z S, OnJet J z S →
          Native (RingHom.ker (jetMarkHom z S)) (r+1) P →
          Native (RingHom.ker (jetMarkHom z S)) n H → jetAt C z S = 0 := by
  classical
  by_cases p : Native J (r+1) P
  · by_cases q : Native J n H
    · have qk : Native J (r+1) (H ^ k) := DifferentialContact.native_power q fit
      by_cases compat : chainCompatible P (H ^ k) J
      · exact Or.inl ⟨HelperPrefix.dual_order_of_tests active dualJ P r small
            (fun w hw => p w (Nat.lt_succ_of_le hw)),
          HelperPrefix.dual_order_of_tests active dualJ (H ^ k) r small
            (fun w hw => qk w (Nat.lt_succ_of_le hw)), compat⟩
      · unfold chainCompatible at compat
        push Not at compat
        obtain ⟨f, _, _, divP, _, mem, g, a, clear, proper⟩ := compat
        refine Or.inr ⟨K1_14_3R.chainCutter g,
          Or.inl (K1_14_3R.chainCutter_caps_of_dvd np cp slope divP clear), proper, ?_⟩
        intro z S on _ _
        apply K1_14_3R.chainCutter_zero clear
        have hz := RingHom.mem_ker.mp (on mem)
        simpa only [K1_14_2.eval_toJet, jetAt, eval₂_C, coe_eval₂RingHom, K1_14.atMark] using hz
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
        rcases n with _ | m
        · exact absurd (fun w hw => absurd hw (Nat.not_lt_zero _)) q
        · exact ⟨m, rfl⟩
      obtain ⟨C, cap, out, zero⟩ := PrefixStage.failed_contact ch q
      exact Or.inr ⟨C, Or.inr cap, out, fun z S _ _ hq => zero z S hq⟩
  · obtain ⟨C, cap, out, zero⟩ := PrefixStage.failed_contact cp p
    exact Or.inr ⟨C, Or.inl cap, out, fun z S _ hp _ => zero z S hp⟩


theorem Rows.failingAxis88 {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (ax:Fin 2) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬ R.AuxPass ax J) :
    ∃ C : Jet, RowCaps C Profile.auxEnvelope ∧ toJet C ∉ J ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  let a:=R.axis ax
  rcases axis_root_cut88 active dualJ (by decide : 242 < K1.p)
      (by decide : 242+1 ≤ 3 * 81)
      (a.full.free_caps (.inr ax)) a.helper_cap
      (a.full.free_ne (.inr ax)) (by decide : 1 ≤ (930:ℕ))
      with passAx | ⟨C,cap,proper,zero⟩
  · have cap': RowCaps a.full.helper (Layer89.axisBank (prof.tr 4)).shape := by
      intro j i nz
      obtain ⟨b,s,u⟩ := a.helper_cap j i nz
      exact ⟨b,s,u.trans (Layer89.axisBank_lower _)⟩
    rcases R.extra_cut (a.full.free_caps (.inr ax)) cap'
      (a.full.free_ne (.inr ax)) (by decide : 1 ≤ (930:ℕ))
      (by change 2*2619*1255 < (4106:ℕ)*179516; decide) (by change 1255 < K1.p; decide) (by decide : 80 < K1.p)
      (fun γ h => a.contact γ h _ a.full.helper_mem) active dualJ with h|⟨C,c,pr,ze⟩
    · exact (fail ⟨passAx.1,passAx.2.1,passAx.2.2,h⟩).elim
    · refine ⟨C,?_,pr,ze⟩
      intro v y hy
      rcases c with cp|ch
      · obtain ⟨b,j,u⟩:=cp _ _ hy
        exact ⟨b.trans (by decide : (4209:ℕ) ≤ 5710),j.trans (by decide : (930:ℕ) ≤ 1255),u⟩
      · obtain ⟨b,j,u⟩:=ch _ _ hy
        exact ⟨b,j,u.trans (Layer89.axisBank_upper _)⟩
  · refine ⟨C,?_,proper,?_⟩
    · intro v y hy
      rcases cap with cp|ch
      · obtain ⟨b,j,u⟩:=cp _ _ hy
        exact ⟨b.trans (by decide : (4209:ℕ) ≤ 5710),j.trans (by decide : (930:ℕ) ≤ 1255),u⟩
      · obtain ⟨b,j,u⟩:=ch _ _ hy
        exact ⟨b,j,u.trans (by decide)⟩
    · intro γ hγ on
      exact zero _ _ on (R.auxContact ax γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
        (a.contact γ (mem_filter.mp hγ).1 _ a.full.helper_mem)

theorem Rows.rootCut89 {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 25) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬ R.Passes i J) :
    ∃ C : Jet, ((RowCaps C (freeShape i) ∨ RowCaps C (prof.helperShape (helperIdx i))) ∨ (i = 24 ∧ RowCaps C Profile.auxEnvelope)) ∧ toJet C ∉ J ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  rcases axis_root_cut88 active dualJ (Nat.lt_of_succ_lt (reserve_small i)) (copies_fit i)
    (((R.slot (helperIdx i)).out).free_caps i)
    (rootCaps89 ((R.slot (helperIdx i)).out).helper_ne (copiesPos89 i)
      (((R.slot (helperIdx i)).out).moving_caps i))
    (((R.slot (helperIdx i)).out).free_ne i)
    (free_ode_guard i).jpos with passes | ⟨C, cap, proper, zero⟩
  · have compl : (prof.selected i → R.Extra ((R.slot (helperIdx i)).out.free i) (R.slot (helperIdx i)).out.helper
        (prof.helperShape (helperIdx i)) (helperReserve (helperIdx i)) J) ∨
       ∃ C : Jet, (RowCaps C (freeShape i) ∨ RowCaps C (prof.helperShape (helperIdx i))) ∧ toJet C ∉ J ∧
        ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
      by_cases good:prof.selected i
      · have ht:=(R.key89 _ good.2).1
        have bw (j:Fin 5) (d:Fin 4) : 2*2619*(Layer89.deck j d).shape.J < (Layer89.deck j d).shape.m*179516 ∧
            (Layer89.deck j d).shape.J < K1.p ∧ helperReserve j < K1.p := by
          fin_cases j <;> fin_cases d <;> decide
        have bj:=bw (helperIdx i) (prof.tr (helperIdx i))
        rw [←ht] at bj
        let sl := R.slot (helperIdx i)
        exact (R.extra_cut (sl.out.free_caps i)
          (rootCaps89 sl.out.helper_ne (copiesPos89 i) (sl.out.moving_caps i))
          (sl.out.free_ne i) (free_ode_guard i).jpos bj.1 bj.2.1 bj.2.2
          (fun γ h => sl.contact γ h _ sl.out.helper_mem) active dualJ).imp_left fun a _ => a
      · exact Or.inl (fun h => (good h).elim)
    rcases compl with extra|⟨C,c,pr,ze⟩
    case inr => exact ⟨C,Or.inl c,pr,ze⟩
    by_cases hx : i = 24
    · subst i
      by_cases good : ∀ ax, R.AuxPass ax J
      · exact (fail ⟨passes, (fun _ => good),extra⟩).elim
      push Not at good
      obtain ⟨ax,hax⟩ := good
      obtain ⟨C,c,pr,ze⟩:=R.failingAxis88 ax active dualJ hax
      exact ⟨C,Or.inr ⟨rfl,c⟩,pr,ze⟩
    · exact (fail ⟨passes, (fun h => (hx h).elim),extra⟩).elim
  · refine ⟨C, Or.inl cap, proper, ?_⟩
    intro γ hγ on
    exact zero _ _ on (R.main_contact i γ hγ).1
      ((R.slot (helperIdx i)).contact γ (mem_filter.mp hγ).1 _ ((R.slot (helperIdx i)).out).helper_mem)

theorem Rows.failed_cut {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 25) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬ R.Passes i J) :
    ∃ C : Jet, ((RowCaps C (freeShape i) ∨ RowCaps C (prof.movingShape i)) ∨ (i = 24 ∧ RowCaps C Profile.auxEnvelope)) ∧ toJet C ∉ J ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  obtain ⟨C,c,pr,ze⟩:=R.rootCut89 i active dualJ fail
  refine ⟨C,?_,pr,ze⟩
  rcases c with (cp|ch)|ax
  · exact Or.inl (Or.inl cp)
  · refine Or.inl (Or.inr ?_)
    intro v y hy
    obtain ⟨b,j,u⟩:=ch _ _ hy
    exact ⟨b.trans (Nat.le_mul_of_pos_left _ (copiesPos89 i)),j.trans
      (Nat.le_mul_of_pos_left _ (copiesPos89 i)),u.trans (Nat.le_mul_of_pos_left _ (copiesPos89 i))⟩
  · exact Or.inr ax

private theorem intro_components (prof : Profile)
    (hmov0 : ODEGuard (prof.movingShape 0).B (prof.movingShape 0).J)
    {P Q : Jet} (hQ : Q ≠ 0) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q (prof.movingShape 0)) (later : Fin 25 → Jet)
    (rows : ∀ i, later i ≠ 0 ∧ RowCaps (later i) (freeShape i)) :
    ∀ (is : List (Fin 25)),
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
  (univ : Finset (Fin 25)).biUnion (fun i=>
    R.fixedMarksOf (R.fixedFree i).equation ∪ (if i = 24 then
      R.fixedMarksOf (R.fixedAux 0).equation ∪ R.fixedMarksOf (R.fixedAux 1).equation
     else R.fixedMarksOf (R.fixedMoving i).equation))

theorem Rows.mem_fixed_free {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 25)
    (root : fixedAt (R.fixedFree i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mark,root⟩)⟩

theorem Rows.mem_fixed_moving {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 25)
    (root : fixedAt (R.fixedMoving i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  by
  by_cases e : i = 24
  · subst i
    apply mem_biUnion.mpr
    refine ⟨23,mem_univ _,mem_union_right _ ?_⟩
    rw [if_neg (by decide : (23 : Fin 25) ≠ 24)]
    exact mem_filter.mpr ⟨mark,root⟩
  · refine mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ ?_⟩
    rw [if_neg e]
    exact mem_filter.mpr ⟨mark,root⟩

theorem Rows.mem_fixed_aux {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 2)
    (root : fixedAt (R.fixedAux i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks := by
  refine mem_biUnion.mpr ⟨24,mem_univ _,mem_union_right _ ?_⟩
  rw [if_pos rfl]
  fin_cases i
  · exact mem_union_left _ (mem_filter.mpr ⟨mark,root⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mark,root⟩)

def Rows.Clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) (J : Ideal Ambient) : Prop :=
  (∀ i, ¬ fixedOn (R.fixedFree i).equation J ∧ ¬ fixedOn (R.fixedMoving i).equation J) ∧
  (∀ ax, ¬ fixedOn (R.fixedAux ax).equation J)
theorem Rows.fixed_of_not_clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    {J : Ideal Ambient} {γ : K} (mark : γ∈R.marks) (on : OnMark R.family J γ)
    (bad : ¬R.Clean J) : γ∈R.fixedMarks := by
  by_contra absent
  apply bad
  refine ⟨?_, ?_⟩
  swap
  · intro ax h
    apply absent (R.mem_fixed_aux mark ax ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)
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
  ini.parents.filter (fun J=>∀ i : Fin 25,0 < i.val → i.val≤n → R.Passes i J)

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
  (ini.kept 24).filter (TerminalPass Crt (word M))

def Initial.live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := if n<25 then ini.kept n else ini.final

def Initial.lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := ini.live n \ ini.live (n+1)

theorem Initial.live_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    ini.live 0=ini.parents := by
  rw [Initial.live,ite_eq_left (by decide : 0<25),ini.kept_zero]

theorem Initial.next_sub {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<25) : ini.live (i+1)⊆ini.live i := by
  by_cases hn : i+1<25
  · simp only [Initial.live,ite_eq_left hi,ite_eq_left hn]
    exact ini.kept_anti (Nat.le_succ _)
  · have eq : i=24 := by omega
    subst i
    exact filter_subset _ _

theorem Initial.stage_mass {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (i : Fin 25) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4) :
    massQ (ini.kept n) k≤pairedCap (freeShape i) (prof.movingShape i) (reserve i) true k := by
  have s := free_ode_guard i
  have t := R.valid.moving_ode_guard i
  apply P1_7_4_2.proof (freeShape i) (prof.movingShape i) (reserve i) true (((R.slot (helperIdx i)).out).free i)
    (((R.slot (helperIdx i)).out).helper^copies i) (reserve_pos hi) (Nat.lt_of_succ_lt (reserve_small i)) s.small t.small
    (free_seed_small i) (R.valid.moving_seed_small i) s.jb t.jb (((R.slot (helperIdx i)).out).free_ne i)
    (pow_ne_zero _ ((R.slot (helperIdx i)).out).helper_ne) (((R.slot (helperIdx i)).out).free_caps i) (((R.slot (helperIdx i)).out).moving_caps i)
    (((R.slot (helperIdx i)).out).no_moving i) (R.fixedFree i) (R.fixedMoving i)
  · intro _ J mem
    exact (ini.kept_geom mem).2.1
  · intro J mem
    have geom := ini.kept_geom mem
    have pass := (mem_filter.mp mem).2 i hi step
    have clean := geom.2.2.2.1 i
    exact ⟨geom.1,pass.1.2.2,clean.1,clean.2,pass.1.1,pass.1.2.1⟩

theorem Initial.new_stage {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (i : Fin 25) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4)
    (u' v D' : ℕ) (ok : Weighted82.validRate (reserve i+1) k u' v D') :
    massQ (ini.kept n) k ≤ Weighted82.bound (freeShape i) (prof.movingShape i) k ((u':ℚ)/D') ((v:ℚ)/D') := by
  have s := free_ode_guard i
  have t := R.valid.moving_ode_guard i
  apply Weighted82.stageBound (freeShape i) (prof.movingShape i) (reserve i+1) k u' v D' ok s.jb t.jb (((R.slot (helperIdx i)).out).free i)
    (((R.slot (helperIdx i)).out).helper^copies i) s.small
    (free_seed_small i) (((R.slot (helperIdx i)).out).free_ne i)
    (pow_ne_zero _ ((R.slot (helperIdx i)).out).helper_ne) (((R.slot (helperIdx i)).out).free_caps i) (((R.slot (helperIdx i)).out).moving_caps i)
    (((R.slot (helperIdx i)).out).no_moving i) (R.fixedFree i) (R.fixedMoving i)
  · intro J mem
    exact (ini.kept_geom mem).2.1
  · intro J mem
    have geom := ini.kept_geom mem
    have pass := (mem_filter.mp mem).2 i hi step
    have clean := geom.2.2.2.1 i
    exact ⟨geom.1,pass.1.2.2,clean.1,clean.2,pass.1.1,pass.1.2.1⟩


end
end Koala6978.Band78A1.WideShrink

