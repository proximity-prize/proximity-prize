import ProximityPrize.SubmissionLower.Tip103
import ProximityPrize.SubmissionLower.Rise88
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 10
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
open K1_14_2_2_2_1 (jetDegree seedDegree)
open P1_7_4_1 (factorDegree_prod)
open Research6969.PhysicalWindow (Request agreement Cover)
open Koala6978.Band78A1.Banks

namespace Grip120

abbrev small : P1_7.Bank := ⟨⟨253,351,78,4788⟩,503341383680,434522864⟩
theorem good : P3_7_1.BankOK small :=
  bank_ok_fast 253 351 78 4788 503341383680 434522864
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem wide : WidthGuard small 179497 2401 0 := by unfold WidthGuard; decide +kernel

/-- A nonempty product of the different active factors still has a primitive
physical model, although the product need not itself be irreducible. -/
theorem models {h:ℕ} {D:PoleData h} (Crt:CRTLift D) {T:Finset Jet}
    (ne:T.Nonempty) (fa:∀f∈T, Irreducible f ∧ 0 < f.natDegree) :
    Nonempty (HelperPhysicalModel.Model Crt (∏f∈T, f)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact False.elim ((Finset.not_nonempty_empty) ne)
  | @insert a T ha ih =>
    obtain ⟨ir,p⟩:=fa a (mem_insert_self ..)
    obtain ⟨m⟩:=HelperPhysicalModel.exists_model Crt ir p
    rw [prod_insert ha]
    by_cases nn:T.Nonempty
    · obtain ⟨n⟩:=ih nn (fun f hf=>fa f (mem_insert_of_mem hf))
      exact ⟨m.mul n⟩
    rw [not_nonempty_iff_eq_empty.mp nn,prod_empty,mul_one]
    exact ⟨m⟩

theorem combined {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {P:Jet} {T:Finset Jet} (hT:IntroFactors P T)
    (pos:∀f∈T, 0<f.natDegree)
    (common:∀f∈T,∀ Q∈evaluated Crt word small.shape (cutoffCount small.shape 179497 h 0-1), f∣Q) :
    ∀j, factorMass T j ≤ ![15,3,163] j := by
  classical
  by_cases ne:T.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp [factorMass]
  let G:=∏ f∈T, f
  have nz:G≠0:=Finset.prod_ne_zero_iff.mpr fun f hf=>(hT.factors f hf).1.ne_zero
  have eq (j:Fin 3) : factorDegree G j = factorMass T j :=
    factorDegree_prod (f:=id) (fun f hf=>(hT.factors f hf).1.ne_zero) j
  obtain ⟨M⟩:=models Crt ne (fun f hf => ⟨(hT.factors f hf).1,pos f hf⟩)
  obtain ⟨f,hf⟩:=ne
  have sl:0<G.natDegree:=by
    change 0<factorDegree G 1
    rw [eq]
    exact (pos f hf).trans_le (single_le_sum (f:=fun g=>factorDegree g 1) (fun _ _=>Nat.zero_le _) hf)
  have seed : 1 ≤ seedDegree G := by
    change 1≤factorDegree G 2
    rw [eq]
    refine le_trans ?_ (single_le_sum (f:=fun g=>factorDegree g 2) (fun _ _=>Nat.zero_le _) hf)
    change 1≤seedDegree f
    obtain ⟨j,i,u⟩:=(hT.factors f hf).2.2.1
    have v := (K1_14_2_2_2_1.seedDegree_le f _).1 le_rfl j i
    omega
  have bound : G.natDegree ≤ jetDegree G := own_J_le_B nz
  have deny (a j t:ℕ) (jp:0<j) (ja:a≤jetDegree G) (js:j≤G.natDegree) (td:t≤seedDegree G)
      (ends:List ℕ)
      (cert:Cover (Oct86.Check (ask small 0 a j t) 3386 3386) 2703 2401 ends) : False := by
    have w:=HelperWeightCap.weight_lower (N:=G) M nz (131071-h) (by omega)
    have wd:128367*a≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw:=by
      have ge:=Nat.mul_le_mul_right (jetDegree G) (by omega:128368≤131071-h)
      omega
    obtain ⟨l,r,lh,hr,rl,ck⟩ := Research6969.PhysicalWindow.covered cert lo hi
    let row:=ask small 0 a j t
    have narrow : row.shape.J < 131071 - r := by change 78 < _;omega
    have margin := Oct86.positive row 3386 3386 (by omega:0<h) lh hr narrow jp ck
    have hw := Lower6960.HelperSource.width_at_height small 179497 2401 h 0 lo (by omega) (by decide) wide
    apply Oct86.contradiction row 3386 3386 (by decide) (by decide : 3386≤4788) (by omega) (by omega) Crt word M nz td ja js wd
      good.moment.2 ((Nat.zero_le _).trans_lt hw) hw.le good.nodes.le good.moment.1 margin
    intro i W hW Q hQ
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_isRelPrime
    · intro f hf g hg hne
      exact (hT.pairwise hf hg hne).pow_left.pow_right
    intro g hg
    exact RectangularHelperShift.common_power (by omega:0<h) hW Crt word small.shape
      _ (hT.factors g hg).1 (pos _ hg) (hT.factors _ hg).2.2.1 (by decide)
      (fun W hz=>common g hg W (KoalaRect.rectEvaluated_le Crt word _ _ _ hz)) Q hQ
  intro i
  rw [← eq]
  fin_cases i
  · change jetDegree G≤15
    by_contra! hbad
    exact deny 16 1 1 (by decide) hbad sl seed [2434, 2654, 2703] (Oct86.cover (by decide +kernel))
  · change G.natDegree≤3
    by_contra! hbad
    exact deny 4 4 1 (by decide) (hbad.trans_le bound) hbad seed [2402, 2415, 2498, 2703] (Oct86.cover (by decide +kernel))
  · change seedDegree G≤163
    by_contra! hbad
    exact deny 1 1 164 (by decide) (sl.trans_le bound) sl hbad [2402, 2415, 2498, 2703] (Oct86.cover (by decide +kernel))
theorem access {prof:Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D:PoleData M.overhead.toNat} {Crt:CRTLift D} (ctx:Context M F D)
    (R : Rows prof F Crt) : Access120 (Zmarks103 R) := by
  classical
  intro P U hU
  let V:=evaluated Crt (word M) small.shape (cutoffCount small.shape 179497 M.overhead.toNat 0-1)
  let T:=U.filter fun f=>0<f.natDegree ∧ ∀Q∈V, f∣Q
  have ts:T⊆U:=Finset.filter_subset _ _
  have hh : M.overhead.toNat ≤ 2703 := ctx.hi
  refine ⟨T,ts,combined ctx.lo hh Crt (word M) (hU.mono ts)
      (fun f hf =>(mem_filter.mp hf).2.1) (fun f hf =>(mem_filter.mp hf).2.2),?_⟩
  intro f hf
  by_cases hd : f.natDegree=0
  · exact Or.inl hd
  right
  have bad : ¬ ∀Q∈V,f∣Q := fun w => (mem_sdiff.mp hf).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hf).1, Nat.pos_of_ne_zero hd, w⟩)
  push Not at bad
  obtain ⟨Q,hQ,avoid⟩:=bad
  refine ⟨Q,avoid,evaluated_shape Crt (word M) hQ,?_⟩
  rintro z W ⟨γ,hγ,rfl,rfl⟩
  have lo := ctx.lo
  have w:=HelperSource.width_at_height small 179497 2401 M.overhead.toNat 0 lo (by omega) (by decide) wide
  apply zero_of_contact (r:=0)
  exact contact_at_mark R.family Crt ctx.noPole (fun δ hv => ctx.residues δ (mem_filter.mp hv).1)
    hQ (FreeSource.buffered_fit small 179497 _ 0 w) γ hγ

end Grip120

namespace Grip121

abbrev small : P1_7.Bank := ⟨⟨342,475,105,7053⟩,1233490542592,1442530578⟩
theorem good : P3_7_1.BankOK small :=
  bank_ok_fast 342 475 105 7053 1233490542592 1442530578
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem wide : WidthGuard small 179497 2401 0 := by unfold WidthGuard; decide +kernel

/-- A nonempty product of the different active factors still has a primitive
physical model, although the product need not itself be irreducible. -/
theorem models {h:ℕ} {D:PoleData h} (Crt:CRTLift D) {T:Finset Jet}
    (ne:T.Nonempty) (fa:∀f∈T, Irreducible f ∧ 0 < f.natDegree) :
    Nonempty (HelperPhysicalModel.Model Crt (∏f∈T, f)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact False.elim ((Finset.not_nonempty_empty) ne)
  | @insert a T ha ih =>
    obtain ⟨ir,p⟩:=fa a (mem_insert_self ..)
    obtain ⟨m⟩:=HelperPhysicalModel.exists_model Crt ir p
    rw [prod_insert ha]
    by_cases nn:T.Nonempty
    · obtain ⟨n⟩:=ih nn (fun f hf=>fa f (mem_insert_of_mem hf))
      exact ⟨m.mul n⟩
    rw [not_nonempty_iff_eq_empty.mp nn,prod_empty,mul_one]
    exact ⟨m⟩

theorem combined {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {P:Jet} {T:Finset Jet} (hT:IntroFactors P T)
    (pos:∀f∈T, 0<f.natDegree)
    (common:∀f∈T,∀ Q∈evaluated Crt word small.shape (cutoffCount small.shape 179497 h 0-1), f∣Q) :
    ∀j, factorMass T j ≤ ![11,2,128] j := by
  classical
  by_cases ne:T.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp [factorMass]
  let G:=∏ f∈T, f
  have nz:G≠0:=Finset.prod_ne_zero_iff.mpr fun f hf=>(hT.factors f hf).1.ne_zero
  have eq (j:Fin 3) : factorDegree G j = factorMass T j :=
    factorDegree_prod (f:=id) (fun f hf=>(hT.factors f hf).1.ne_zero) j
  obtain ⟨M⟩:=models Crt ne (fun f hf => ⟨(hT.factors f hf).1,pos f hf⟩)
  obtain ⟨f,hf⟩:=ne
  have sl:0<G.natDegree:=by
    change 0<factorDegree G 1
    rw [eq]
    exact (pos f hf).trans_le (single_le_sum (f:=fun g=>factorDegree g 1) (fun _ _=>Nat.zero_le _) hf)
  have seed : 1 ≤ seedDegree G := by
    change 1≤factorDegree G 2
    rw [eq]
    refine le_trans ?_ (single_le_sum (f:=fun g=>factorDegree g 2) (fun _ _=>Nat.zero_le _) hf)
    change 1≤seedDegree f
    obtain ⟨j,i,u⟩:=(hT.factors f hf).2.2.1
    have v := (K1_14_2_2_2_1.seedDegree_le f _).1 le_rfl j i
    omega
  have bound : G.natDegree ≤ jetDegree G := own_J_le_B nz
  have deny (a j t:ℕ) (jp:0<j) (ja:a≤jetDegree G) (js:j≤G.natDegree) (td:t≤seedDegree G)
      (ends:List ℕ)
      (cert:Cover (Oct86.Check (ask small 0 a j t) 4987 4987) 2703 2401 ends) : False := by
    have w:=HelperWeightCap.weight_lower (N:=G) M nz (131071-h) (by omega)
    have wd:128367*a≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw:=by
      have ge:=Nat.mul_le_mul_right (jetDegree G) (by omega:128368≤131071-h)
      omega
    obtain ⟨l,r,lh,hr,rl,ck⟩ := Research6969.PhysicalWindow.covered cert lo hi
    let row:=ask small 0 a j t
    have narrow : row.shape.J < 131071 - r := by change 105 < _;omega
    have margin := Oct86.positive row 4987 4987 (by omega:0<h) lh hr narrow jp ck
    have hw := Lower6960.HelperSource.width_at_height small 179497 2401 h 0 lo (by omega) (by decide) wide
    apply Oct86.contradiction row 4987 4987 (by decide) (by decide : 4987≤7053) (by omega) (by omega) Crt word M nz td ja js wd
      good.moment.2 ((Nat.zero_le _).trans_lt hw) hw.le good.nodes.le good.moment.1 margin
    intro i W hW Q hQ
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_isRelPrime
    · intro f hf g hg hne
      exact (hT.pairwise hf hg hne).pow_left.pow_right
    intro g hg
    exact RectangularHelperShift.common_power (by omega:0<h) hW Crt word small.shape
      _ (hT.factors g hg).1 (pos _ hg) (hT.factors _ hg).2.2.1 (by decide)
      (fun W hz=>common g hg W (KoalaRect.rectEvaluated_le Crt word _ _ _ hz)) Q hQ
  intro i
  rw [← eq]
  fin_cases i
  · change jetDegree G≤11
    by_contra! hbad
    exact deny 12 1 1 (by decide) hbad sl seed [2465, 2703] (Oct86.cover (by decide +kernel))
  · change G.natDegree≤2
    by_contra! hbad
    exact deny 3 3 1 (by decide) (hbad.trans_le bound) hbad seed [2402, 2413, 2472, 2703] (Oct86.cover (by decide +kernel))
  · change seedDegree G≤128
    by_contra! hbad
    exact deny 1 1 129 (by decide) (sl.trans_le bound) sl hbad [2404, 2426, 2546, 2703] (Oct86.cover (by decide +kernel))
theorem access {prof:Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D:PoleData M.overhead.toNat} {Crt:CRTLift D} (ctx:Context M F D)
    (R : Rows prof F Crt) : Access121 (Zmarks103 R) := by
  classical
  intro P U hU
  let V:=evaluated Crt (word M) small.shape (cutoffCount small.shape 179497 M.overhead.toNat 0-1)
  let T:=U.filter fun f=>0<f.natDegree ∧ ∀Q∈V, f∣Q
  have ts:T⊆U:=Finset.filter_subset _ _
  have hh : M.overhead.toNat ≤ 2703 := ctx.hi
  refine ⟨T,ts,combined ctx.lo hh Crt (word M) (hU.mono ts)
      (fun f hf =>(mem_filter.mp hf).2.1) (fun f hf =>(mem_filter.mp hf).2.2),?_⟩
  intro f hf
  by_cases hd : f.natDegree=0
  · exact Or.inl hd
  right
  have bad : ¬ ∀Q∈V,f∣Q := fun w => (mem_sdiff.mp hf).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hf).1, Nat.pos_of_ne_zero hd, w⟩)
  push Not at bad
  obtain ⟨Q,hQ,avoid⟩:=bad
  refine ⟨Q,avoid,evaluated_shape Crt (word M) hQ,?_⟩
  rintro z W ⟨γ,hγ,rfl,rfl⟩
  have lo := ctx.lo
  have w:=HelperSource.width_at_height small 179497 2401 M.overhead.toNat 0 lo (by omega) (by decide) wide
  apply zero_of_contact (r:=0)
  exact contact_at_mark R.family Crt ctx.noPole (fun δ hv => ctx.residues δ (mem_filter.mp hv).1)
    hQ (FreeSource.buffered_fit small 179497 _ 0 w) γ hγ

end Grip121

namespace Grip103
theorem access {prof:Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D:PoleData M.overhead.toNat} {Crt:CRTLift D} (ctx:Context M F D)
    (R : Rows prof F Crt) : Access103 (Zmarks103 R) :=
  ⟨Grip120.access ctx R,Grip121.access ctx R⟩

end Grip103
end
end Band78A1.Early80
