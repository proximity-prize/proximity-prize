import ProximityPrize.SubmissionLower.Holds88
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


namespace Gate88
open Research6969.PhysicalWindow (Request agreement Cover)
open Koala6978.Band78A1.Banks
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open P1_7_4_1 (ownShape)
open Lower6960.HelperSource (WidthGuard cutoffCount)

private theorem aux132 {b:P1_7.Bank} {r a j u x y:ℕ} {ends:List ℕ}
    (xy : x ≤ y) (yu:y≤b.shape.U)
    (cert:Cover (Oct86.Check (ask b r a j u) x y) 2703 2401 ends)
    (good:P3_7_1.BankOK b) (jb:b.shape.J < 131071 - 2703)
    (su:b.shape.U<K1.p) (rb:2*r≤b.shape.B) (fit:WidthGuard b 179497 2401 r)
    (jp:0<j)
    {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G)
    (jj:a≤jetDegree G ∧ j≤G.natDegree ∧ u≤seedDegree G) :
    Supply b r Crt word G := by
  obtain ⟨ja,jb',td⟩:=jj
  have sl:=jp.trans_le jb'
  obtain ⟨M⟩:=HelperPhysicalModel.exists_model Crt ir sl
  have w:=HelperWeightCap.weight_lower M ir.ne_zero (131071-h) (by omega)
  have bound : G.natDegree ≤ jetDegree G := by
    have coef : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr ir.ne_zero)
    have v := (K1_14_2_2_2_1.jetDegree_le G _).1 le_rfl _ _ coef
    omega
  have cost : 128367*a ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw:=by
    have ge:=Nat.mul_le_mul_right (jetDegree G) (by omega:128368≤131071-h)
    omega
  exact Oct86.avoiding (ask b r a j u) x y 2401 2703 ends xy yu cert good jb su rb fit
    jp lo hi (by omega) (by omega) Crt word M ir sl us ja jb' cost td

abbrev step132 : P1_7.Bank := ⟨⟨1987,2760,618,280000⟩,241535605538816,1636932018006⟩
theorem good132 : P3_7_1.BankOK step132 :=
  bank_ok_fast 1987 2760 618 280000 241535605538816 1636932018006 (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem cert132_0 : Cover (Oct86.Check (ask step132 34 7 1 1) 197990 197990)
      2703 2401 [2411, 2455, 2632, 2703] := Oct86.cover (by decide +kernel)
private theorem cert132_1 : Cover (Oct86.Check (ask step132 50 8 1 1) 197990 197990)
      2703 2401 [2405, 2425, 2505, 2703] := Oct86.cover (by decide +kernel)
private theorem cert132_2 : Cover (Oct86.Check (ask step132 90 12 1 1) 197990 197990)
      2703 2401 [2408, 2440, 2568, 2703] := Oct86.cover (by decide +kernel)
private theorem cert132_3 : Cover (Oct86.Check (ask step132 99 24 1 1) 197990 197990)
      2703 2401 [2703] := Oct86.cover (by decide +kernel)
private theorem cert132_4 : Cover (Oct86.Check (ask step132 43 3 2 1) 197990 197990)
      2703 2401 [2406, 2430, 2526, 2703] := Oct86.cover (by decide +kernel)
private theorem cert132_5 : Cover (Oct86.Check (ask step132 69 7 2 1) 197990 197990)
      2703 2401 [2406, 2430, 2526, 2703] := Oct86.cover (by decide +kernel)
private theorem cert132_6 : Cover (Oct86.Check (ask step132 99 15 2 1) 197990 197990)
      2703 2401 [2605, 2703] := Oct86.cover (by decide +kernel)
private theorem cert132_7 : Cover (Oct86.Check (ask step132 86 3 3 1) 197990 197990)
      2703 2401 [2404, 2420, 2484, 2703] := Oct86.cover (by decide +kernel)
private theorem cert132_8 : Cover (Oct86.Check (ask step132 99 16 3 1) 197990 197990)
      2703 2401 [2703] := Oct86.cover (by decide +kernel)
private theorem cert132_9 : Cover (Oct86.Check (ask step132 99 4 4 1) 197990 197990)
      2703 2401 [2561, 2703] := Oct86.cover (by decide +kernel)
theorem supply132 {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:81*185 < jetDegree G*1565+G.natDegree*5556) :
    ∃ r : ℕ, r ≤ 99 ∧ WidthGuard step132 179497 2401 r ∧ Supply step132 r Crt word G ∧
       (r=99 ∨ jetDegree G*618+G.natDegree*2142 ≤ (r+1)*185) := by
  have bound : G.natDegree ≤ jetDegree G := by
    have coef : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr ir.ne_zero)
    have v := (K1_14_2_2_2_1.jetDegree_le G _).1 le_rfl _ _ coef
    omega
  have seed : 1 ≤ seedDegree G := by
    obtain ⟨j,i,u⟩:=us
    have v := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have pick : (7≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (34+1)*185 ∨ 34=99)) ∨
      (8≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (50+1)*185 ∨ 50=99)) ∨
      (12≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (90+1)*185 ∨ 90=99)) ∨
      (24≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (99+1)*185 ∨ 99=99)) ∨
      (3≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (43+1)*185 ∨ 43=99)) ∨
      (7≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (69+1)*185 ∨ 69=99)) ∨
      (15≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (99+1)*185 ∨ 99=99)) ∨
      (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (86+1)*185 ∨ 86=99)) ∨
      (16≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (99+1)*185 ∨ 99=99)) ∨
      (4≤jetDegree G ∧ 4≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*618+G.natDegree*2142 ≤ (99+1)*185 ∨ 99=99)) := by omega
  rcases pick with p|p|p|p|p|p|p|p|p|p
  · have w : WidthGuard step132 179497 2401 34 := by unfold WidthGuard; decide +kernel
    exact ⟨34,by decide,w,aux132 (by decide) (by decide) cert132_0 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step132 179497 2401 50 := by unfold WidthGuard; decide +kernel
    exact ⟨50,by decide,w,aux132 (by decide) (by decide) cert132_1 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step132 179497 2401 90 := by unfold WidthGuard; decide +kernel
    exact ⟨90,by decide,w,aux132 (by decide) (by decide) cert132_2 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step132 179497 2401 99 := by unfold WidthGuard; decide +kernel
    exact ⟨99,by decide,w,aux132 (by decide) (by decide) cert132_3 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step132 179497 2401 43 := by unfold WidthGuard; decide +kernel
    exact ⟨43,by decide,w,aux132 (by decide) (by decide) cert132_4 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step132 179497 2401 69 := by unfold WidthGuard; decide +kernel
    exact ⟨69,by decide,w,aux132 (by decide) (by decide) cert132_5 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step132 179497 2401 99 := by unfold WidthGuard; decide +kernel
    exact ⟨99,by decide,w,aux132 (by decide) (by decide) cert132_6 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step132 179497 2401 86 := by unfold WidthGuard; decide +kernel
    exact ⟨86,by decide,w,aux132 (by decide) (by decide) cert132_7 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step132 179497 2401 99 := by unfold WidthGuard; decide +kernel
    exact ⟨99,by decide,w,aux132 (by decide) (by decide) cert132_8 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step132 179497 2401 99 := by unfold WidthGuard; decide +kernel
    exact ⟨99,by decide,w,aux132 (by decide) (by decide) cert132_9 good132 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
end Gate88
end
end Band78A1.Early80
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 480000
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

set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency true

private theorem hold132 (ctx:Context M F D) (ini:Initial R)
    (i:Fin 25) (sel:Layer89.boost i) (ok:0 < i.val) (v:helperIdx i=4)
    (scale:reserve i+1 = copies i*81)
    (N:ℕ) (n185:185≤N)
    (fit:pairCap (freeShape i) step132.shape 0 ≤ (reserve i+1)*100*N)
    (sf:(freeShape i).B ≤ (reserve i+1)*N)
    (mem:I∈ini.live i.val) :
    sectionDegree I 0 ≤ N ∨ Cut88 R I step132.shape:=by
  by_cases cut:Cut88 R I step132.shape
  · exact Or.inr cut
  left
  rw [Initial.live,ite_eq_left i.isLt] at mem
  obtain ⟨act,du,_,clean⟩:=ini.kept_geom mem
  have pass:=(mem_filter.mp mem).2 i ok le_rfl
  have sm:(freeShape i).B<K1.p:=(free_ode_guard i).small
  have h2:reserve i+1<K1.p:=reserve_small i
  have comp:chainCompatible (free R i) (free R i) I:=(pass.2.2 ⟨sel,Or.inl (by rw [v];decide)⟩).2.1
  have auxstep := Aux88.multi105 (b:=step132.shape) (I:=I) (P:=(R.slot (helperIdx i)).out.free i) (s:=freeShape i)
    (Q:=(R.slot (helperIdx i)).out.helper^copies i) (t:=prof.movingShape i) act du 
  have aux1:=auxstep ((R.slot (helperIdx i)).out.free_ne i)
    (pow_ne_zero (copies i) (R.slot (helperIdx i)).out.helper_ne)
  have aux2:=aux1 ((R.slot (helperIdx i)).out.free_caps i)
  have aux22:=aux2 ((R.slot (helperIdx i)).out.moving_caps i)
  have aux23:=aux22 (R.fixedFree i)
  have aux24:=aux23 (clean.1 i).1
  have aux3:=aux24 ((R.slot (helperIdx i)).out.no_moving i) comp (reserve i+1) 100 N (Nat.succ_pos (reserve i)) h2
  have aux4:=aux3 (by decide) (by decide) pass.1.1 pass.1.2.1 sm (free_seed_small i) (free_ode_guard i).jb
  refine aux4 (R.valid.moving_ode_guard i).jb (by decide) fit sf (by decide) (free_ode_guard i).jpos ?_
  intro f ir _ us pos big
  have huge : 81*185 < K1_14_2_2_2_1.jetDegree f*1565 + f.natDegree*5556 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 81 n185) ?_
    change (reserve i+1)*N < K1_14_2_2_2_1.jetDegree f * (copies i*(prof.helperShape (helperIdx i)).J) +
      copies i * (prof.helperShape (helperIdx i)).B * f.natDegree -
      f.natDegree * (copies i * (prof.helperShape (helperIdx i)).J) at big
    rw [v,R.valid.aux_fit.1,R.valid.aux_fit.2,scale] at big
    by_contra! no
    have ub:=Nat.mul_le_mul_left (copies i) no
    rw [←mul_assoc] at ub
    apply big.not_ge
    refine le_trans ?_ ub
    apply Nat.sub_le_iff_le_add.mpr
    exact le_of_eq (by ring)
  obtain ⟨r,rr,width,avoid,cap⟩:=supply132 ctx.lo ctx.hi Crt (word M) ir us pos huge
  obtain ⟨Q,nd,hb,ho⟩:=Cut88.power width (by change 2*r ≤ 2760;omega)
    ctx cut act du (rr.trans_lt (by decide)) avoid
  refine ⟨r+1,Q,Nat.succ_pos _,nd,hb,ho,?_⟩
  rcases cap with rfl | cap
  · exact Or.inl rfl
  · right
    refine le_trans ?_ (Nat.mul_le_mul_left (r+1) n185)
    change K1_14_2_2_2_1.jetDegree f*618+2760*f.natDegree-f.natDegree*618 ≤ _
    omega

theorem holds132 (ctx:Context M F D) (ini:Initial R) {i:ℕ} (yes:late prof i = true)
    (m:I∈ini.live i) :
    sectionDegree I 0 ≤ 185 ∨ Cut88 R I step132.shape:=by
  have seq:i=23∨i=24:=by simpa [late] using yes
  rcases seq with rfl|rfl
  · exact hold132 ctx ini 23 (by decide) (by decide) (by decide) (by decide) 185
      (by decide) (by decide +kernel) (by decide +kernel) m
  · exact hold132 ctx ini 24 (by decide) (by decide) (by decide) (by decide) 185
      (by decide) (by decide +kernel) (by decide +kernel) m
end Gate88
end
end Band78A1.Early80
