import ProximityPrize.SubmissionLower.Lift88
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 18000000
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

def Supply (bank:P1_7.Bank) (r:ℕ) {h : ℕ} {D : PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (G:Jet) : Prop :=
  ∃ Q∈evaluated Crt word bank.shape (cutoffCount bank.shape 179516 h r - 1), ¬G∣Q

def ask (bank:P1_7.Bank) (r a j u:ℕ): Request :=
  ⟨bank, r, a, j, 128451*a, u⟩

private theorem answer {b:P1_7.Bank} {r a j u x y:ℕ} {ends:List ℕ}
    (xy : x ≤ y) (yu:y≤b.shape.U)
    (cert:Cover (Oct86.Check (ask b r a j u) x y) 2619 2394 ends)
    (good:P3_7_1.BankOK b) (jb:b.shape.J < 131071 - 2619)
    (su:b.shape.U<K1.p) (rb:2*r≤b.shape.B) (fit:WidthGuard b 179516 2394 r)
    (jp:0<j)
    {h:ℕ} (lo:2394≤h) (hi:h≤2619)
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
  have cost : 128451*a ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw:=by
    have ge:=Nat.mul_le_mul_right (jetDegree G) (by omega:128452≤131071-h)
    omega
  exact Oct86.avoiding (ask b r a j u) x y 2394 2619 ends xy yu cert good jb su rb fit
    jp lo hi (by omega) (by omega) Crt word M ir sl us ja jb' cost td

abbrev rankBank : P1_7.Bank := ⟨⟨258,358,81,5740⟩,540888268800,476553129⟩
theorem rankGood : P3_7_1.BankOK rankBank := bank_ok_fast 258 358 81 5740 540888268800 476553129 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem rankWide : WidthGuard rankBank 179516 2394 0 := by unfold WidthGuard; decide +kernel
private theorem rankCert0 : Cover (Oct86.Check (ask rankBank 0 1 1 149) 1377 5051) 2619 2394 [2506, 2619] := Oct86.cover (by decide +kernel)
private theorem rankCert1 : Cover (Oct86.Check (ask rankBank 0 13 1 1) 4059 4059) 2619 2394 [2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem rankCert2 : Cover (Oct86.Check (ask rankBank 0 4 4 1) 4059 4059) 2619 2394 [2619] := Oct86.cover (by decide +kernel)

theorem rankSupply {h:ℕ} (lo:2394≤h) (hi:h≤2619)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:83803 < pairCap (ownShape G) base88 1 ∨ 370803 < pairCap (ownShape G) base88 2) : Supply rankBank 0 Crt word G := by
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
  change 83803 < seedDegree G*167+14310*G.natDegree ∨ 370803 < seedDegree G*760+14310*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 149≤seedDegree G) ∨ (13≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (4≤jetDegree G ∧ 4≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) rankCert0 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert1 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert2 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p

abbrev dualBank : P1_7.Bank := ⟨⟨332,461,102,8260⟩,1129471803392,1281431427⟩
theorem dualGood : P3_7_1.BankOK dualBank := bank_ok_fast 332 461 102 8260 1129471803392 1281431427 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem dualWide0 : WidthGuard dualBank 179516 2394 0 := by unfold WidthGuard; decide +kernel
private theorem dual0Cert0 : Cover (Oct86.Check (ask dualBank 0 1 1 115) 1982 7268) 2619 2394 [2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual0Cert1 : Cover (Oct86.Check (ask dualBank 0 2 2 80) 5841 5841) 2619 2394 [2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual0Cert2 : Cover (Oct86.Check (ask dualBank 0 3 3 1) 5841 5841) 2619 2394 [2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual0Cert3 : Cover (Oct86.Check (ask dualBank 0 7 1 78) 5841 5841) 2619 2394 [2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual0Cert4 : Cover (Oct86.Check (ask dualBank 0 8 1 59) 5841 5841) 2619 2394 [2397, 2401, 2408, 2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual0Cert5 : Cover (Oct86.Check (ask dualBank 0 8 2 1) 5841 5841) 2619 2394 [2408, 2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual0Cert6 : Cover (Oct86.Check (ask dualBank 0 9 1 40) 5841 5841) 2619 2394 [2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual0Cert7 : Cover (Oct86.Check (ask dualBank 0 10 1 21) 5841 5841) 2619 2394 [2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual0Cert8 : Cover (Oct86.Check (ask dualBank 0 11 1 1) 5841 5841) 2619 2394 [2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual0Cert9 : Cover (Oct86.Check (ask dualBank 0 3 1 96) 1404 7268) 2619 2394 [2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)

theorem dualSupply0 {h:ℕ} (lo:2394≤h) (hi:h≤2619)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:2355 < pairCap (ownShape G) base88 0 ∨ 41813 < pairCap (ownShape G) base88 1 ∨ 158690 < pairCap (ownShape G) base88 2) : Supply dualBank 0 Crt word G := by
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
  change 2355 < jetDegree G*167+760*G.natDegree-G.natDegree*167 ∨ 41813 < seedDegree G*167+14310*G.natDegree ∨ 158690 < seedDegree G*760+14310*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 115≤seedDegree G) ∨ (2≤jetDegree G ∧ 2≤G.natDegree ∧ 80≤seedDegree G) ∨ (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) ∨ (7≤jetDegree G ∧ 1≤G.natDegree ∧ 78≤seedDegree G) ∨ (8≤jetDegree G ∧ 1≤G.natDegree ∧ 59≤seedDegree G) ∨ (8≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨ (9≤jetDegree G ∧ 1≤G.natDegree ∧ 40≤seedDegree G) ∨ (10≤jetDegree G ∧ 1≤G.natDegree ∧ 21≤seedDegree G) ∨ (11≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (3≤jetDegree G ∧ 1≤G.natDegree ∧ 96≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p|p|p|p|p
  · exact answer (by decide) (by decide) dual0Cert0 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual0Cert1 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual0Cert2 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual0Cert3 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual0Cert4 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual0Cert5 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual0Cert6 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual0Cert7 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual0Cert8 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual0Cert9 dualGood (by decide) (by decide) (by decide) dualWide0 (by decide) lo hi Crt word ir us p

theorem dualWide2 : WidthGuard dualBank 179516 2394 2 := by unfold WidthGuard; decide +kernel
private theorem dual2Cert0 : Cover (Oct86.Check (ask dualBank 2 1 1 130) 1982 7268) 2619 2394 [2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual2Cert1 : Cover (Oct86.Check (ask dualBank 2 12 1 1) 5841 5841) 2619 2394 [2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem dual2Cert2 : Cover (Oct86.Check (ask dualBank 2 3 3 1) 5841 5841) 2619 2394 [2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)

theorem dualSupply2 {h:ℕ} (lo:2394≤h) (hi:h≤2619)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:2355 < pairCap (ownShape G) dualBank.shape 0 ∨ 41813 < pairCap (ownShape G) dualBank.shape 1 ∨ 158690 < pairCap (ownShape G) dualBank.shape 2) : Supply dualBank 2 Crt word G := by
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
  change 2355 < jetDegree G*102+461*G.natDegree-G.natDegree*102 ∨ 41813 < seedDegree G*102+8260*G.natDegree ∨ 158690 < seedDegree G*461+8260*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 130≤seedDegree G) ∨ (12≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) dual2Cert0 dualGood (by decide) (by decide) (by decide) dualWide2 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual2Cert1 dualGood (by decide) (by decide) (by decide) dualWide2 (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dual2Cert2 dualGood (by decide) (by decide) (by decide) dualWide2 (by decide) lo hi Crt word ir us p

abbrev s22Bank : P1_7.Bank := ⟨⟨1012,1406,310,123244⟩,31616331415552,109242707427⟩
theorem s22Good : P3_7_1.BankOK s22Bank := bank_ok_fast 1012 1406 310 123244 31616331415552 109242707427 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem s22Wide : WidthGuard s22Bank 179516 2394 33 := by unfold WidthGuard; decide +kernel
private theorem s22Cert0 : Cover (Oct86.Check (ask s22Bank 33 4 3 1) 87147 87147) 2619 2394 [2619] := Oct86.cover (by decide +kernel)
private theorem s22Cert1 : Cover (Oct86.Check (ask s22Bank 33 7 2 1) 87147 87147) 2619 2394 [2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem s22Cert2 : Cover (Oct86.Check (ask s22Bank 33 11 1 1) 87147 87147) 2619 2394 [2506, 2619] := Oct86.cover (by decide +kernel)

theorem s22Supply {h:ℕ} (lo:2394≤h) (hi:h≤2619)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:81*216 < jetDegree G*1255+G.natDegree*4455) : Supply s22Bank 33 Crt word G := by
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
  change 81*216 < jetDegree G*1255+G.natDegree*4455 at big
  have pick : (4≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) ∨ (7≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨ (11≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) s22Cert0 s22Good (by decide) (by decide) (by decide) s22Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s22Cert1 s22Good (by decide) (by decide) (by decide) s22Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s22Cert2 s22Good (by decide) (by decide) (by decide) s22Wide (by decide) lo hi Crt word ir us p

abbrev s23Bank : P1_7.Bank := ⟨⟨1837,2553,564,254396⟩,189033788211200,1186202250429⟩
theorem s23Good : P3_7_1.BankOK s23Bank := bank_ok_fast 1837 2553 564 254396 189033788211200 1186202250429 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem s23Wide : WidthGuard s23Bank 179516 2394 69 := by unfold WidthGuard; decide +kernel
private theorem s23Cert0 : Cover (Oct86.Check (ask s23Bank 69 4 3 1) 179885 179885) 2619 2394 [2619] := Oct86.cover (by decide +kernel)
private theorem s23Cert1 : Cover (Oct86.Check (ask s23Bank 69 7 2 1) 179885 179885) 2619 2394 [2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem s23Cert2 : Cover (Oct86.Check (ask s23Bank 69 11 1 1) 179885 179885) 2619 2394 [2506, 2619] := Oct86.cover (by decide +kernel)

theorem s23Supply {h:ℕ} (lo:2394≤h) (hi:h≤2619)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:81*215 < jetDegree G*1255+G.natDegree*4455) : Supply s23Bank 69 Crt word G := by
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
  change 81*215 < jetDegree G*1255+G.natDegree*4455 at big
  have pick : (4≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) ∨ (7≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨ (11≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) s23Cert0 s23Good (by decide) (by decide) (by decide) s23Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s23Cert1 s23Good (by decide) (by decide) (by decide) s23Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s23Cert2 s23Good (by decide) (by decide) (by decide) s23Wide (by decide) lo hi Crt word ir us p

abbrev s24Bank : P1_7.Bank := ⟨⟨1819,2528,557,280968⟩,183168369426432,1138108380159⟩
theorem s24Good : P3_7_1.BankOK s24Bank := bank_ok_fast 1819 2528 557 280968 183168369426432 1138108380159 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem s24Wide : WidthGuard s24Bank 179516 2394 63 := by unfold WidthGuard; decide +kernel
private theorem s24Cert0 : Cover (Oct86.Check (ask s24Bank 63 3 3 1) 198675 198675) 2619 2394 [2619] := Oct86.cover (by decide +kernel)
private theorem s24Cert1 : Cover (Oct86.Check (ask s24Bank 63 6 2 1) 198675 198675) 2619 2394 [2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Oct86.cover (by decide +kernel)
private theorem s24Cert2 : Cover (Oct86.Check (ask s24Bank 63 10 1 1) 198675 198675) 2619 2394 [2506, 2619] := Oct86.cover (by decide +kernel)

theorem s24Supply {h:ℕ} (lo:2394≤h) (hi:h≤2619)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:81*200 < jetDegree G*1255+G.natDegree*4455) : Supply s24Bank 63 Crt word G := by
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
  change 81*200 < jetDegree G*1255+G.natDegree*4455 at big
  have pick : (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) ∨ (6≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨ (10≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) s24Cert0 s24Good (by decide) (by decide) (by decide) s24Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s24Cert1 s24Good (by decide) (by decide) (by decide) s24Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s24Cert2 s24Good (by decide) (by decide) (by decide) s24Wide (by decide) lo hi Crt word ir us p

end Gate88
end
end Band78A1.Early80
