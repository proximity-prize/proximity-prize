import ProximityPrize.SubmissionLower.LiftBig92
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


namespace GateBig92
open Research6969.PhysicalWindow (Request agreement Cover)
open Koala6978.Band78A1.Banks
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open P1_7_4_1 (ownShape)
open Lower6960.HelperSource (WidthGuard cutoffCount)

def Supply (bank:P1_7.Bank) (r:ℕ) {h : ℕ} {D : PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (G:Jet) : Prop :=
  ∃ Q∈evaluated Crt word bank.shape (cutoffCount bank.shape 179497 h r - 1), ¬G∣Q

def ask (bank:P1_7.Bank) (r a j u:ℕ): Request :=
  ⟨bank, r, a, j, 128367*a, u⟩

private theorem answer {b:P1_7.Bank} {r a j u x y:ℕ} {ends:List ℕ}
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

abbrev rankBank : P1_7.Bank := ⟨⟨252,350,78,4840⟩,498909577216,430562752⟩
theorem rankGood : P3_7_1.BankOK rankBank := bank_ok_fast 252 350 78 4840 498909577216 430562752 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem rankWide : WidthGuard rankBank 179497 2401 0 := by unfold WidthGuard; decide +kernel
private theorem rankCert0 : Cover (Oct86.Check (ask rankBank 0 1 1 226) 3422 3422) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert1 : Cover (Oct86.Check (ask rankBank 0 8 1 136) 3422 3422) 2703 2401 [2479, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert2 : Cover (Oct86.Check (ask rankBank 0 12 1 106) 3422 3422) 2703 2401 [2551, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert3 : Cover (Oct86.Check (ask rankBank 0 13 1 76) 3422 3422) 2703 2401 [2484, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert4 : Cover (Oct86.Check (ask rankBank 0 14 1 46) 3422 3422) 2703 2401 [2439, 2692, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert5 : Cover (Oct86.Check (ask rankBank 0 15 1 17) 3422 3422) 2703 2401 [2415, 2511, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert6 : Cover (Oct86.Check (ask rankBank 0 16 1 1) 3422 3422) 2703 2401 [2447, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert7 : Cover (Oct86.Check (ask rankBank 0 3 3 90) 3422 3422) 2703 2401 [2405, 2437, 2642, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert8 : Cover (Oct86.Check (ask rankBank 0 4 4 1) 3422 3422) 2703 2401 [2410, 2474, 2695, 2703] := Oct86.cover (by decide +kernel)

theorem rankSupply {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:88526 < pairCap (ownShape G) baseBig92 1 ∨ 376445 < pairCap (ownShape G) baseBig92 2) : Supply rankBank 0 Crt word G := by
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
  change 88526 < seedDegree G*178+24228*G.natDegree ∨ 376445 < seedDegree G*810+24228*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 226≤seedDegree G) ∨ (8≤jetDegree G ∧ 1≤G.natDegree ∧ 136≤seedDegree G) ∨ (12≤jetDegree G ∧ 1≤G.natDegree ∧ 106≤seedDegree G) ∨ (13≤jetDegree G ∧ 1≤G.natDegree ∧ 76≤seedDegree G) ∨ (14≤jetDegree G ∧ 1≤G.natDegree ∧ 46≤seedDegree G) ∨ (15≤jetDegree G ∧ 1≤G.natDegree ∧ 17≤seedDegree G) ∨ (16≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (3≤jetDegree G ∧ 3≤G.natDegree ∧ 90≤seedDegree G) ∨ (4≤jetDegree G ∧ 4≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p|p|p|p
  · exact answer (by decide) (by decide) rankCert0 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert1 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert2 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert3 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert4 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert5 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert6 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert7 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert8 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p

abbrev dualBank : P1_7.Bank := ⟨⟨379,526,118,8200⟩,1694207836160,2190246695⟩
theorem dualGood : P3_7_1.BankOK dualBank := bank_ok_fast 379 526 118 8200 1694207836160 2190246695 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem dualWide : WidthGuard dualBank 179497 2401 0 := by unfold WidthGuard; decide +kernel
private theorem dualCert0 : Cover (Oct86.Check (ask dualBank 0 1 1 103) 1739 6560) 2703 2401 [2441, 2658, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert1 : Cover (Oct86.Check (ask dualBank 0 8 1 73) 5798 5798) 2703 2401 [2509, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert2 : Cover (Oct86.Check (ask dualBank 0 9 1 43) 5798 5798) 2703 2401 [2432, 2600, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert3 : Cover (Oct86.Check (ask dualBank 0 10 1 14) 5798 5798) 2703 2401 [2402, 2412, 2464, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert4 : Cover (Oct86.Check (ask dualBank 0 11 1 1) 5798 5798) 2703 2401 [2477, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert5 : Cover (Oct86.Check (ask dualBank 0 2 2 79) 5798 5798) 2703 2401 [2404, 2424, 2528, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert6 : Cover (Oct86.Check (ask dualBank 0 9 2 1) 5798 5798) 2703 2401 [2466, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert7 : Cover (Oct86.Check (ask dualBank 0 3 3 1) 5798 5798) 2703 2401 [2527, 2695, 2703] := Oct86.cover (by decide +kernel)

theorem dualSupply {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:2688 < pairCap (ownShape G) baseBig92 0 ∨ 62340 < pairCap (ownShape G) baseBig92 1 ∨ 252810 < pairCap (ownShape G) baseBig92 2) : Supply dualBank 0 Crt word G := by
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
  change 2688 < jetDegree G*178+810*G.natDegree-G.natDegree*178 ∨ 62340 < seedDegree G*178+24228*G.natDegree ∨ 252810 < seedDegree G*810+24228*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 103≤seedDegree G) ∨ (8≤jetDegree G ∧ 1≤G.natDegree ∧ 73≤seedDegree G) ∨ (9≤jetDegree G ∧ 1≤G.natDegree ∧ 43≤seedDegree G) ∨ (10≤jetDegree G ∧ 1≤G.natDegree ∧ 14≤seedDegree G) ∨ (11≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (2≤jetDegree G ∧ 2≤G.natDegree ∧ 79≤seedDegree G) ∨ (9≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨ (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p|p|p
  · exact answer (by decide) (by decide) dualCert0 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert1 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert2 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert3 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert4 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert5 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert6 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert7 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p

abbrev d3Bank : P1_7.Bank := ⟨⟨379,526,118,8200⟩,1694207836160,2190246695⟩
theorem d3Good : P3_7_1.BankOK d3Bank := bank_ok_fast 379 526 118 8200 1694207836160 2190246695 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem d3Wide : WidthGuard d3Bank 179497 2401 3 := by unfold WidthGuard; decide +kernel
private theorem d3Cert0 : Cover (Oct86.Check (ask d3Bank 3 1 1 181) 5798 5798) 2703 2401 [2662, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d3Cert1 : Cover (Oct86.Check (ask d3Bank 3 13 1 1) 5798 5798) 2703 2401 [2453, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d3Cert2 : Cover (Oct86.Check (ask d3Bank 3 6 4 1) 5798 5798) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)

theorem d3Supply {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:2688 < pairCap (ownShape G) dualBank.shape 0 ∨ 62340 < pairCap (ownShape G) dualBank.shape 1 ∨ 252810 < pairCap (ownShape G) dualBank.shape 2) : Supply d3Bank 3 Crt word G := by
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
  change 2688 < jetDegree G*118+526*G.natDegree-G.natDegree*118 ∨ 62340 < seedDegree G*118+8200*G.natDegree ∨ 252810 < seedDegree G*526+8200*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 181≤seedDegree G) ∨ (13≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (6≤jetDegree G ∧ 4≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) d3Cert0 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d3Cert1 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d3Cert2 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p

abbrev d16Bank : P1_7.Bank := ⟨⟨379,526,118,8200⟩,1694207836160,2190246695⟩
theorem d16Good : P3_7_1.BankOK d16Bank := bank_ok_fast 379 526 118 8200 1694207836160 2190246695 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem d16Wide : WidthGuard d16Bank 179497 2401 15 := by unfold WidthGuard; decide +kernel
private theorem d16Cert0 : Cover (Oct86.Check (ask d16Bank 15 1 1 1002) 5798 5798) 2703 2401 [2628, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert1 : Cover (Oct86.Check (ask d16Bank 15 59 1 1) 5798 5798) 2703 2401 [2528, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert2 : Cover (Oct86.Check (ask d16Bank 15 43 10 1) 5798 5798) 2703 2401 [2518, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert3 : Cover (Oct86.Check (ask d16Bank 15 17 15 1) 5798 5798) 2703 2401 [2545, 2695, 2703] := Oct86.cover (by decide +kernel)

theorem d16Supply {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:10752 < pairCap (ownShape G) dualBank.shape 0 ∨ 249360 < pairCap (ownShape G) dualBank.shape 1 ∨ 1011240 < pairCap (ownShape G) dualBank.shape 2) : Supply d16Bank 15 Crt word G := by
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
  change 10752 < jetDegree G*118+526*G.natDegree-G.natDegree*118 ∨ 249360 < seedDegree G*118+8200*G.natDegree ∨ 1011240 < seedDegree G*526+8200*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 1002≤seedDegree G) ∨ (59≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (43≤jetDegree G ∧ 10≤G.natDegree ∧ 1≤seedDegree G) ∨ (17≤jetDegree G ∧ 15≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p
  · exact answer (by decide) (by decide) d16Cert0 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert1 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert2 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert3 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
private theorem dualWide132_0 : Cover (Oct86.Check (ask dualBank 0 8 2 9) 5798 5798) 2703 2401 [2403, 2419, 2502, 2703] := Oct86.cover (by decide +kernel)
private theorem dualWide132_1 : Cover (Oct86.Check (ask dualBank 0 7 2 25) 5798 5798) 2703 2401 [2401, 2406, 2432, 2567, 2703] := Oct86.cover (by decide +kernel)
private theorem dualWide132_2 : Cover (Oct86.Check (ask dualBank 0 6 2 39) 5798 5798) 2703 2401 [2402, 2413, 2470, 2703] := Oct86.cover (by decide +kernel)
theorem dualSupply132 {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:132303136 < 24228*(pairCap (ownShape G) baseBig92 0)+632*(pairCap (ownShape G) baseBig92 1)+178*(pairCap (ownShape G) baseBig92 2)) : Supply dualBank 0 Crt word G := by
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
  change 132303136 < 24228*(jetDegree G*178+810*G.natDegree-G.natDegree*178) + 632*(seedDegree G*178+24228*G.natDegree) + 178*(seedDegree G*810+24228*jetDegree G) at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 103≤seedDegree G) ∨
    (8≤jetDegree G ∧ 1≤G.natDegree ∧ 73≤seedDegree G) ∨
    (9≤jetDegree G ∧ 1≤G.natDegree ∧ 43≤seedDegree G) ∨
    (10≤jetDegree G ∧ 1≤G.natDegree ∧ 14≤seedDegree G) ∨
    (11≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨
    (2≤jetDegree G ∧ 2≤G.natDegree ∧ 79≤seedDegree G) ∨
    (9≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨
    (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) ∨
    (8≤jetDegree G ∧ 2≤G.natDegree ∧ 9≤seedDegree G) ∨
    (7≤jetDegree G ∧ 2≤G.natDegree ∧ 25≤seedDegree G) ∨
    (6≤jetDegree G ∧ 2≤G.natDegree ∧ 39≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p|p|p|p|p|p
  · exact answer (by decide) (by decide) dualCert0 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert1 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert2 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert3 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert4 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert5 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert6 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert7 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualWide132_0 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualWide132_1 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualWide132_2 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
theorem d3Supply132 {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:132303136 < 24228*(pairCap (ownShape G) dualBank.shape 0)+632*(pairCap (ownShape G) dualBank.shape 1)+178*(pairCap (ownShape G) dualBank.shape 2)) : Supply d3Bank 3 Crt word G := by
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
  change 132303136 < 24228*(jetDegree G*118+526*G.natDegree-G.natDegree*118) + 632*(seedDegree G*118+8200*G.natDegree) + 178*(seedDegree G*526+8200*jetDegree G) at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 181≤seedDegree G) ∨
    (13≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨
    (6≤jetDegree G ∧ 4≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) d3Cert0 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d3Cert1 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d3Cert2 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p
private theorem d16Wide132_0 : Cover (Oct86.Check (ask d16Bank 15 1 12 1) 5798 5798) 2703 2401 [2419, 2519, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Wide132_1 : Cover (Oct86.Check (ask d16Bank 15 25 9 1) 5798 5798) 2703 2401 [2401, 2407, 2438, 2599, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Wide132_2 : Cover (Oct86.Check (ask d16Bank 15 31 8 1) 5798 5798) 2703 2401 [2403, 2419, 2502, 2703] := Oct86.cover (by decide +kernel)
theorem d16Supply132 {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:529212544 < 24228*(pairCap (ownShape G) dualBank.shape 0)+632*(pairCap (ownShape G) dualBank.shape 1)+178*(pairCap (ownShape G) dualBank.shape 2)) : Supply d16Bank 15 Crt word G := by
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
  change 529212544 < 24228*(jetDegree G*118+526*G.natDegree-G.natDegree*118) + 632*(seedDegree G*118+8200*G.natDegree) + 178*(seedDegree G*526+8200*jetDegree G) at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 1002≤seedDegree G) ∨
    (59≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨
    (43≤jetDegree G ∧ 10≤G.natDegree ∧ 1≤seedDegree G) ∨
    (17≤jetDegree G ∧ 15≤G.natDegree ∧ 1≤seedDegree G) ∨
    (1≤jetDegree G ∧ 12≤G.natDegree ∧ 1≤seedDegree G) ∨
    (25≤jetDegree G ∧ 9≤G.natDegree ∧ 1≤seedDegree G) ∨
    (31≤jetDegree G ∧ 8≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p|p
  · exact answer (by decide) (by decide) d16Cert0 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert1 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert2 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert3 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Wide132_0 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Wide132_1 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Wide132_2 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
end GateBig92
end
end Band78A1.Early80
