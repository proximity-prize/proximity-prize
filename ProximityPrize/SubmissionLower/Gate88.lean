import ProximityPrize.SubmissionLower.Lift88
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
private theorem rankCert0 : Cover (Oct86.Check (ask rankBank 0 1 1 179) 3422 3422) 2703 2401 [2513, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert1 : Cover (Oct86.Check (ask rankBank 0 12 1 118) 3422 3422) 2703 2401 [2613, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert2 : Cover (Oct86.Check (ask rankBank 0 14 1 58) 3422 3422) 2703 2401 [2489, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert3 : Cover (Oct86.Check (ask rankBank 0 16 1 1) 3422 3422) 2703 2401 [2447, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert4 : Cover (Oct86.Check (ask rankBank 0 3 3 106) 3422 3422) 2703 2401 [2487, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem rankCert5 : Cover (Oct86.Check (ask rankBank 0 4 4 1) 3422 3422) 2703 2401 [2410, 2474, 2695, 2703] := Oct86.cover (by decide +kernel)

theorem rankSupply {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:83894 < pairCap (ownShape G) base88 1 ∨ 376445 < pairCap (ownShape G) base88 2) : Supply rankBank 0 Crt word G := by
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
  change 83894 < seedDegree G*161+22308*G.natDegree ∨ 376445 < seedDegree G*733+22308*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 179≤seedDegree G) ∨ (12≤jetDegree G ∧ 1≤G.natDegree ∧ 118≤seedDegree G) ∨ (14≤jetDegree G ∧ 1≤G.natDegree ∧ 58≤seedDegree G) ∨ (16≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (3≤jetDegree G ∧ 3≤G.natDegree ∧ 106≤seedDegree G) ∨ (4≤jetDegree G ∧ 4≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p
  · exact answer (by decide) (by decide) rankCert0 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert1 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert2 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert3 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert4 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert5 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p

abbrev dualBank : P1_7.Bank := ⟨⟨379,526,118,8200⟩,1694207836160,2190246695⟩
theorem dualGood : P3_7_1.BankOK dualBank := bank_ok_fast 379 526 118 8200 1694207836160 2190246695 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem dualWide : WidthGuard dualBank 179497 2401 0 := by unfold WidthGuard; decide +kernel
private theorem dualCert0 : Cover (Oct86.Check (ask dualBank 0 1 1 105) 1739 6560) 2703 2401 [2462, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert1 : Cover (Oct86.Check (ask dualBank 0 8 1 74) 5798 5798) 2703 2401 [2516, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert2 : Cover (Oct86.Check (ask dualBank 0 9 1 44) 5798 5798) 2703 2401 [2438, 2639, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert3 : Cover (Oct86.Check (ask dualBank 0 10 1 14) 5798 5798) 2703 2401 [2402, 2412, 2464, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert4 : Cover (Oct86.Check (ask dualBank 0 11 1 1) 5798 5798) 2703 2401 [2477, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert5 : Cover (Oct86.Check (ask dualBank 0 2 2 79) 5798 5798) 2703 2401 [2404, 2424, 2528, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem dualCert6 : Cover (Oct86.Check (ask dualBank 0 3 3 1) 5798 5798) 2703 2401 [2527, 2695, 2703] := Oct86.cover (by decide +kernel)

theorem dualSupply {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:2758 < pairCap (ownShape G) base88 0 ∨ 57174 < pairCap (ownShape G) base88 1 ∨ 232609 < pairCap (ownShape G) base88 2) : Supply dualBank 0 Crt word G := by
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
  change 2758 < jetDegree G*161+733*G.natDegree-G.natDegree*161 ∨ 57174 < seedDegree G*161+22308*G.natDegree ∨ 232609 < seedDegree G*733+22308*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 105≤seedDegree G) ∨ (8≤jetDegree G ∧ 1≤G.natDegree ∧ 74≤seedDegree G) ∨ (9≤jetDegree G ∧ 1≤G.natDegree ∧ 44≤seedDegree G) ∨ (10≤jetDegree G ∧ 1≤G.natDegree ∧ 14≤seedDegree G) ∨ (11≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (2≤jetDegree G ∧ 2≤G.natDegree ∧ 79≤seedDegree G) ∨ (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p|p
  · exact answer (by decide) (by decide) dualCert0 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert1 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert2 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert3 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert4 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert5 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert6 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p

abbrev d3Bank : P1_7.Bank := ⟨⟨379,526,118,8200⟩,1694207836160,2190246695⟩
theorem d3Good : P3_7_1.BankOK d3Bank := bank_ok_fast 379 526 118 8200 1694207836160 2190246695 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem d3Wide : WidthGuard d3Bank 179497 2401 3 := by unfold WidthGuard; decide +kernel
private theorem d3Cert0 : Cover (Oct86.Check (ask d3Bank 3 1 1 147) 2029 6560) 2703 2401 [2537, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d3Cert1 : Cover (Oct86.Check (ask d3Bank 3 14 1 1) 5798 5798) 2703 2401 [2555, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d3Cert2 : Cover (Oct86.Check (ask d3Bank 3 4 4 1) 5798 5798) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)

theorem d3Supply {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:2758 < pairCap (ownShape G) dualBank.shape 0 ∨ 57174 < pairCap (ownShape G) dualBank.shape 1 ∨ 232609 < pairCap (ownShape G) dualBank.shape 2) : Supply d3Bank 3 Crt word G := by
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
  change 2758 < jetDegree G*118+526*G.natDegree-G.natDegree*118 ∨ 57174 < seedDegree G*118+8200*G.natDegree ∨ 232609 < seedDegree G*526+8200*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 147≤seedDegree G) ∨ (14≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (4≤jetDegree G ∧ 4≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) d3Cert0 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d3Cert1 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d3Cert2 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p

abbrev d16Bank : P1_7.Bank := ⟨⟨379,526,118,8200⟩,1694207836160,2190246695⟩
theorem d16Good : P3_7_1.BankOK d16Bank := bank_ok_fast 379 526 118 8200 1694207836160 2190246695 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem d16Wide : WidthGuard d16Bank 179497 2401 17 := by unfold WidthGuard; decide +kernel
private theorem d16Cert0 : Cover (Oct86.Check (ask d16Bank 17 1 1 943) 5798 5798) 2703 2401 [2422, 2538, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert1 : Cover (Oct86.Check (ask d16Bank 17 54 1 616) 5798 5798) 2703 2401 [2440, 2651, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert2 : Cover (Oct86.Check (ask d16Bank 17 70 1 1) 5798 5798) 2703 2401 [2402, 2413, 2470, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert3 : Cover (Oct86.Check (ask d16Bank 17 63 8 1) 5798 5798) 2703 2401 [2407, 2443, 2631, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert4 : Cover (Oct86.Check (ask d16Bank 17 59 10 1) 5798 5798) 2703 2401 [2405, 2431, 2566, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert5 : Cover (Oct86.Check (ask d16Bank 17 56 11 1) 5798 5798) 2703 2401 [2403, 2418, 2496, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert6 : Cover (Oct86.Check (ask d16Bank 17 53 12 1) 5798 5798) 2703 2401 [2402, 2413, 2470, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert7 : Cover (Oct86.Check (ask d16Bank 17 49 13 1) 5798 5798) 2703 2401 [2403, 2418, 2496, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert8 : Cover (Oct86.Check (ask d16Bank 17 14 14 549) 5798 5798) 2703 2401 [2437, 2632, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert9 : Cover (Oct86.Check (ask d16Bank 17 46 14 1) 5798 5798) 2703 2401 [2408, 2450, 2668, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert10 : Cover (Oct86.Check (ask d16Bank 17 42 15 1) 5798 5798) 2703 2401 [2413, 2481, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert11 : Cover (Oct86.Check (ask d16Bank 17 32 16 1) 5798 5798) 2703 2401 [2408, 2450, 2668, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem d16Cert12 : Cover (Oct86.Check (ask d16Bank 17 21 19 1) 5798 5798) 2703 2401 [2432, 2600, 2695, 2703] := Oct86.cover (by decide +kernel)

theorem d16Supply {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:11032 < pairCap (ownShape G) dualBank.shape 0 ∨ 228696 < pairCap (ownShape G) dualBank.shape 1 ∨ 930436 < pairCap (ownShape G) dualBank.shape 2) : Supply d16Bank 17 Crt word G := by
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
  change 11032 < jetDegree G*118+526*G.natDegree-G.natDegree*118 ∨ 228696 < seedDegree G*118+8200*G.natDegree ∨ 930436 < seedDegree G*526+8200*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 943≤seedDegree G) ∨ (54≤jetDegree G ∧ 1≤G.natDegree ∧ 616≤seedDegree G) ∨ (70≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (63≤jetDegree G ∧ 8≤G.natDegree ∧ 1≤seedDegree G) ∨ (59≤jetDegree G ∧ 10≤G.natDegree ∧ 1≤seedDegree G) ∨ (56≤jetDegree G ∧ 11≤G.natDegree ∧ 1≤seedDegree G) ∨ (53≤jetDegree G ∧ 12≤G.natDegree ∧ 1≤seedDegree G) ∨ (49≤jetDegree G ∧ 13≤G.natDegree ∧ 1≤seedDegree G) ∨ (14≤jetDegree G ∧ 14≤G.natDegree ∧ 549≤seedDegree G) ∨ (46≤jetDegree G ∧ 14≤G.natDegree ∧ 1≤seedDegree G) ∨ (42≤jetDegree G ∧ 15≤G.natDegree ∧ 1≤seedDegree G) ∨ (32≤jetDegree G ∧ 16≤G.natDegree ∧ 1≤seedDegree G) ∨ (21≤jetDegree G ∧ 19≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p|p|p|p|p|p|p|p
  · exact answer (by decide) (by decide) d16Cert0 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert1 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert2 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert3 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert4 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert5 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert6 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert7 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert8 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert9 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert10 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert11 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert12 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
abbrev step105 : P1_7.Bank := ⟨⟨1080,1500,332,135000⟩,38519038279680,141889909697⟩
theorem good105 : P3_7_1.BankOK step105 :=
  bank_ok_fast 1080 1500 332 135000 38519038279680 141889909697 (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem cert105_0 : Cover (Oct86.Check (ask step105 21 8 1 1) 95459 95459)
      2703 2401 [2425, 2531, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cert105_1 : Cover (Oct86.Check (ask step105 39 11 1 1) 95459 95459)
      2703 2401 [2415, 2479, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cert105_2 : Cover (Oct86.Check (ask step105 48 22 1 1) 95459 95459)
      2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cert105_3 : Cover (Oct86.Check (ask step105 22 4 2 1) 95459 95459)
      2703 2401 [2408, 2442, 2585, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cert105_4 : Cover (Oct86.Check (ask step105 36 8 2 1) 95459 95459)
      2703 2401 [2404, 2421, 2493, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cert105_5 : Cover (Oct86.Check (ask step105 48 16 2 1) 95459 95459)
      2703 2401 [2688, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cert105_6 : Cover (Oct86.Check (ask step105 41 3 3 1) 95459 95459)
      2703 2401 [2424, 2526, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cert105_7 : Cover (Oct86.Check (ask step105 48 16 3 1) 95459 95459)
      2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cert105_8 : Cover (Oct86.Check (ask step105 48 4 4 1) 95459 95459)
      2703 2401 [2591, 2695, 2703] := Oct86.cover (by decide +kernel)

theorem supply105 {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:81*204 < jetDegree G*1565+G.natDegree*5556) :
    ∃ r : ℕ, r ≤ 48 ∧ WidthGuard step105 179497 2401 r ∧ Supply step105 r Crt word G ∧
       (r=48 ∨ jetDegree G*332+G.natDegree*1168 ≤ (r+1)*204) := by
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
  have pick : (8≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*332+G.natDegree*1168 ≤ (21+1)*204 ∨ 21=48)) ∨
      (11≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*332+G.natDegree*1168 ≤ (39+1)*204 ∨ 39=48)) ∨
      (22≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*332+G.natDegree*1168 ≤ (48+1)*204 ∨ 48=48)) ∨
      (4≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*332+G.natDegree*1168 ≤ (22+1)*204 ∨ 22=48)) ∨
      (8≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*332+G.natDegree*1168 ≤ (36+1)*204 ∨ 36=48)) ∨
      (16≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*332+G.natDegree*1168 ≤ (48+1)*204 ∨ 48=48)) ∨
      (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*332+G.natDegree*1168 ≤ (41+1)*204 ∨ 41=48)) ∨
      (16≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*332+G.natDegree*1168 ≤ (48+1)*204 ∨ 48=48)) ∨
      (4≤jetDegree G ∧ 4≤G.natDegree ∧ 1≤seedDegree G ∧ (jetDegree G*332+G.natDegree*1168 ≤ (48+1)*204 ∨ 48=48)) := by omega
  rcases pick with p|p|p|p|p|p|p|p|p
  · have w : WidthGuard step105 179497 2401 21 := by unfold WidthGuard; decide +kernel
    exact ⟨21,by decide,w,answer (by decide) (by decide) cert105_0 good105 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step105 179497 2401 39 := by unfold WidthGuard; decide +kernel
    exact ⟨39,by decide,w,answer (by decide) (by decide) cert105_1 good105 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step105 179497 2401 48 := by unfold WidthGuard; decide +kernel
    exact ⟨48,by decide,w,answer (by decide) (by decide) cert105_2 good105 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step105 179497 2401 22 := by unfold WidthGuard; decide +kernel
    exact ⟨22,by decide,w,answer (by decide) (by decide) cert105_3 good105 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step105 179497 2401 36 := by unfold WidthGuard; decide +kernel
    exact ⟨36,by decide,w,answer (by decide) (by decide) cert105_4 good105 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step105 179497 2401 48 := by unfold WidthGuard; decide +kernel
    exact ⟨48,by decide,w,answer (by decide) (by decide) cert105_5 good105 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step105 179497 2401 41 := by unfold WidthGuard; decide +kernel
    exact ⟨41,by decide,w,answer (by decide) (by decide) cert105_6 good105 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step105 179497 2401 48 := by unfold WidthGuard; decide +kernel
    exact ⟨48,by decide,w,answer (by decide) (by decide) cert105_7 good105 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
  · have w : WidthGuard step105 179497 2401 48 := by unfold WidthGuard; decide +kernel
    exact ⟨48,by decide,w,answer (by decide) (by decide) cert105_8 good105 (by decide)
      (by decide) (by decide) w (by decide) lo hi Crt word ir us ⟨p.1,p.2.1,p.2.2.1⟩, Or.symm p.2.2.2⟩
end Gate88
end
end Band78A1.Early80
