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
  ∃ Q∈evaluated Crt word bank.shape (cutoffCount bank.shape 179516 h r - 1), ¬G∣Q

def ask (bank:P1_7.Bank) (r a j u:ℕ): Request :=
  ⟨bank, r, a, j, 128411*a, u⟩

private theorem answer {b:P1_7.Bank} {r a j u x y:ℕ} {ends:List ℕ}
    (xy : x ≤ y) (yu:y≤b.shape.U)
    (cert:Cover (Oct86.Check (ask b r a j u) x y) 2659 2415 ends)
    (good:P3_7_1.BankOK b) (jb:b.shape.J < 131071 - 2659)
    (su:b.shape.U<K1.p) (rb:2*r≤b.shape.B) (fit:WidthGuard b 179516 2415 r)
    (jp:0<j)
    {h:ℕ} (lo:2415≤h) (hi:h≤2659)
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
  have cost : 128411*a ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw:=by
    have ge:=Nat.mul_le_mul_right (jetDegree G) (by omega:128412≤131071-h)
    omega
  exact Oct86.avoiding (ask b r a j u) x y 2415 2659 ends xy yu cert good jb su rb fit
    jp lo hi (by omega) (by omega) Crt word M ir sl us ja jb' cost td

abbrev rankBank : P1_7.Bank := ⟨⟨245,340,76,4094⟩,459473158144,384577394⟩
theorem rankGood : P3_7_1.BankOK rankBank := bank_ok_fast 245 340 76 4094 459473158144 384577394 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem rankWide : WidthGuard rankBank 179516 2415 0 := by unfold WidthGuard; decide +kernel
private theorem rankCert0 : Cover (Oct86.Check (ask rankBank 0 1 1 150) 2895 2895) 2659 2415 [2515, 2659] := Oct86.cover (by decide +kernel)
private theorem rankCert1 : Cover (Oct86.Check (ask rankBank 0 12 1 93) 2895 2895) 2659 2415 [2605, 2659] := Oct86.cover (by decide +kernel)
private theorem rankCert2 : Cover (Oct86.Check (ask rankBank 0 14 1 37) 2895 2895) 2659 2415 [2480, 2659] := Oct86.cover (by decide +kernel)
private theorem rankCert3 : Cover (Oct86.Check (ask rankBank 0 16 1 1) 2895 2895) 2659 2415 [2502, 2659] := Oct86.cover (by decide +kernel)
private theorem rankCert4 : Cover (Oct86.Check (ask rankBank 0 3 3 83) 2895 2895) 2659 2415 [2484, 2659] := Oct86.cover (by decide +kernel)
private theorem rankCert5 : Cover (Oct86.Check (ask rankBank 0 4 4 1) 2895 2895) 2659 2415 [2462, 2659] := Oct86.cover (by decide +kernel)

theorem rankSupply {h:ℕ} (lo:2415≤h) (hi:h≤2659)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:69144 < pairCap (ownShape G) base88 1 ∨ 309325 < pairCap (ownShape G) base88 2) : Supply rankBank 0 Crt word G := by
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
  change 69144 < seedDegree G*148+18990*G.natDegree ∨ 309325 < seedDegree G*673+18990*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 150≤seedDegree G) ∨ (12≤jetDegree G ∧ 1≤G.natDegree ∧ 93≤seedDegree G) ∨ (14≤jetDegree G ∧ 1≤G.natDegree ∧ 37≤seedDegree G) ∨ (16≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (3≤jetDegree G ∧ 3≤G.natDegree ∧ 83≤seedDegree G) ∨ (4≤jetDegree G ∧ 4≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p
  · exact answer (by decide) (by decide) rankCert0 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert1 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert2 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert3 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert4 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) rankCert5 rankGood (by decide) (by decide) (by decide) rankWide (by decide) lo hi Crt word ir us p

abbrev dualBank : P1_7.Bank := ⟨⟨354,492,109,7450⟩,1370293534720,1662239691⟩
theorem dualGood : P3_7_1.BankOK dualBank := bank_ok_fast 354 492 109 7450 1370293534720 1662239691 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem dualWide : WidthGuard dualBank 179516 2415 0 := by unfold WidthGuard; decide +kernel
private theorem dualCert0 : Cover (Oct86.Check (ask dualBank 0 1 1 110) 1685 5960) 2659 2415 [2638, 2659] := Oct86.cover (by decide +kernel)
private theorem dualCert1 : Cover (Oct86.Check (ask dualBank 0 7 1 82) 5268 5268) 2659 2415 [2597, 2659] := Oct86.cover (by decide +kernel)
private theorem dualCert2 : Cover (Oct86.Check (ask dualBank 0 8 1 54) 5268 5268) 2659 2415 [2489, 2659] := Oct86.cover (by decide +kernel)
private theorem dualCert3 : Cover (Oct86.Check (ask dualBank 0 9 1 26) 5268 5268) 2659 2415 [2437, 2552, 2659] := Oct86.cover (by decide +kernel)
private theorem dualCert4 : Cover (Oct86.Check (ask dualBank 0 10 1 1) 5268 5268) 2659 2415 [2438, 2558, 2659] := Oct86.cover (by decide +kernel)
private theorem dualCert5 : Cover (Oct86.Check (ask dualBank 0 2 2 66) 5268 5268) 2659 2415 [2438, 2558, 2659] := Oct86.cover (by decide +kernel)
private theorem dualCert6 : Cover (Oct86.Check (ask dualBank 0 8 2 1) 5268 5268) 2659 2415 [2476, 2659] := Oct86.cover (by decide +kernel)
private theorem dualCert7 : Cover (Oct86.Check (ask dualBank 0 3 3 1) 5268 5268) 2659 2415 [2659] := Oct86.cover (by decide +kernel)

theorem dualSupply {h:ℕ} (lo:2415≤h) (hi:h≤2659)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:2116 < pairCap (ownShape G) base88 0 ∨ 47600 < pairCap (ownShape G) base88 1 ∨ 187735 < pairCap (ownShape G) base88 2) : Supply dualBank 0 Crt word G := by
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
  change 2116 < jetDegree G*148+673*G.natDegree-G.natDegree*148 ∨ 47600 < seedDegree G*148+18990*G.natDegree ∨ 187735 < seedDegree G*673+18990*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 110≤seedDegree G) ∨ (7≤jetDegree G ∧ 1≤G.natDegree ∧ 82≤seedDegree G) ∨ (8≤jetDegree G ∧ 1≤G.natDegree ∧ 54≤seedDegree G) ∨ (9≤jetDegree G ∧ 1≤G.natDegree ∧ 26≤seedDegree G) ∨ (10≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (2≤jetDegree G ∧ 2≤G.natDegree ∧ 66≤seedDegree G) ∨ (8≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨ (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p|p|p
  · exact answer (by decide) (by decide) dualCert0 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert1 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert2 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert3 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert4 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert5 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert6 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) dualCert7 dualGood (by decide) (by decide) (by decide) dualWide (by decide) lo hi Crt word ir us p

abbrev d3Bank : P1_7.Bank := ⟨⟨354,492,109,7450⟩,1370293534720,1662239691⟩
theorem d3Good : P3_7_1.BankOK d3Bank := bank_ok_fast 354 492 109 7450 1370293534720 1662239691 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem d3Wide : WidthGuard d3Bank 179516 2415 3 := by unfold WidthGuard; decide +kernel
private theorem d3Cert0 : Cover (Oct86.Check (ask d3Bank 3 1 1 155) 5268 5268) 2659 2415 [2590, 2659] := Oct86.cover (by decide +kernel)
private theorem d3Cert1 : Cover (Oct86.Check (ask d3Bank 3 13 1 1) 5268 5268) 2659 2415 [2545, 2659] := Oct86.cover (by decide +kernel)
private theorem d3Cert2 : Cover (Oct86.Check (ask d3Bank 3 4 3 1) 5268 5268) 2659 2415 [2420, 2450, 2599, 2659] := Oct86.cover (by decide +kernel)

theorem d3Supply {h:ℕ} (lo:2415≤h) (hi:h≤2659)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:2116 < pairCap (ownShape G) dualBank.shape 0 ∨ 47600 < pairCap (ownShape G) dualBank.shape 1 ∨ 187735 < pairCap (ownShape G) dualBank.shape 2) : Supply d3Bank 3 Crt word G := by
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
  change 2116 < jetDegree G*109+492*G.natDegree-G.natDegree*109 ∨ 47600 < seedDegree G*109+7450*G.natDegree ∨ 187735 < seedDegree G*492+7450*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 155≤seedDegree G) ∨ (13≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (4≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) d3Cert0 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d3Cert1 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d3Cert2 d3Good (by decide) (by decide) (by decide) d3Wide (by decide) lo hi Crt word ir us p

abbrev d16Bank : P1_7.Bank := ⟨⟨354,492,109,7450⟩,1370293534720,1662239691⟩
theorem d16Good : P3_7_1.BankOK d16Bank := bank_ok_fast 354 492 109 7450 1370293534720 1662239691 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem d16Wide : WidthGuard d16Bank 179516 2415 16 := by unfold WidthGuard; decide +kernel
private theorem d16Cert0 : Cover (Oct86.Check (ask d16Bank 16 1 1 649) 5268 5268) 2659 2415 [2417, 2432, 2507, 2659] := Oct86.cover (by decide +kernel)
private theorem d16Cert1 : Cover (Oct86.Check (ask d16Bank 16 54 1 1) 5268 5268) 2659 2415 [2419, 2444, 2568, 2659] := Oct86.cover (by decide +kernel)
private theorem d16Cert2 : Cover (Oct86.Check (ask d16Bank 16 47 8 1) 5268 5268) 2659 2415 [2434, 2534, 2659] := Oct86.cover (by decide +kernel)
private theorem d16Cert3 : Cover (Oct86.Check (ask d16Bank 16 43 10 1) 5268 5268) 2659 2415 [2442, 2582, 2659] := Oct86.cover (by decide +kernel)
private theorem d16Cert4 : Cover (Oct86.Check (ask d16Bank 16 36 11 1) 5268 5268) 2659 2415 [2434, 2534, 2659] := Oct86.cover (by decide +kernel)
private theorem d16Cert5 : Cover (Oct86.Check (ask d16Bank 16 14 13 1) 5268 5268) 2659 2415 [2418, 2437, 2532, 2659] := Oct86.cover (by decide +kernel)

theorem d16Supply {h:ℕ} (lo:2415≤h) (hi:h≤2659)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:8464 < pairCap (ownShape G) dualBank.shape 0 ∨ 190400 < pairCap (ownShape G) dualBank.shape 1 ∨ 750940 < pairCap (ownShape G) dualBank.shape 2) : Supply d16Bank 16 Crt word G := by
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
  change 8464 < jetDegree G*109+492*G.natDegree-G.natDegree*109 ∨ 190400 < seedDegree G*109+7450*G.natDegree ∨ 750940 < seedDegree G*492+7450*jetDegree G at big
  have pick : (1≤jetDegree G ∧ 1≤G.natDegree ∧ 649≤seedDegree G) ∨ (54≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (47≤jetDegree G ∧ 8≤G.natDegree ∧ 1≤seedDegree G) ∨ (43≤jetDegree G ∧ 10≤G.natDegree ∧ 1≤seedDegree G) ∨ (36≤jetDegree G ∧ 11≤G.natDegree ∧ 1≤seedDegree G) ∨ (14≤jetDegree G ∧ 13≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p|p|p|p
  · exact answer (by decide) (by decide) d16Cert0 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert1 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert2 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert3 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert4 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) d16Cert5 d16Good (by decide) (by decide) (by decide) d16Wide (by decide) lo hi Crt word ir us p

abbrev s22Bank : P1_7.Bank := ⟨⟨955,1326,296,82678⟩,26814234230784,87286461467⟩
theorem s22Good : P3_7_1.BankOK s22Bank := bank_ok_fast 955 1326 296 82678 26814234230784 87286461467 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem s22Wide : WidthGuard s22Bank 179516 2415 33 := by unfold WidthGuard; decide +kernel
private theorem s22Cert0 : Cover (Oct86.Check (ask s22Bank 33 12 1 1) 58462 58462) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem s22Cert1 : Cover (Oct86.Check (ask s22Bank 33 8 2 1) 58462 58462) 2659 2415 [2460, 2648, 2659] := Oct86.cover (by decide +kernel)
private theorem s22Cert2 : Cover (Oct86.Check (ask s22Bank 33 4 3 1) 58462 58462) 2659 2415 [2648, 2659] := Oct86.cover (by decide +kernel)

theorem s22Supply {h:ℕ} (lo:2415≤h) (hi:h≤2659)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:81*263 < jetDegree G*1460+G.natDegree*5183) : Supply s22Bank 33 Crt word G := by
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
  change 81*263 < jetDegree G*1460+G.natDegree*5183 at big
  have pick : (12≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (8≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨ (4≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) s22Cert0 s22Good (by decide) (by decide) (by decide) s22Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s22Cert1 s22Good (by decide) (by decide) (by decide) s22Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s22Cert2 s22Good (by decide) (by decide) (by decide) s22Wide (by decide) lo hi Crt word ir us p

abbrev s23Bank : P1_7.Bank := ⟨⟨1679,2333,516,232576⟩,144475494023168,828212903470⟩
theorem s23Good : P3_7_1.BankOK s23Bank := bank_ok_fast 1679 2333 516 232576 144475494023168 828212903470 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem s23Wide : WidthGuard s23Bank 179516 2415 69 := by unfold WidthGuard; decide +kernel
private theorem s23Cert0 : Cover (Oct86.Check (ask s23Bank 69 11 1 1) 164456 164456) 2659 2415 [2536, 2659] := Oct86.cover (by decide +kernel)
private theorem s23Cert1 : Cover (Oct86.Check (ask s23Bank 69 8 2 1) 164456 164456) 2659 2415 [2455, 2614, 2659] := Oct86.cover (by decide +kernel)
private theorem s23Cert2 : Cover (Oct86.Check (ask s23Bank 69 4 3 1) 164456 164456) 2659 2415 [2637, 2659] := Oct86.cover (by decide +kernel)

theorem s23Supply {h:ℕ} (lo:2415≤h) (hi:h≤2659)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:81*255 < jetDegree G*1460+G.natDegree*5183) : Supply s23Bank 69 Crt word G := by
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
  change 81*255 < jetDegree G*1460+G.natDegree*5183 at big
  have pick : (11≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (8≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨ (4≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) s23Cert0 s23Good (by decide) (by decide) (by decide) s23Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s23Cert1 s23Good (by decide) (by decide) (by decide) s23Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s23Cert2 s23Good (by decide) (by decide) (by decide) s23Wide (by decide) lo hi Crt word ir us p

abbrev s24Bank : P1_7.Bank := ⟨⟨1691,2348,524,195746⟩,148519583744000,855644115486⟩
theorem s24Good : P3_7_1.BankOK s24Bank := bank_ok_fast 1691 2348 524 195746 148519583744000 855644115486 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem s24Wide : WidthGuard s24Bank 179516 2415 63 := by unfold WidthGuard; decide +kernel
private theorem s24Cert0 : Cover (Oct86.Check (ask s24Bank 63 10 1 1) 138413 138413) 2659 2415 [2510, 2659] := Oct86.cover (by decide +kernel)
private theorem s24Cert1 : Cover (Oct86.Check (ask s24Bank 63 7 2 1) 138413 138413) 2659 2415 [2456, 2619, 2659] := Oct86.cover (by decide +kernel)
private theorem s24Cert2 : Cover (Oct86.Check (ask s24Bank 63 3 3 1) 138413 138413) 2659 2415 [2659] := Oct86.cover (by decide +kernel)

theorem s24Supply {h:ℕ} (lo:2415≤h) (hi:h≤2659)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G) (sl:0<G.natDegree)
    (big:81*237 < jetDegree G*1460+G.natDegree*5183) : Supply s24Bank 63 Crt word G := by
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
  change 81*237 < jetDegree G*1460+G.natDegree*5183 at big
  have pick : (10≤jetDegree G ∧ 1≤G.natDegree ∧ 1≤seedDegree G) ∨ (7≤jetDegree G ∧ 2≤G.natDegree ∧ 1≤seedDegree G) ∨ (3≤jetDegree G ∧ 3≤G.natDegree ∧ 1≤seedDegree G) := by omega
  rcases pick with p|p|p
  · exact answer (by decide) (by decide) s24Cert0 s24Good (by decide) (by decide) (by decide) s24Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s24Cert1 s24Good (by decide) (by decide) (by decide) s24Wide (by decide) lo hi Crt word ir us p
  · exact answer (by decide) (by decide) s24Cert2 s24Good (by decide) (by decide) (by decide) s24Wide (by decide) lo hi Crt word ir us p
end Gate88
end
end Band78A1.Early80
