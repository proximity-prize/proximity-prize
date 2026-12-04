import ProximityPrize.SubmissionLower.Band2283_WideShrink

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6972.Band2283.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6972.Band2283.WideShrink
  (Profile running_eq_table weightedBill_eq_of_table pointwise_of_checked
   pairedCap_le_witness fixedLimit_eq_sumNat)

section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 178974, 825165, 4485760],
    ![8316, 125921, 625392, 3654180],
    ![3993, 60692, 617765, 3654180],
    ![3576, 50105, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [275526213, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1315414, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 179448458108603286
  prefixCap := 181276357990503157
  degCap := 302
  widCap := 5120

private def p_0_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 382, 109, 0],
  ![8040, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := p_0_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k :=
  running_eq_table 21 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = 652943933 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]
  decide +kernel

private def p_0_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := p_0_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k :=
  running_eq_table 21 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]
  decide +kernel

private def p_0_0_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2215230752520, 115826941926, 30032357217, 143380126],
  ![2215230752520, 115826941926, 30032357217, 226039513],
  ![2215230752520, 116389577200, 30032357217, 347428440],
  ![2215230752520, 116389577200, 30032357217, 482182482],
  ![2215230752520, 116389577200, 30032357217, 760916200],
  ![2215230752520, 192532602644, 33108663656, 1173084846],
  ![2215230752520, 192532602644, 33108663656, 1173084846],
  ![2215230752520, 214837572060, 41979787680, 1264538160],
  ![2215230752520, 214837572060, 41979787680, 1880605120],
  ![2215230752520, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_0_0_0_0_0_chTab (i : ℕ) : Mass := p_0_0_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_0_0_0_0_0.chargedWeight i k = p_0_0_0_0_0_chTab i k :=
  running_eq_table 21 p_0_0_0_0_0.chargedWeight p_0_0_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_0_0_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 115826941926), (125921, 0), (60692, 562635274), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(825165, 30032357217), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3076306439), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_0_0_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_0_0_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (47174472047811970285 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨207400, (54230011521186743533 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨427895, 159152, (248608089715200455797 / 1188249132 : ℚ)⟩,
  ⟨582285, 170698, (380749361582873998453 / 1188249132 : ℚ)⟩,
  ⟨651109, 170698, (444416655239035712629 / 1188249132 : ℚ)⟩,
  ⟨655793, 170698, (448749701901325923445 / 1188249132 : ℚ)⟩,
  ⟨716250, 171417, (504011773103694115957 / 1188249132 : ℚ)⟩,
  ⟨741774, 171417, (527623362131938210933 / 1188249132 : ℚ)⟩,
  ⟨759088, 171417, (543640093539045962869 / 1188249132 : ℚ)⟩,
  ⟨776127, 171417, (559402429593435993205 / 1188249132 : ℚ)⟩,
  ⟨777455, 171417, (560630927878560117877 / 1188249132 : ℚ)⟩,
  ⟨(3932942849 / 5043 : ℚ), 171417, (315398018074614572334103 / 665815596964 : ℚ)⟩,
  ⟨825165, 173579, (602766198880693875829 / 1188249132 : ℚ)⟩
]
private theorem p_0_0_0_0_0_pointwise : p_0_0_0_0_0.Pointwise :=
  pointwise_of_checked p_0_0_0_0_0 p_0_0_0_0_0_chTab p_0_0_0_0_0_chRun p_0_0_0_0_0_frame p_0_0_0_0_0_v0 p_0_0_0_0_0_rest 122660421262574332
    (by decide +kernel) (by decide +kernel) (by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_0_0_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_0_0_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_0_0_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_0_0_0_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_0_0_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_0_0_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_0_0_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_0_0_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_0_0_0_0_0

section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 176554, 812460, 4356895],
    ![8316, 125921, 625392, 3654180],
    ![3993, 60692, 617765, 3654180],
    ![3576, 50105, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [273216928, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1327226, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 176356274359285855
  prefixCap := 178157097354611021
  degCap := 302
  widCap := 5120

private def p_1_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 382, 109, 0],
  ![8040, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := p_1_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k :=
  running_eq_table 21 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = 650634648 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]
  decide +kernel

private def p_1_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := p_1_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k :=
  running_eq_table 21 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]
  decide +kernel

private def p_1_0_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2196664101120, 115039763536, 29780645152, 144667634],
  ![2196664101120, 115039763536, 29780645152, 226039513],
  ![2196664101120, 116389577200, 29780645152, 347428440],
  ![2196664101120, 116389577200, 29780645152, 482182482],
  ![2196664101120, 116389577200, 29780645152, 760916200],
  ![2196664101120, 192532602644, 33108663656, 1173084846],
  ![2196664101120, 192532602644, 33108663656, 1173084846],
  ![2196664101120, 214837572060, 41979787680, 1264538160],
  ![2196664101120, 214837572060, 41979787680, 1880605120],
  ![2196664101120, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_1_0_0_0_0_chTab (i : ℕ) : Mass := p_1_0_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_1_0_0_0_0.chargedWeight i k = p_1_0_0_0_0_chTab i k :=
  running_eq_table 21 p_1_0_0_0_0.chargedWeight p_1_0_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_1_0_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 115039763536), (125921, 0), (60692, 1349813664), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(812460, 29780645152), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3328018504), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_1_0_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_1_0_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (36356770790899889845 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨194695, (43412310264274663093 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨415190, 156732, (239093703523557667957 / 1188249132 : ℚ)⟩,
  ⟨569580, 168278, (371234975391231210613 / 1188249132 : ℚ)⟩,
  ⟨638404, 168278, (434902269047392924789 / 1188249132 : ℚ)⟩,
  ⟨643088, 168278, (439235315709683135605 / 1188249132 : ℚ)⟩,
  ⟨703545, 168997, (494497386912051328117 / 1188249132 : ℚ)⟩,
  ⟨729069, 168997, (518108975940295423093 / 1188249132 : ℚ)⟩,
  ⟨746383, 168997, (534125707347403175029 / 1188249132 : ℚ)⟩,
  ⟨763422, 168997, (549888043401793205365 / 1188249132 : ℚ)⟩,
  ⟨764750, 168997, (551116541686917330037 / 1188249132 : ℚ)⟩,
  ⟨(3868871534 / 5043 : ℚ), 168997, (310066790345230730214423 / 665815596964 : ℚ)⟩,
  ⟨812460, 171159, (593251812689051087989 / 1188249132 : ℚ)⟩
]
private theorem p_1_0_0_0_0_pointwise : p_1_0_0_0_0.Pointwise :=
  pointwise_of_checked p_1_0_0_0_0 p_1_0_0_0_0_chTab p_1_0_0_0_0_chRun p_1_0_0_0_0_frame p_1_0_0_0_0_v0 p_1_0_0_0_0_rest 119847265029333756
    (by decide +kernel) (by decide +kernel) (by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_1_0_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_1_0_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_1_0_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_1_0_0_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_1_0_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_1_0_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_1_0_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_1_0_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_1_0_0_0_0

section Prof_p_1_1_0_0_0
def p_1_1_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 172554, 791460, 4143895],
    ![8316, 125921, 625392, 3654180],
    ![3993, 60692, 617765, 3654180],
    ![3576, 50105, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [269399928, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1346752, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 171366790873708939
  prefixCap := 173122858684613105
  degCap := 302
  widCap := 5120

private def p_1_1_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 382, 109, 0],
  ![8040, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_1_1_0_0_0_seedTab (i : ℕ) : Mass := p_1_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 0) i k = p_1_1_0_0_0_seedTab i k :=
  running_eq_table 21 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_1_1_0_0_0_seedLimit_eq : p_1_1_0_0_0.seedLimit = 646817648 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0.history p_1_1_0_0_0_seedTab p_1_1_0_0_0_seedRun]
  decide +kernel

private def p_1_1_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_1_1_0_0_0_pointTab (i : ℕ) : Mass := p_1_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 2) i k = p_1_1_0_0_0_pointTab i k :=
  running_eq_table 21 (p_1_1_0_0_0.cutWeight 2) p_1_1_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_1_1_0_0_0_pointLimit_eq : p_1_1_0_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_1_1_0_0_0.cutWeight 2) (fun _ => p_1_1_0_0_0.initialMass) p_1_1_0_0_0_pointTab p_1_1_0_0_0_pointRun]
  decide +kernel

private def p_1_1_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2165975421120, 113738658576, 29364592152, 146795968],
  ![2165975421120, 113738658576, 29364592152, 226039513],
  ![2165975421120, 116389577200, 29364592152, 347428440],
  ![2165975421120, 116389577200, 29364592152, 482182482],
  ![2165975421120, 116389577200, 29364592152, 760916200],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 214837572060, 41979787680, 1264538160],
  ![2196137728112, 214837572060, 41979787680, 1880605120],
  ![2196137728112, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_1_1_0_0_0_chTab (i : ℕ) : Mass := p_1_1_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_1_1_0_0_0.chargedWeight i k = p_1_1_0_0_0_chTab i k :=
  running_eq_table 21 p_1_1_0_0_0.chargedWeight p_1_1_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_1_1_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 113738658576), (125921, 0), (60692, 2650918624), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(791460, 29364592152), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3744071504), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_1_1_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_1_1_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (18476253422725680565 / 925074009882624 : ℚ), 113738658576⟩,
  ⟨173695, (25531792896100453813 / 925074009882624 : ℚ), 113738658576⟩,
  ⟨394190, 152732, (223367445355553059957 / 1188249132 : ℚ)⟩,
  ⟨548580, 164278, (355508717223226602613 / 1188249132 : ℚ)⟩,
  ⟨617404, 164278, (419176010879388316789 / 1188249132 : ℚ)⟩,
  ⟨622088, 164278, (423509057541678527605 / 1188249132 : ℚ)⟩,
  ⟨682545, 164278, (479436256957152326773 / 1188249132 : ℚ)⟩,
  ⟨708069, 164997, (502382717772290815093 / 1188249132 : ℚ)⟩,
  ⟨725383, 164997, (518399449179398567029 / 1188249132 : ℚ)⟩,
  ⟨742422, 164997, (534161785233788597365 / 1188249132 : ℚ)⟩,
  ⟨743750, 164997, (535390283518912722037 / 1188249132 : ℚ)⟩,
  ⟨(3762968534 / 5043 : ℚ), 164997, (301254843685092148198423 / 665815596964 : ℚ)⟩,
  ⟨791460, 167159, (577525554521046479989 / 1188249132 : ℚ)⟩
]
private theorem p_1_1_0_0_0_pointwise : p_1_1_0_0_0.Pointwise :=
  pointwise_of_checked p_1_1_0_0_0 p_1_1_0_0_0_chTab p_1_1_0_0_0_chRun p_1_1_0_0_0_frame p_1_1_0_0_0_v0 p_1_1_0_0_0_rest 115292384418156278
    (by decide +kernel) (by decide +kernel) (by rw [p_1_1_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_1_1_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_1_1_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_1_1_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_1_1_0_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_1_1_0_0_0_valid : p_1_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_1_1_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_1_1_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_1_1_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_1_1_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_1_1_0_0_0

section Prof_p_1_1_1_0_0
def p_1_1_1_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 170654, 781485, 4042720],
    ![8316, 125921, 625392, 3654180],
    ![3993, 60692, 617765, 3654180],
    ![3576, 50105, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [267586853, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1356026, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 169038149565052015
  prefixCap := 170772958663356206
  degCap := 302
  widCap := 5120

private def p_1_1_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 382, 109, 0],
  ![8040, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_1_1_1_0_0_seedTab (i : ℕ) : Mass := p_1_1_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 0) i k = p_1_1_1_0_0_seedTab i k :=
  running_eq_table 21 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_1_1_1_0_0_seedLimit_eq : p_1_1_1_0_0.seedLimit = 645004573 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0.history p_1_1_1_0_0_seedTab p_1_1_1_0_0_seedRun]
  decide +kernel

private def p_1_1_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_1_1_1_0_0_pointTab (i : ℕ) : Mass := p_1_1_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 2) i k = p_1_1_1_0_0_pointTab i k :=
  running_eq_table 21 (p_1_1_1_0_0.cutWeight 2) p_1_1_1_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_1_1_1_0_0_pointLimit_eq : p_1_1_1_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_1_1_1_0_0.cutWeight 2) (fun _ => p_1_1_1_0_0.initialMass) p_1_1_1_0_0_pointTab p_1_1_1_0_0_pointRun]
  decide +kernel

private def p_1_1_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2151398298120, 113120626886, 29166966977, 147806834],
  ![2151398298120, 113120626886, 29166966977, 226039513],
  ![2151398298120, 116389577200, 29166966977, 347428440],
  ![2151398298120, 116389577200, 29166966977, 482182482],
  ![2151398298120, 116389577200, 29166966977, 760916200],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 214837572060, 41979787680, 1264538160],
  ![2196137728112, 214837572060, 41979787680, 1880605120],
  ![2196137728112, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_1_1_1_0_0_chTab (i : ℕ) : Mass := p_1_1_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_1_1_1_0_0.chargedWeight i k = p_1_1_1_0_0_chTab i k :=
  running_eq_table 21 p_1_1_1_0_0.chargedWeight p_1_1_1_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_1_1_1_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 113120626886), (125921, 0), (60692, 3268950314), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(781485, 29166966977), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3941696679), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_1_1_1_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_1_1_1_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (9983015793337499245 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨163720, (17038555266712272493 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨384215, 150832, (215897472725750871157 / 1188249132 : ℚ)⟩,
  ⟨538605, 162378, (348038744593424413813 / 1188249132 : ℚ)⟩,
  ⟨607429, 162378, (411706038249586127989 / 1188249132 : ℚ)⟩,
  ⟨612113, 162378, (416039084911876338805 / 1188249132 : ℚ)⟩,
  ⟨672570, 162378, (471966284327350137973 / 1188249132 : ℚ)⟩,
  ⟨698094, 163097, (494912745142488626293 / 1188249132 : ℚ)⟩,
  ⟨715408, 163097, (510929476549596378229 / 1188249132 : ℚ)⟩,
  ⟨732447, 163097, (526691812603986408565 / 1188249132 : ℚ)⟩,
  ⟨733775, 163097, (527920310889110533237 / 1188249132 : ℚ)⟩,
  ⟨(3712664609 / 5043 : ℚ), 163097, (297069169021526321740823 / 665815596964 : ℚ)⟩,
  ⟨781485, 165259, (570055581891244291189 / 1188249132 : ℚ)⟩
]
private theorem p_1_1_1_0_0_pointwise : p_1_1_1_0_0.Pointwise :=
  pointwise_of_checked p_1_1_1_0_0 p_1_1_1_0_0_chTab p_1_1_1_0_0_chRun p_1_1_1_0_0_frame p_1_1_1_0_0_v0 p_1_1_1_0_0_rest 113170270604147189
    (by decide +kernel) (by decide +kernel) (by rw [p_1_1_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_1_1_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_1_1_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_1_1_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_1_1_1_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_1_1_1_0_0_valid : p_1_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_1_1_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_1_1_1_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_1_1_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_1_1_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_1_1_1_0_0

section Prof_p_2_0_0_0_0
def p_2_0_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 178974, 825165, 4485760],
    ![8316, 117713, 625392, 3305124],
    ![3993, 56756, 577589, 3305124],
    ![3576, 50105, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [262929957, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1379848, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 175060326503440778
  prefixCap := 176888226385340649
  degCap := 302
  widCap := 5120

private def p_2_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7176, 382, 109, 0],
  ![7176, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_2_0_0_0_0_seedTab (i : ℕ) : Mass := p_2_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_2_0_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_2_0_0_0_0.cutWeight 0) i k = p_2_0_0_0_0_seedTab i k :=
  running_eq_table 21 (p_2_0_0_0_0.cutWeight 0) p_2_0_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_2_0_0_0_0_seedLimit_eq : p_2_0_0_0_0.seedLimit = 641231549 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_2_0_0_0_0.cutWeight 0) p_2_0_0_0_0.history p_2_0_0_0_0_seedTab p_2_0_0_0_0_seedRun]
  decide +kernel

private def p_2_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7176, 491],
  ![0, 0, 7176, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_2_0_0_0_0_pointTab (i : ℕ) : Mass := p_2_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_2_0_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_2_0_0_0_0.cutWeight 2) i k = p_2_0_0_0_0_pointTab i k :=
  running_eq_table 21 (p_2_0_0_0_0.cutWeight 2) p_2_0_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_2_0_0_0_0_pointLimit_eq : p_2_0_0_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_2_0_0_0_0.cutWeight 2) (fun _ => p_2_0_0_0_0.initialMass) p_2_0_0_0_0_pointTab p_2_0_0_0_0_pointRun]
  decide +kernel

private def p_2_0_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1886785371432, 110341032822, 28659365313, 150403432],
  ![1886785371432, 110341032822, 28659365313, 239603473],
  ![1886785371432, 113202320942, 28659365313, 368668813],
  ![1886785371432, 113202320942, 28659365313, 482182482],
  ![1886785371432, 113202320942, 28659365313, 760916200],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 214837572060, 41979787680, 1264538160],
  ![2196137728112, 214837572060, 41979787680, 1880605120],
  ![2196137728112, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_2_0_0_0_0_chTab (i : ℕ) : Mass := p_2_0_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_2_0_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_2_0_0_0_0.chargedWeight i k = p_2_0_0_0_0_chTab i k :=
  running_eq_table 21 p_2_0_0_0_0.chargedWeight p_2_0_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_2_0_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 110341032822), (117713, 0), (56756, 2861288120), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(825165, 28659365313), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 4449298343), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_2_0_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_2_0_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (53693098778870868013 / 925074009882624 : ℚ), 110341032822⟩,
  ⟨247576, (97914411673289943085 / 925074009882624 : ℚ), 110341032822⟩,
  ⟨427895, 159152, (248608089715200455797 / 1188249132 : ℚ)⟩,
  ⟨582285, 170698, (380749361582873998453 / 1188249132 : ℚ)⟩,
  ⟨651109, 170698, (444416655239035712629 / 1188249132 : ℚ)⟩,
  ⟨655793, 170698, (448749701901325923445 / 1188249132 : ℚ)⟩,
  ⟨716250, 171417, (504011773103694115957 / 1188249132 : ℚ)⟩,
  ⟨741774, 171417, (527623362131938210933 / 1188249132 : ℚ)⟩,
  ⟨759088, 171417, (543640093539045962869 / 1188249132 : ℚ)⟩,
  ⟨776127, 171417, (559402429593435993205 / 1188249132 : ℚ)⟩,
  ⟨777455, 171417, (560630927878560117877 / 1188249132 : ℚ)⟩,
  ⟨(3932942849 / 5043 : ℚ), 171417, (315398018074614572334103 / 665815596964 : ℚ)⟩,
  ⟨825165, 173579, (602766198880693875829 / 1188249132 : ℚ)⟩
]
private theorem p_2_0_0_0_0_pointwise : p_2_0_0_0_0.Pointwise :=
  pointwise_of_checked p_2_0_0_0_0 p_2_0_0_0_0_chTab p_2_0_0_0_0_chRun p_2_0_0_0_0_frame p_2_0_0_0_0_v0 p_2_0_0_0_0_rest 122660421262574332
    (by decide +kernel) (by decide +kernel) (by rw [p_2_0_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_2_0_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_2_0_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_2_0_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_2_0_0_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_2_0_0_0_0_valid : p_2_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_2_0_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_0_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_2_0_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_2_0_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_2_0_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_2_0_0_0_0

section Prof_p_2_2_0_0_0
def p_2_2_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 178974, 825165, 4485760],
    ![8316, 105648, 625392, 3305124],
    ![3993, 50970, 518534, 2933806],
    ![3576, 50105, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [244414627, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1493991, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 169540902899810238
  prefixCap := 171368802781710109
  degCap := 302
  widCap := 5120

private def p_2_2_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5906, 382, 109, 0],
  ![5906, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_2_2_0_0_0_seedTab (i : ℕ) : Mass := p_2_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 0) i k = p_2_2_0_0_0_seedTab i k :=
  running_eq_table 21 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_2_2_0_0_0_seedLimit_eq : p_2_2_0_0_0.seedLimit = 624015357 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0.history p_2_2_0_0_0_seedTab p_2_2_0_0_0_seedRun]
  decide +kernel

private def p_2_2_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5906, 491],
  ![0, 0, 5906, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_2_2_0_0_0_pointTab (i : ℕ) : Mass := p_2_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 2) i k = p_2_2_0_0_0_pointTab i k :=
  running_eq_table 21 (p_2_2_0_0_0.cutWeight 2) p_2_2_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_2_2_0_0_0_pointLimit_eq : p_2_2_0_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_2_2_0_0_0.cutWeight 2) (fun _ => p_2_2_0_0_0.initialMass) p_2_2_0_0_0_pointTab p_2_2_0_0_0_pointRun]
  decide +kernel

private def p_2_2_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1443512787062, 102189898360, 26641194343, 162845019],
  ![1443512787062, 102189898360, 26641194343, 265921959],
  ![1569604536680, 108596423558, 26641194343, 401084289],
  ![1569604536680, 108596423558, 26641194343, 482182482],
  ![1569604536680, 108596423558, 26641194343, 760916200],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 214837572060, 41979787680, 1264538160],
  ![2196137728112, 214837572060, 41979787680, 1880605120],
  ![2196137728112, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_2_2_0_0_0_chTab (i : ℕ) : Mass := p_2_2_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_2_2_0_0_0.chargedWeight i k = p_2_2_0_0_0_chTab i k :=
  running_eq_table 21 p_2_2_0_0_0.chargedWeight p_2_2_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_2_2_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 102189898360), (105648, 0), (50970, 6406525198), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(825165, 26641194343), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 6467469313), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_2_2_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_2_2_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (63378677228157654997 / 925074009882624 : ℚ), 102189898360⟩,
  ⟨306631, 159152, (136429914980793939061 / 1188249132 : ℚ)⟩,
  ⟨427895, 159152, (248608089715200455797 / 1188249132 : ℚ)⟩,
  ⟨582285, 170698, (380749361582873998453 / 1188249132 : ℚ)⟩,
  ⟨651109, 170698, (444416655239035712629 / 1188249132 : ℚ)⟩,
  ⟨655793, 170698, (448749701901325923445 / 1188249132 : ℚ)⟩,
  ⟨716250, 171417, (504011773103694115957 / 1188249132 : ℚ)⟩,
  ⟨741774, 171417, (527623362131938210933 / 1188249132 : ℚ)⟩,
  ⟨759088, 171417, (543640093539045962869 / 1188249132 : ℚ)⟩,
  ⟨776127, 171417, (559402429593435993205 / 1188249132 : ℚ)⟩,
  ⟨777455, 171417, (560630927878560117877 / 1188249132 : ℚ)⟩,
  ⟨(3932942849 / 5043 : ℚ), 171417, (315398018074614572334103 / 665815596964 : ℚ)⟩,
  ⟨825165, 173579, (602766198880693875829 / 1188249132 : ℚ)⟩
]
private theorem p_2_2_0_0_0_pointwise : p_2_2_0_0_0.Pointwise :=
  pointwise_of_checked p_2_2_0_0_0 p_2_2_0_0_0_chTab p_2_2_0_0_0_chRun p_2_2_0_0_0_frame p_2_2_0_0_0_v0 p_2_2_0_0_0_rest 122660421262574332
    (by decide +kernel) (by decide +kernel) (by rw [p_2_2_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_2_2_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_2_2_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_2_2_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_2_2_0_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_2_2_0_0_0_valid : p_2_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_2_2_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_2_2_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_2_2_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_2_2_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_2_2_0_0_0

section Prof_p_2_2_2_0_0
def p_2_2_2_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 178974, 825165, 4485760],
    ![8316, 97734, 625392, 3305124],
    ![3993, 47176, 479799, 2520013],
    ![3576, 47176, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [232270320, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1593831, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 166494932197535126
  prefixCap := 168322832079434997
  degCap := 302
  widCap := 5120

private def p_2_2_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5073, 382, 109, 0],
  ![5073, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_2_2_2_0_0_seedTab (i : ℕ) : Mass := p_2_2_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 0) i k = p_2_2_2_0_0_seedTab i k :=
  running_eq_table 21 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_2_2_2_0_0_seedLimit_eq : p_2_2_2_0_0.seedLimit = 612723311 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0.history p_2_2_2_0_0_seedTab p_2_2_2_0_0_seedRun]
  decide +kernel

private def p_2_2_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5073, 491],
  ![0, 0, 5073, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_2_2_2_0_0_pointTab (i : ℕ) : Mass := p_2_2_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 2) i k = p_2_2_2_0_0_pointTab i k :=
  running_eq_table 21 (p_2_2_2_0_0.cutWeight 2) p_2_2_2_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_2_2_2_0_0_pointLimit_eq : p_2_2_2_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_2_2_2_0_0.cutWeight 2) (fun _ => p_2_2_2_0_0.initialMass) p_2_2_2_0_0_pointTab p_2_2_2_0_0_pointRun]
  decide +kernel

private def p_2_2_2_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1178307333360, 96812766903, 25317464880, 173727579],
  ![1178307333360, 96812766903, 25317464880, 283953066],
  ![1484779059646, 105816680232, 25317464880, 425979308],
  ![1484779059646, 105816680232, 25317464880, 489174791],
  ![1484779059646, 105816680232, 25317464880, 760916200],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 214837572060, 41979787680, 1264538160],
  ![2196137728112, 214837572060, 41979787680, 1880605120],
  ![2196137728112, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_2_2_2_0_0_chTab (i : ℕ) : Mass := p_2_2_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_2_2_2_0_0.chargedWeight i k = p_2_2_2_0_0_chTab i k :=
  running_eq_table 21 p_2_2_2_0_0.chargedWeight p_2_2_2_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_2_2_2_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 96812766903), (97734, 0), (47176, 9003913329), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(825165, 25317464880), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 7791198776), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_2_2_2_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_2_2_2_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (69768049014587800321 / 925074009882624 : ℚ), 96812766903⟩,
  ⟨345366, 159152, (172262656753597379701 / 1188249132 : ℚ)⟩,
  ⟨427895, 159152, (248608089715200455797 / 1188249132 : ℚ)⟩,
  ⟨582285, 170698, (380749361582873998453 / 1188249132 : ℚ)⟩,
  ⟨651109, 170698, (444416655239035712629 / 1188249132 : ℚ)⟩,
  ⟨655793, 170698, (448749701901325923445 / 1188249132 : ℚ)⟩,
  ⟨716250, 171417, (504011773103694115957 / 1188249132 : ℚ)⟩,
  ⟨741774, 171417, (527623362131938210933 / 1188249132 : ℚ)⟩,
  ⟨759088, 171417, (543640093539045962869 / 1188249132 : ℚ)⟩,
  ⟨776127, 171417, (559402429593435993205 / 1188249132 : ℚ)⟩,
  ⟨777455, 171417, (560630927878560117877 / 1188249132 : ℚ)⟩,
  ⟨(3932942849 / 5043 : ℚ), 171417, (315398018074614572334103 / 665815596964 : ℚ)⟩,
  ⟨825165, 173579, (602766198880693875829 / 1188249132 : ℚ)⟩
]
private theorem p_2_2_2_0_0_pointwise : p_2_2_2_0_0.Pointwise :=
  pointwise_of_checked p_2_2_2_0_0 p_2_2_2_0_0_chTab p_2_2_2_0_0_chRun p_2_2_2_0_0_frame p_2_2_2_0_0_v0 p_2_2_2_0_0_rest 122660421262574332
    (by decide +kernel) (by decide +kernel) (by rw [p_2_2_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_2_2_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_2_2_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_2_2_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_2_2_2_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_2_2_2_0_0_valid : p_2_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_2_2_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_2_2_2_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_2_2_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_2_2_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_2_2_2_0_0

section Prof_p_3_0_0_0_0
def p_3_0_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 176554, 812460, 4356895],
    ![8316, 117713, 625392, 3305124],
    ![3993, 56756, 577589, 3305124],
    ![3576, 50105, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [260620672, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1391661, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 172010797657233784
  prefixCap := 173811620652558950
  degCap := 302
  widCap := 5120

private def p_3_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7176, 382, 109, 0],
  ![7176, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_3_0_0_0_0_seedTab (i : ℕ) : Mass := p_3_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_0_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_0_0_0_0.cutWeight 0) i k = p_3_0_0_0_0_seedTab i k :=
  running_eq_table 21 (p_3_0_0_0_0.cutWeight 0) p_3_0_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_0_0_0_0_seedLimit_eq : p_3_0_0_0_0.seedLimit = 638922264 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_0_0_0_0.cutWeight 0) p_3_0_0_0_0.history p_3_0_0_0_0_seedTab p_3_0_0_0_0_seedRun]
  decide +kernel

private def p_3_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7176, 491],
  ![0, 0, 7176, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_3_0_0_0_0_pointTab (i : ℕ) : Mass := p_3_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_0_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_0_0_0_0.cutWeight 2) i k = p_3_0_0_0_0_pointTab i k :=
  running_eq_table 21 (p_3_0_0_0_0.cutWeight 2) p_3_0_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_0_0_0_0_pointLimit_eq : p_3_0_0_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_0_0_0_0.cutWeight 2) (fun _ => p_3_0_0_0_0.initialMass) p_3_0_0_0_0_pointTab p_3_0_0_0_0_pointRun]
  decide +kernel

private def p_3_0_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1870213942272, 109543656040, 28407653248, 151691049],
  ![1870213942272, 109543656040, 28407653248, 239603473],
  ![1870213942272, 113202320942, 28407653248, 368668813],
  ![1870213942272, 113202320942, 28407653248, 482182482],
  ![1870213942272, 113202320942, 28407653248, 760916200],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 214837572060, 41979787680, 1264538160],
  ![2196137728112, 214837572060, 41979787680, 1880605120],
  ![2196137728112, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_3_0_0_0_0_chTab (i : ℕ) : Mass := p_3_0_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_0_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_0_0_0_0.chargedWeight i k = p_3_0_0_0_0_chTab i k :=
  running_eq_table 21 p_3_0_0_0_0.chargedWeight p_3_0_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_3_0_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 109543656040), (117713, 0), (56756, 3658664902), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(812460, 28407653248), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 4701010408), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_3_0_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_3_0_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (42887515752400583317 / 925074009882624 : ℚ), 109543656040⟩,
  ⟨234871, (87108828646819658389 / 925074009882624 : ℚ), 109543656040⟩,
  ⟨415190, 156732, (239093703523557667957 / 1188249132 : ℚ)⟩,
  ⟨569580, 168278, (371234975391231210613 / 1188249132 : ℚ)⟩,
  ⟨638404, 168278, (434902269047392924789 / 1188249132 : ℚ)⟩,
  ⟨643088, 168278, (439235315709683135605 / 1188249132 : ℚ)⟩,
  ⟨703545, 168997, (494497386912051328117 / 1188249132 : ℚ)⟩,
  ⟨729069, 168997, (518108975940295423093 / 1188249132 : ℚ)⟩,
  ⟨746383, 168997, (534125707347403175029 / 1188249132 : ℚ)⟩,
  ⟨763422, 168997, (549888043401793205365 / 1188249132 : ℚ)⟩,
  ⟨764750, 168997, (551116541686917330037 / 1188249132 : ℚ)⟩,
  ⟨(3868871534 / 5043 : ℚ), 168997, (310066790345230730214423 / 665815596964 : ℚ)⟩,
  ⟨812460, 171159, (593251812689051087989 / 1188249132 : ℚ)⟩
]
private theorem p_3_0_0_0_0_pointwise : p_3_0_0_0_0.Pointwise :=
  pointwise_of_checked p_3_0_0_0_0 p_3_0_0_0_0_chTab p_3_0_0_0_0_chRun p_3_0_0_0_0_frame p_3_0_0_0_0_v0 p_3_0_0_0_0_rest 119847265029333756
    (by decide +kernel) (by decide +kernel) (by rw [p_3_0_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_0_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_0_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_0_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_0_0_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_3_0_0_0_0_valid : p_3_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_0_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_0_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_3_0_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_3_0_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_0_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_0_0_0_0

section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 172554, 791460, 4143895],
    ![8316, 117713, 625392, 3305124],
    ![3993, 56756, 577589, 3305124],
    ![3576, 50105, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [256803672, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1411186, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 167064490866821781
  prefixCap := 168820558677725947
  degCap := 302
  widCap := 5120

private def p_3_1_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7176, 382, 109, 0],
  ![7176, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := p_3_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k :=
  running_eq_table 21 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = 635105264 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]
  decide +kernel

private def p_3_1_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7176, 491],
  ![0, 0, 7176, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := p_3_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k :=
  running_eq_table 21 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]
  decide +kernel

private def p_3_1_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1842823150272, 108225673440, 27991600248, 153819274],
  ![1842823150272, 108225673440, 27991600248, 239603473],
  ![1842823150272, 113202320942, 27991600248, 368668813],
  ![1842823150272, 113202320942, 27991600248, 482182482],
  ![1842823150272, 113202320942, 27991600248, 760916200],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 214837572060, 41979787680, 1264538160],
  ![2196137728112, 214837572060, 41979787680, 1880605120],
  ![2196137728112, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_3_1_0_0_0_chTab (i : ℕ) : Mass := p_3_1_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_1_0_0_0.chargedWeight i k = p_3_1_0_0_0_chTab i k :=
  running_eq_table 21 p_3_1_0_0_0.chargedWeight p_3_1_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_3_1_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 108225673440), (117713, 0), (56756, 4976647502), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(791460, 27991600248), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 5117063408), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_3_1_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_3_1_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (25027053225306582517 / 925074009882624 : ℚ), 108225673440⟩,
  ⟨213871, (69248366119725657589 / 925074009882624 : ℚ), 108225673440⟩,
  ⟨394190, 152732, (223367445355553059957 / 1188249132 : ℚ)⟩,
  ⟨548580, 164278, (355508717223226602613 / 1188249132 : ℚ)⟩,
  ⟨617404, 164278, (419176010879388316789 / 1188249132 : ℚ)⟩,
  ⟨622088, 164278, (423509057541678527605 / 1188249132 : ℚ)⟩,
  ⟨682545, 164278, (479436256957152326773 / 1188249132 : ℚ)⟩,
  ⟨708069, 164997, (502382717772290815093 / 1188249132 : ℚ)⟩,
  ⟨725383, 164997, (518399449179398567029 / 1188249132 : ℚ)⟩,
  ⟨742422, 164997, (534161785233788597365 / 1188249132 : ℚ)⟩,
  ⟨743750, 164997, (535390283518912722037 / 1188249132 : ℚ)⟩,
  ⟨(3762968534 / 5043 : ℚ), 164997, (301254843685092148198423 / 665815596964 : ℚ)⟩,
  ⟨791460, 167159, (577525554521046479989 / 1188249132 : ℚ)⟩
]
private theorem p_3_1_0_0_0_pointwise : p_3_1_0_0_0.Pointwise :=
  pointwise_of_checked p_3_1_0_0_0 p_3_1_0_0_0_chTab p_3_1_0_0_0_chRun p_3_1_0_0_0_frame p_3_1_0_0_0_v0 p_3_1_0_0_0_rest 115292384418156278
    (by decide +kernel) (by decide +kernel) (by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_1_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_1_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_1_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_1_0_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_1_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_3_1_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_3_1_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_1_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_1_0_0_0

section Prof_p_3_1_1_0_0
def p_3_1_1_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 170654, 781485, 4042720],
    ![8316, 117713, 625392, 3305124],
    ![3993, 56756, 577589, 3305124],
    ![3576, 50105, 397270, 2377864],
    ![2448, 34278, 242880, 1437132],
    ![1403, 19822, 174056, 1057230],
    ![1403, 19822, 174056, 1057230],
    ![1348, 19822, 169372, 1057230],
    ![1098, 13051, 108915, 570705],
    ![692, 8276, 83391, 411614],
    ![497, 8276, 83391, 411614],
    ![497, 8276, 83391, 363928],
    ![457, 8276, 83391, 363928],
    ![457, 7557, 66077, 309360],
    ![302, 7557, 66077, 309360],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [254990597, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1420460, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 164756131985859603
  prefixCap := 166490941084163794
  degCap := 302
  widCap := 5120

private def p_3_1_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7176, 382, 109, 0],
  ![7176, 382, 109, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![10414, 544, 157, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1088, 314, 0],
  ![20828, 1305, 368, 0],
  ![20828, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![38396, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![76792, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_3_1_1_0_0_seedTab (i : ℕ) : Mass := p_3_1_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_1_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_1_1_0_0.cutWeight 0) i k = p_3_1_1_0_0_seedTab i k :=
  running_eq_table 21 (p_3_1_1_0_0.cutWeight 0) p_3_1_1_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_1_1_0_0_seedLimit_eq : p_3_1_1_0_0.seedLimit = 633292189 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_1_1_0_0.cutWeight 0) p_3_1_1_0_0.history p_3_1_1_0_0_seedTab p_3_1_1_0_0_seedRun]
  decide +kernel

private def p_3_1_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7176, 491],
  ![0, 0, 7176, 491],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 10414, 701],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1402],
  ![0, 0, 20828, 1673],
  ![0, 0, 20828, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 38396, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 76792, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_3_1_1_0_0_pointTab (i : ℕ) : Mass := p_3_1_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_1_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_1_1_0_0.cutWeight 2) i k = p_3_1_1_0_0_pointTab i k :=
  running_eq_table 21 (p_3_1_1_0_0.cutWeight 2) p_3_1_1_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_1_1_0_0_pointLimit_eq : p_3_1_1_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_1_1_0_0.cutWeight 2) (fun _ => p_3_1_1_0_0.initialMass) p_3_1_1_0_0_pointTab p_3_1_1_0_0_pointRun]
  decide +kernel

private def p_3_1_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1829812524072, 107599629014, 27793975073, 154830140],
  ![1829812524072, 107599629014, 27793975073, 239603473],
  ![1829812524072, 113202320942, 27793975073, 368668813],
  ![1829812524072, 113202320942, 27793975073, 482182482],
  ![1829812524072, 113202320942, 27793975073, 760916200],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 192532602644, 33108663656, 1173084846],
  ![2196137728112, 214837572060, 41979787680, 1264538160],
  ![2196137728112, 214837572060, 41979787680, 1880605120],
  ![2196137728112, 279345589776, 41979787680, 2358593696],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2846421856],
  ![3918655367408, 414867350996, 75115385728, 2894125696],
  ![5317634892895, 478929049280, 75115385728, 3127443237],
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def p_3_1_1_0_0_chTab (i : ℕ) : Mass := p_3_1_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_1_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_1_1_0_0.chargedWeight i k = p_3_1_1_0_0_chTab i k :=
  running_eq_table 21 p_3_1_1_0_0.chargedWeight p_3_1_1_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_3_1_1_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 107599629014), (117713, 0), (56756, 5602691928), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(781485, 27793975073), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 5314688583), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_3_1_1_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_3_1_1_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (16543336722515346349 / 925074009882624 : ℚ), 107599629014⟩,
  ⟨203896, (60764649616934421421 / 925074009882624 : ℚ), 107599629014⟩,
  ⟨384215, 150832, (215897472725750871157 / 1188249132 : ℚ)⟩,
  ⟨538605, 162378, (348038744593424413813 / 1188249132 : ℚ)⟩,
  ⟨607429, 162378, (411706038249586127989 / 1188249132 : ℚ)⟩,
  ⟨612113, 162378, (416039084911876338805 / 1188249132 : ℚ)⟩,
  ⟨672570, 162378, (471966284327350137973 / 1188249132 : ℚ)⟩,
  ⟨698094, 163097, (494912745142488626293 / 1188249132 : ℚ)⟩,
  ⟨715408, 163097, (510929476549596378229 / 1188249132 : ℚ)⟩,
  ⟨732447, 163097, (526691812603986408565 / 1188249132 : ℚ)⟩,
  ⟨733775, 163097, (527920310889110533237 / 1188249132 : ℚ)⟩,
  ⟨(3712664609 / 5043 : ℚ), 163097, (297069169021526321740823 / 665815596964 : ℚ)⟩,
  ⟨781485, 165259, (570055581891244291189 / 1188249132 : ℚ)⟩
]
private theorem p_3_1_1_0_0_pointwise : p_3_1_1_0_0.Pointwise :=
  pointwise_of_checked p_3_1_1_0_0 p_3_1_1_0_0_chTab p_3_1_1_0_0_chRun p_3_1_1_0_0_frame p_3_1_1_0_0_v0 p_3_1_1_0_0_rest 113170270604147189
    (by decide +kernel) (by decide +kernel) (by rw [p_3_1_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_1_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_1_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_1_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_1_1_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 8 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

theorem p_3_1_1_0_0_valid : p_3_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_1_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_3_1_1_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_3_1_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_1_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_1_1_0_0

end
end Koala6972.Band2283.WideProfiles
