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

section Prof_p_3_2_0_0_0
def p_3_2_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 176554, 812460, 4356895],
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
  degreeRates := [242105342, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1512976, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 166564559525477297
  prefixCap := 168365382520802463
  degCap := 302
  widCap := 5120

private def p_3_2_0_0_0_seedTabList : List Mass := [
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
private def p_3_2_0_0_0_seedTab (i : ℕ) : Mass := p_3_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_2_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_2_0_0_0.cutWeight 0) i k = p_3_2_0_0_0_seedTab i k :=
  running_eq_table 21 (p_3_2_0_0_0.cutWeight 0) p_3_2_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_2_0_0_0_seedLimit_eq : p_3_2_0_0_0.seedLimit = 621706072 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_2_0_0_0.cutWeight 0) p_3_2_0_0_0.history p_3_2_0_0_0_seedTab p_3_2_0_0_0_seedRun]
  decide +kernel

private def p_3_2_0_0_0_pointTabList : List Mass := [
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
private def p_3_2_0_0_0_pointTab (i : ℕ) : Mass := p_3_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_2_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_2_0_0_0.cutWeight 2) i k = p_3_2_0_0_0_pointTab i k :=
  running_eq_table 21 (p_3_2_0_0_0.cutWeight 2) p_3_2_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_2_0_0_0_pointLimit_eq : p_3_2_0_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_2_0_0_0.cutWeight 2) (fun _ => p_3_2_0_0_0.initialMass) p_3_2_0_0_0_pointTab p_3_2_0_0_0_pointRun]
  decide +kernel

private def p_3_2_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1429874149852, 101419876900, 26389482278, 164914384],
  ![1429874149852, 101419876900, 26389482278, 265921959],
  ![1569604536680, 108596423558, 26389482278, 401084289],
  ![1569604536680, 108596423558, 26389482278, 482182482],
  ![1569604536680, 108596423558, 26389482278, 760916200],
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
private def p_3_2_0_0_0_chTab (i : ℕ) : Mass := p_3_2_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_2_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_2_0_0_0.chargedWeight i k = p_3_2_0_0_0_chTab i k :=
  running_eq_table 21 p_3_2_0_0_0.chargedWeight p_3_2_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_3_2_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 101419876900), (105648, 0), (50970, 7176546658), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(812460, 26389482278), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 6719181378), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_3_2_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_3_2_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (52540589264065289797 / 925074009882624 : ℚ), 101419876900⟩,
  ⟨293926, (142864622474976724333 / 925074009882624 : ℚ), 108596423558⟩,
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
private theorem p_3_2_0_0_0_pointwise : p_3_2_0_0_0.Pointwise :=
  pointwise_of_checked p_3_2_0_0_0 p_3_2_0_0_0_chTab p_3_2_0_0_0_chRun p_3_2_0_0_0_frame p_3_2_0_0_0_v0 p_3_2_0_0_0_rest 119847265029333756
    (by decide +kernel) (by decide +kernel) (by rw [p_3_2_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_2_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_2_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_2_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_2_0_0_0.history (i.val + 1) k := by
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

theorem p_3_2_0_0_0_valid : p_3_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_2_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_2_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_3_2_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_3_2_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_2_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_2_0_0_0

section Prof_p_3_2_2_0_0
def p_3_2_2_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 176554, 812460, 4356895],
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
  degreeRates := [229961035, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1612816, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 163537550035919115
  prefixCap := 165338373031244281
  degCap := 302
  widCap := 5120

private def p_3_2_2_0_0_seedTabList : List Mass := [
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
private def p_3_2_2_0_0_seedTab (i : ℕ) : Mass := p_3_2_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_2_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_2_2_0_0.cutWeight 0) i k = p_3_2_2_0_0_seedTab i k :=
  running_eq_table 21 (p_3_2_2_0_0.cutWeight 0) p_3_2_2_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_2_2_0_0_seedLimit_eq : p_3_2_2_0_0.seedLimit = 610414026 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_2_2_0_0.cutWeight 0) p_3_2_2_0_0.history p_3_2_2_0_0_seedTab p_3_2_2_0_0_seedRun]
  decide +kernel

private def p_3_2_2_0_0_pointTabList : List Mass := [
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
private def p_3_2_2_0_0_pointTab (i : ℕ) : Mass := p_3_2_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_2_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_2_2_0_0.cutWeight 2) i k = p_3_2_2_0_0_pointTab i k :=
  running_eq_table 21 (p_3_2_2_0_0.cutWeight 2) p_3_2_2_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_2_2_0_0_pointLimit_eq : p_3_2_2_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_2_2_0_0.cutWeight 2) (fun _ => p_3_2_2_0_0.initialMass) p_3_2_2_0_0_pointTab p_3_2_2_0_0_pointRun]
  decide +kernel

private def p_3_2_2_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1166592330555, 96026930938, 25065752815, 175796944],
  ![1166592330555, 96026930938, 25065752815, 283953066],
  ![1484779059646, 105816680232, 25065752815, 425979308],
  ![1484779059646, 105816680232, 25065752815, 489174791],
  ![1484779059646, 105816680232, 25065752815, 760916200],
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
private def p_3_2_2_0_0_chTab (i : ℕ) : Mass := p_3_2_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_2_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_2_2_0_0.chargedWeight i k = p_3_2_2_0_0_chTab i k :=
  running_eq_table 21 p_3_2_2_0_0.chargedWeight p_3_2_2_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_3_2_2_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 96026930938), (97734, 0), (47176, 9789749294), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(812460, 25065752815), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 8042910841), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_3_2_2_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_3_2_2_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (58948752622334694781 / 925074009882624 : ℚ), 96026930938⟩,
  ⟨332661, 156732, (162748270561954591861 / 1188249132 : ℚ)⟩,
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
private theorem p_3_2_2_0_0_pointwise : p_3_2_2_0_0.Pointwise :=
  pointwise_of_checked p_3_2_2_0_0 p_3_2_2_0_0_chTab p_3_2_2_0_0_chRun p_3_2_2_0_0_frame p_3_2_2_0_0_v0 p_3_2_2_0_0_rest 119847265029333756
    (by decide +kernel) (by decide +kernel) (by rw [p_3_2_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_2_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_2_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_2_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_2_2_0_0.history (i.val + 1) k := by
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

theorem p_3_2_2_0_0_valid : p_3_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_2_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_2_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_3_2_2_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_3_2_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_2_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_2_2_0_0

section Prof_p_3_3_0_0_0
def p_3_3_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 172554, 791460, 4143895],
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
  degreeRates := [238288342, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1544356, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 161738778759422639
  prefixCap := 163494846570326805
  degCap := 302
  widCap := 5120

private def p_3_3_0_0_0_seedTabList : List Mass := [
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
private def p_3_3_0_0_0_seedTab (i : ℕ) : Mass := p_3_3_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_3_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_0_0_0.cutWeight 0) i k = p_3_3_0_0_0_seedTab i k :=
  running_eq_table 21 (p_3_3_0_0_0.cutWeight 0) p_3_3_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_3_0_0_0_seedLimit_eq : p_3_3_0_0_0.seedLimit = 617889072 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_0_0_0.cutWeight 0) p_3_3_0_0_0.history p_3_3_0_0_0_seedTab p_3_3_0_0_0_seedRun]
  decide +kernel

private def p_3_3_0_0_0_pointTabList : List Mass := [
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
private def p_3_3_0_0_0_pointTab (i : ℕ) : Mass := p_3_3_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_3_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_0_0_0.cutWeight 2) i k = p_3_3_0_0_0_pointTab i k :=
  running_eq_table 21 (p_3_3_0_0_0.cutWeight 2) p_3_3_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_3_0_0_0_pointLimit_eq : p_3_3_0_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_0_0_0.cutWeight 2) (fun _ => p_3_3_0_0_0.initialMass) p_3_3_0_0_0_pointTab p_3_3_0_0_0_pointRun]
  decide +kernel

private def p_3_3_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1407330947852, 100147113180, 25973429278, 168334804],
  ![1407330947852, 100147113180, 25973429278, 265921959],
  ![1569604536680, 108596423558, 25973429278, 401084289],
  ![1569604536680, 108596423558, 25973429278, 482182482],
  ![1569604536680, 108596423558, 25973429278, 760916200],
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
private def p_3_3_0_0_0_chTab (i : ℕ) : Mass := p_3_3_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_3_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_3_0_0_0.chargedWeight i k = p_3_3_0_0_0_chTab i k :=
  running_eq_table 21 p_3_3_0_0_0.chargedWeight p_3_3_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_3_3_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 100147113180), (105648, 0), (50970, 8449310378), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(791460, 25973429278), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 7135234378), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_3_3_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_3_3_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (34626395442061276837 / 925074009882624 : ℚ), 100147113180⟩,
  ⟨272926, (123438068267441620333 / 925074009882624 : ℚ), 108596423558⟩,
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
private theorem p_3_3_0_0_0_pointwise : p_3_3_0_0_0.Pointwise :=
  pointwise_of_checked p_3_3_0_0_0 p_3_3_0_0_0_chTab p_3_3_0_0_0_chRun p_3_3_0_0_0_frame p_3_3_0_0_0_v0 p_3_3_0_0_0_rest 115292384418156278
    (by decide +kernel) (by decide +kernel) (by rw [p_3_3_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_3_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_3_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_3_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_3_0_0_0.history (i.val + 1) k := by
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

theorem p_3_3_0_0_0_valid : p_3_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_3_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_3_3_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_3_3_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_3_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_3_0_0_0

section Prof_p_3_3_1_0_0
def p_3_3_1_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 170654, 781485, 4042720],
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
  degreeRates := [236475267, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1559262, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 159487476972080459
  prefixCap := 161222286070384650
  degCap := 302
  widCap := 5120

private def p_3_3_1_0_0_seedTabList : List Mass := [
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
private def p_3_3_1_0_0_seedTab (i : ℕ) : Mass := p_3_3_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_3_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_1_0_0.cutWeight 0) i k = p_3_3_1_0_0_seedTab i k :=
  running_eq_table 21 (p_3_3_1_0_0.cutWeight 0) p_3_3_1_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_3_1_0_0_seedLimit_eq : p_3_3_1_0_0.seedLimit = 616075997 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_1_0_0.cutWeight 0) p_3_3_1_0_0.history p_3_3_1_0_0_seedTab p_3_3_1_0_0_seedRun]
  decide +kernel

private def p_3_3_1_0_0_pointTabList : List Mass := [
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
private def p_3_3_1_0_0_pointTab (i : ℕ) : Mass := p_3_3_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_3_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_1_0_0.cutWeight 2) i k = p_3_3_1_0_0_pointTab i k :=
  running_eq_table 21 (p_3_3_1_0_0.cutWeight 2) p_3_3_1_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_3_1_0_0_pointLimit_eq : p_3_3_1_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_1_0_0.cutWeight 2) (fun _ => p_3_3_1_0_0.initialMass) p_3_3_1_0_0_pointTab p_3_3_1_0_0_pointRun]
  decide +kernel

private def p_3_3_1_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1396622926902, 99542553366, 25775804103, 169959558],
  ![1396622926902, 99542553366, 25775804103, 265921959],
  ![1569604536680, 108596423558, 25775804103, 401084289],
  ![1569604536680, 108596423558, 25775804103, 482182482],
  ![1569604536680, 108596423558, 25775804103, 760916200],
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
private def p_3_3_1_0_0_chTab (i : ℕ) : Mass := p_3_3_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_3_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_3_1_0_0.chargedWeight i k = p_3_3_1_0_0_chTab i k :=
  running_eq_table 21 p_3_3_1_0_0.chargedWeight p_3_3_1_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_3_3_1_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 99542553366), (105648, 0), (50970, 9053870192), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(781485, 25775804103), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 7332859553), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_3_3_1_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_3_3_1_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (26117149867709683885 / 925074009882624 : ℚ), 99542553366⟩,
  ⟨262951, (114210455018862445933 / 925074009882624 : ℚ), 108596423558⟩,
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
private theorem p_3_3_1_0_0_pointwise : p_3_3_1_0_0.Pointwise :=
  pointwise_of_checked p_3_3_1_0_0 p_3_3_1_0_0_chTab p_3_3_1_0_0_chRun p_3_3_1_0_0_frame p_3_3_1_0_0_v0 p_3_3_1_0_0_rest 113170270604147189
    (by decide +kernel) (by decide +kernel) (by rw [p_3_3_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_3_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_3_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_3_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_3_1_0_0.history (i.val + 1) k := by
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

theorem p_3_3_1_0_0_valid : p_3_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_3_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_3_3_1_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_3_3_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_3_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_3_1_0_0

section Prof_p_3_3_2_0_0
def p_3_3_2_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 172554, 791460, 4143895],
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
  degreeRates := [226144035, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1644196, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 158743110117330457
  prefixCap := 160499177928234623
  degCap := 302
  widCap := 5120

private def p_3_3_2_0_0_seedTabList : List Mass := [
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
private def p_3_3_2_0_0_seedTab (i : ℕ) : Mass := p_3_3_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 0) i k = p_3_3_2_0_0_seedTab i k :=
  running_eq_table 21 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_3_2_0_0_seedLimit_eq : p_3_3_2_0_0.seedLimit = 606597026 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0.history p_3_3_2_0_0_seedTab p_3_3_2_0_0_seedRun]
  decide +kernel

private def p_3_3_2_0_0_pointTabList : List Mass := [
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
private def p_3_3_2_0_0_pointTab (i : ℕ) : Mass := p_3_3_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 2) i k = p_3_3_2_0_0_pointTab i k :=
  running_eq_table 21 (p_3_3_2_0_0.cutWeight 2) p_3_3_2_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_3_2_0_0_pointLimit_eq : p_3_3_2_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_2_0_0.cutWeight 2) (fun _ => p_3_3_2_0_0.initialMass) p_3_3_2_0_0_pointTab p_3_3_2_0_0_pointRun]
  decide +kernel

private def p_3_3_2_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1147228689555, 94728027678, 24649699815, 179217364],
  ![1147228689555, 94728027678, 24649699815, 283953066],
  ![1484779059646, 105816680232, 24649699815, 425979308],
  ![1484779059646, 105816680232, 24649699815, 489174791],
  ![1484779059646, 105816680232, 24649699815, 760916200],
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
private def p_3_3_2_0_0_chTab (i : ℕ) : Mass := p_3_3_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_3_2_0_0.chargedWeight i k = p_3_3_2_0_0_chTab i k :=
  running_eq_table 21 p_3_3_2_0_0.chargedWeight p_3_3_2_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_3_3_2_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 94728027678), (97734, 0), (47176, 11088652554), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(791460, 24649699815), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 8458963841), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_3_3_2_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_3_3_2_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (41065619086046561101 / 925074009882624 : ℚ), 94728027678⟩,
  ⟨311661, 152732, (147022012393949983861 / 1188249132 : ℚ)⟩,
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
private theorem p_3_3_2_0_0_pointwise : p_3_3_2_0_0.Pointwise :=
  pointwise_of_checked p_3_3_2_0_0 p_3_3_2_0_0_chTab p_3_3_2_0_0_chRun p_3_3_2_0_0_frame p_3_3_2_0_0_v0 p_3_3_2_0_0_rest 115292384418156278
    (by decide +kernel) (by decide +kernel) (by rw [p_3_3_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_3_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_3_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_3_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_3_2_0_0.history (i.val + 1) k := by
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

theorem p_3_3_2_0_0_valid : p_3_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_3_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_3_3_2_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_3_3_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_3_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_3_2_0_0

section Prof_p_3_3_3_0_0
def p_3_3_3_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 170654, 781485, 4042720],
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
  degreeRates := [224330960, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1659101, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 156506695152136663
  prefixCap := 158241504250440854
  degCap := 302
  widCap := 5120

private def p_3_3_3_0_0_seedTabList : List Mass := [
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
private def p_3_3_3_0_0_seedTab (i : ℕ) : Mass := p_3_3_3_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 0) i k = p_3_3_3_0_0_seedTab i k :=
  running_eq_table 21 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_3_3_0_0_seedLimit_eq : p_3_3_3_0_0.seedLimit = 604783951 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0.history p_3_3_3_0_0_seedTab p_3_3_3_0_0_seedRun]
  decide +kernel

private def p_3_3_3_0_0_pointTabList : List Mass := [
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
private def p_3_3_3_0_0_pointTab (i : ℕ) : Mass := p_3_3_3_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 2) i k = p_3_3_3_0_0_pointTab i k :=
  running_eq_table 21 (p_3_3_3_0_0.cutWeight 2) p_3_3_3_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_3_3_3_0_0_pointLimit_eq : p_3_3_3_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_3_3_3_0_0.cutWeight 2) (fun _ => p_3_3_3_0_0.initialMass) p_3_3_3_0_0_pointTab p_3_3_3_0_0_pointRun]
  decide +kernel

private def p_3_3_3_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1138030960080, 94111046093, 24452074640, 180842009],
  ![1138030960080, 94111046093, 24452074640, 283953066],
  ![1484779059646, 105816680232, 24452074640, 425979308],
  ![1484779059646, 105816680232, 24452074640, 489174791],
  ![1484779059646, 105816680232, 24452074640, 760916200],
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
private def p_3_3_3_0_0_chTab (i : ℕ) : Mass := p_3_3_3_0_0_chTabList.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_3_3_3_0_0.chargedWeight i k = p_3_3_3_0_0_chTab i k :=
  running_eq_table 21 p_3_3_3_0_0.chargedWeight p_3_3_3_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_3_3_3_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 94111046093), (97734, 0), (47176, 11705634139), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(781485, 24452074640), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 8656589016), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_3_3_3_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_3_3_3_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (32571133670303620921 / 925074009882624 : ℚ), 94111046093⟩,
  ⟨301686, 150832, (139552039764147795061 / 1188249132 : ℚ)⟩,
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
private theorem p_3_3_3_0_0_pointwise : p_3_3_3_0_0.Pointwise :=
  pointwise_of_checked p_3_3_3_0_0 p_3_3_3_0_0_chTab p_3_3_3_0_0_chRun p_3_3_3_0_0_frame p_3_3_3_0_0_v0 p_3_3_3_0_0_rest 113170270604147189
    (by decide +kernel) (by decide +kernel) (by rw [p_3_3_3_0_0_seedLimit_eq]; decide +kernel)

private theorem p_3_3_3_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_3_3_3_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_3_3_3_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_3_3_3_0_0.history (i.val + 1) k := by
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

theorem p_3_3_3_0_0_valid : p_3_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_3_3_3_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_3_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_3_3_3_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_3_3_3_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_3_3_3_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_3_3_3_0_0

section Prof_p_12_12_12_0_0
def p_12_12_12_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 178974, 825165, 4485760],
    ![8316, 125921, 625392, 3654180],
    ![3993, 60692, 617765, 3654180],
    ![3576, 39189, 310783, 1510882],
    ![2448, 26836, 242880, 1218816],
    ![1403, 15560, 139308, 715716],
    ![1403, 15560, 139308, 715716],
    ![1348, 15560, 134487, 707281],
    ![1098, 10725, 107335, 466423],
    ![692, 6806, 68767, 315142],
    ![497, 6806, 68767, 315142],
    ![497, 6806, 68767, 268664],
    ![457, 6806, 68767, 268664],
    ![457, 6116, 56974, 234256],
    ![302, 6116, 56974, 234256],
    ![302, 5395, 49038, 234256],
    ![302, 5395, 49038, 234256],
    ![302, 5395, 49038, 234256],
    ![302, 5283, 47710, 234256],
    ![302, 5283, 47710, 234256],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [275526213, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 71611076, 116009972, 127652618, 127652618, 170205774, 187637679, 175453382]
  heightRates := [1315414, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5597585, 3374753, 3049322, 3049322, 2230739, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4967636416]
  lossCap := 179231306981645563
  prefixCap := 181059206863545434
  degCap := 302
  widCap := 5120

private def p_12_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 382, 109, 0],
  ![8040, 382, 109, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![13234, 1088, 314, 0],
  ![13234, 1088, 314, 0],
  ![13234, 1305, 368, 0],
  ![13234, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![30798, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![56255, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_12_12_12_0_0_seedTab (i : ℕ) : Mass := p_12_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 0) i k = p_12_12_12_0_0_seedTab i k :=
  running_eq_table 21 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_12_12_12_0_0_seedLimit_eq : p_12_12_12_0_0.seedLimit = 623374776 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0.history p_12_12_12_0_0_seedTab p_12_12_12_0_0_seedRun]
  decide +kernel

private def p_12_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 13234, 1402],
  ![0, 0, 13234, 1402],
  ![0, 0, 13234, 1673],
  ![0, 0, 13234, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 30798, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_12_12_12_0_0_pointTab (i : ℕ) : Mass := p_12_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 2) i k = p_12_12_12_0_0_pointTab i k :=
  running_eq_table 21 (p_12_12_12_0_0.cutWeight 2) p_12_12_12_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_12_12_12_0_0_pointLimit_eq : p_12_12_12_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_12_12_12_0_0.cutWeight 2) (fun _ => p_12_12_12_0_0.initialMass) p_12_12_12_0_0_pointTab p_12_12_12_0_0_pointRun]
  decide +kernel

private def p_12_12_12_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2215230752520, 115826941926, 30032357217, 143380126],
  ![2215230752520, 115826941926, 30032357217, 226039513],
  ![2215230752520, 115826941926, 30032357217, 386189385],
  ![2215230752520, 115826941926, 30032357217, 663269893],
  ![2215230752520, 115826941926, 30032357217, 913907205],
  ![2215230752520, 152885164468, 30032357217, 1581930116],
  ![2215230752520, 152885164468, 30032357217, 1581930116],
  ![2215230752520, 172925224185, 32117763776, 1675237200],
  ![2215230752520, 172925224185, 32117763776, 2182040176],
  ![2215230752520, 296472287628, 32117763776, 2677067888],
  ![2215230752520, 339345711980, 59811312320, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 4181395995],
  ![6017205227696, 780613742444, 170766678784, 4967636416],
  ![11245940340564, 926050152256, 190713011292, 4967636416],
  ![11245940340564, 926050152256, 190713011292, 4967636416],
  ![13242349628748, 1506267166098, 375814348992, 4967636416],
  ![24795756366813, 1716359647104, 420496038639, 4967636416],
  ![68602272362000, 1716359647104, 420496038639, 4967636416]
]
private def p_12_12_12_0_0_chTab (i : ℕ) : Mass := p_12_12_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_12_12_12_0_0.chargedWeight i k = p_12_12_12_0_0_chTab i k :=
  running_eq_table 21 p_12_12_12_0_0.chargedWeight p_12_12_12_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_12_12_12_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 115826941926), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37058222542), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (5395, 297449946199), (5395, 145436409812), (5395, 0), (5283, 580217013842), (5283, 210092481006), ((86128303 / 16820 : ℚ), 0)], [(825165, 30032357217), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2085406559), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (49038, 106748392672), (49038, 19946332508), (49038, 0), (47710, 185101337700), (47710, 44681689647), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_12_12_12_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_12_12_12_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (47174472047811970285 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨207400, (54230011521186743533 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨514382, 172168, (316574202295286723701 / 1188249132 : ℚ)⟩,
  ⟨582285, 172168, (379389502788346541173 / 1188249132 : ℚ)⟩,
  ⟨685857, 172858, (474562967073090663541 / 1188249132 : ℚ)⟩,
  ⟨690678, 172858, (479022748874734793845 / 1188249132 : ℚ)⟩,
  ⟨717830, 172858, (504140358391067800693 / 1188249132 : ℚ)⟩,
  ⟨756398, 172858, (539818612804220843125 / 1188249132 : ℚ)⟩,
  ⟨768191, 172858, (550728010602766627957 / 1188249132 : ℚ)⟩,
  ⟨776127, 172858, (558069397945195132021 / 1188249132 : ℚ)⟩,
  ⟨777455, 172858, (559297896230319256693 / 1188249132 : ℚ)⟩,
  ⟨(3932942849 / 5043 : ℚ), 172858, (314651076007716943117335 / 665815596964 : ℚ)⟩,
  ⟨825165, 173579, (602766198880693875829 / 1188249132 : ℚ)⟩
]
private theorem p_12_12_12_0_0_pointwise : p_12_12_12_0_0.Pointwise :=
  pointwise_of_checked p_12_12_12_0_0 p_12_12_12_0_0_chTab p_12_12_12_0_0_chRun p_12_12_12_0_0_frame p_12_12_12_0_0_v0 p_12_12_12_0_0_rest 122650921630473406
    (by decide +kernel) (by decide +kernel) (by rw [p_12_12_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_12_12_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_12_12_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_12_12_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_12_12_12_0_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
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

theorem p_12_12_12_0_0_valid : p_12_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_12_12_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_12_12_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_12_12_12_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_12_12_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_12_12_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_12_12_12_0_0

section Prof_p_13_12_12_0_0
def p_13_12_12_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 176554, 812460, 4356895],
    ![8316, 125921, 625392, 3654180],
    ![3993, 60692, 617765, 3654180],
    ![3576, 39189, 310783, 1510882],
    ![2448, 26836, 242880, 1218816],
    ![1403, 15560, 139308, 715716],
    ![1403, 15560, 139308, 715716],
    ![1348, 15560, 134487, 707281],
    ![1098, 10725, 107335, 466423],
    ![692, 6806, 68767, 315142],
    ![497, 6806, 68767, 315142],
    ![497, 6806, 68767, 268664],
    ![457, 6806, 68767, 268664],
    ![457, 6116, 56974, 234256],
    ![302, 6116, 56974, 234256],
    ![302, 5395, 49038, 234256],
    ![302, 5395, 49038, 234256],
    ![302, 5395, 49038, 234256],
    ![302, 5283, 47710, 234256],
    ![302, 5283, 47710, 234256],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [273216928, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 71611076, 116009972, 127652618, 127652618, 170205774, 187637679, 175453382]
  heightRates := [1327226, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5597585, 3374753, 3049322, 3049322, 2230739, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4967636416]
  lossCap := 176127585053899943
  prefixCap := 177928408049225109
  degCap := 302
  widCap := 5120

private def p_13_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 382, 109, 0],
  ![8040, 382, 109, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![13234, 1088, 314, 0],
  ![13234, 1088, 314, 0],
  ![13234, 1305, 368, 0],
  ![13234, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![30798, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![56255, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_13_12_12_0_0_seedTab (i : ℕ) : Mass := p_13_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 0) i k = p_13_12_12_0_0_seedTab i k :=
  running_eq_table 21 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_13_12_12_0_0_seedLimit_eq : p_13_12_12_0_0.seedLimit = 621065491 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0.history p_13_12_12_0_0_seedTab p_13_12_12_0_0_seedRun]
  decide +kernel

private def p_13_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 13234, 1402],
  ![0, 0, 13234, 1402],
  ![0, 0, 13234, 1673],
  ![0, 0, 13234, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 30798, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_13_12_12_0_0_pointTab (i : ℕ) : Mass := p_13_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 2) i k = p_13_12_12_0_0_pointTab i k :=
  running_eq_table 21 (p_13_12_12_0_0.cutWeight 2) p_13_12_12_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_13_12_12_0_0_pointLimit_eq : p_13_12_12_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_13_12_12_0_0.cutWeight 2) (fun _ => p_13_12_12_0_0.initialMass) p_13_12_12_0_0_pointTab p_13_12_12_0_0_pointRun]
  decide +kernel

private def p_13_12_12_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2196664101120, 115039763536, 29780645152, 144667634],
  ![2196664101120, 115039763536, 29780645152, 226039513],
  ![2196664101120, 115039763536, 29780645152, 386189385],
  ![2196664101120, 115039763536, 29780645152, 663269893],
  ![2196664101120, 115039763536, 29780645152, 913907205],
  ![2196664101120, 152885164468, 29780645152, 1581930116],
  ![2196664101120, 152885164468, 29780645152, 1581930116],
  ![2196664101120, 172925224185, 32117763776, 1675237200],
  ![2196664101120, 172925224185, 32117763776, 2182040176],
  ![2196664101120, 296472287628, 32117763776, 2677067888],
  ![2196664101120, 339345711980, 59811312320, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 4181395995],
  ![6017205227696, 780613742444, 170766678784, 4967636416],
  ![11245940340564, 926050152256, 190713011292, 4967636416],
  ![11245940340564, 926050152256, 190713011292, 4967636416],
  ![13242349628748, 1506267166098, 375814348992, 4967636416],
  ![24795756366813, 1716359647104, 420496038639, 4967636416],
  ![68602272362000, 1716359647104, 420496038639, 4967636416]
]
private def p_13_12_12_0_0_chTab (i : ℕ) : Mass := p_13_12_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_13_12_12_0_0.chargedWeight i k = p_13_12_12_0_0_chTab i k :=
  running_eq_table 21 p_13_12_12_0_0.chargedWeight p_13_12_12_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_13_12_12_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 115039763536), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37845400932), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (5395, 297449946199), (5395, 145436409812), (5395, 0), (5283, 580217013842), (5283, 210092481006), ((86128303 / 16820 : ℚ), 0)], [(812460, 29780645152), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2337118624), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (49038, 106748392672), (49038, 19946332508), (49038, 0), (47710, 185101337700), (47710, 44681689647), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_13_12_12_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_13_12_12_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (36356770790899889845 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨194695, (43412310264274663093 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨501677, 169748, (307059816103643935861 / 1188249132 : ℚ)⟩,
  ⟨569580, 169748, (369875116596703753333 / 1188249132 : ℚ)⟩,
  ⟨673152, 169748, (465686881948266886261 / 1188249132 : ℚ)⟩,
  ⟨677973, 169748, (470146663749911016565 / 1188249132 : ℚ)⟩,
  ⟨705125, 170438, (494625972199425012853 / 1188249132 : ℚ)⟩,
  ⟨743693, 170438, (530304226612578055285 / 1188249132 : ℚ)⟩,
  ⟨755486, 170438, (541213624411123840117 / 1188249132 : ℚ)⟩,
  ⟨763422, 170438, (548555011753552344181 / 1188249132 : ℚ)⟩,
  ⟨764750, 170438, (549783510038676468853 / 1188249132 : ℚ)⟩,
  ⟨(3868871534 / 5043 : ℚ), 170438, (309319848278333100997655 / 665815596964 : ℚ)⟩,
  ⟨812460, 171159, (593251812689051087989 / 1188249132 : ℚ)⟩
]
private theorem p_13_12_12_0_0_pointwise : p_13_12_12_0_0.Pointwise :=
  pointwise_of_checked p_13_12_12_0_0 p_13_12_12_0_0_chTab p_13_12_12_0_0_chRun p_13_12_12_0_0_frame p_13_12_12_0_0_v0 p_13_12_12_0_0_rest 119826227218804641
    (by decide +kernel) (by decide +kernel) (by rw [p_13_12_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_13_12_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_13_12_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_13_12_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_13_12_12_0_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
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

theorem p_13_12_12_0_0_valid : p_13_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_13_12_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_13_12_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_13_12_12_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_13_12_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_13_12_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_13_12_12_0_0

section Prof_p_13_13_13_0_0
def p_13_13_13_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 44049⟩]
  historyTable := [
    ![14579, 170654, 781485, 4042720],
    ![8316, 125921, 625392, 3654180],
    ![3993, 60692, 617765, 3654180],
    ![3576, 39189, 310783, 1510882],
    ![2448, 26836, 242880, 1218816],
    ![1403, 15560, 139308, 715716],
    ![1403, 15560, 139308, 715716],
    ![1348, 15560, 134487, 707281],
    ![1098, 10725, 107335, 466423],
    ![692, 6806, 68767, 315142],
    ![497, 6806, 68767, 315142],
    ![497, 6806, 68767, 268664],
    ![457, 6806, 68767, 268664],
    ![457, 6116, 56974, 234256],
    ![302, 6116, 56974, 234256],
    ![302, 5395, 49038, 234256],
    ![302, 5395, 49038, 234256],
    ![302, 5395, 49038, 234256],
    ![302, 5283, 47710, 234256],
    ![302, 5283, 47710, 234256],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [267586853, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 71611076, 116009972, 127652618, 127652618, 170205774, 187637679, 175453382]
  heightRates := [1356026, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5597585, 3374753, 3049322, 3049322, 2230739, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4967636416]
  lossCap := 168740796066371732
  prefixCap := 170475605164675923
  degCap := 302
  widCap := 5120

private def p_13_13_13_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 382, 109, 0],
  ![8040, 382, 109, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![13234, 1088, 314, 0],
  ![13234, 1088, 314, 0],
  ![13234, 1305, 368, 0],
  ![13234, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![30798, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![56255, 5220, 1472, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 5220, 1494, 0],
  ![88098, 7830, 2208, 0],
  ![132147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_13_13_13_0_0_seedTab (i : ℕ) : Mass := p_13_13_13_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_13_13_13_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_13_13_0_0.cutWeight 0) i k = p_13_13_13_0_0_seedTab i k :=
  running_eq_table 21 (p_13_13_13_0_0.cutWeight 0) p_13_13_13_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_13_13_13_0_0_seedLimit_eq : p_13_13_13_0_0.seedLimit = 615435416 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_13_13_13_0_0.cutWeight 0) p_13_13_13_0_0.history p_13_13_13_0_0_seedTab p_13_13_13_0_0_seedRun]
  decide +kernel

private def p_13_13_13_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 13234, 1402],
  ![0, 0, 13234, 1402],
  ![0, 0, 13234, 1673],
  ![0, 0, 13234, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 30798, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 6692],
  ![0, 0, 88098, 10038],
  ![0, 0, 132147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_13_13_13_0_0_pointTab (i : ℕ) : Mass := p_13_13_13_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_13_13_13_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_13_13_13_0_0.cutWeight 2) i k = p_13_13_13_0_0_pointTab i k :=
  running_eq_table 21 (p_13_13_13_0_0.cutWeight 2) p_13_13_13_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_13_13_13_0_0_pointLimit_eq : p_13_13_13_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_13_13_13_0_0.cutWeight 2) (fun _ => p_13_13_13_0_0.initialMass) p_13_13_13_0_0_pointTab p_13_13_13_0_0_pointRun]
  decide +kernel

private def p_13_13_13_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2151398298120, 113120626886, 29166966977, 147806834],
  ![2151398298120, 113120626886, 29166966977, 226039513],
  ![2151398298120, 113120626886, 29166966977, 386189385],
  ![2151398298120, 113120626886, 29166966977, 663269893],
  ![2151398298120, 113120626886, 29166966977, 913907205],
  ![2151398298120, 152885164468, 29166966977, 1581930116],
  ![2151398298120, 152885164468, 29166966977, 1581930116],
  ![2151398298120, 172925224185, 32117763776, 1675237200],
  ![2151398298120, 172925224185, 32117763776, 2182040176],
  ![2151398298120, 296472287628, 32117763776, 2677067888],
  ![2151398298120, 339345711980, 59811312320, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 4181395995],
  ![6017205227696, 780613742444, 170766678784, 4967636416],
  ![11245940340564, 926050152256, 190713011292, 4967636416],
  ![11245940340564, 926050152256, 190713011292, 4967636416],
  ![13242349628748, 1506267166098, 375814348992, 4967636416],
  ![24795756366813, 1716359647104, 420496038639, 4967636416],
  ![68602272362000, 1716359647104, 420496038639, 4967636416]
]
private def p_13_13_13_0_0_chTab (i : ℕ) : Mass := p_13_13_13_0_0_chTabList.getD i (fun _ => 0)
private theorem p_13_13_13_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_13_13_13_0_0.chargedWeight i k = p_13_13_13_0_0_chTab i k :=
  running_eq_table 21 p_13_13_13_0_0.chargedWeight p_13_13_13_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_13_13_13_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 113120626886), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 39764537582), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (5395, 297449946199), (5395, 145436409812), (5395, 0), (5283, 580217013842), (5283, 210092481006), ((86128303 / 16820 : ℚ), 0)], [(781485, 29166966977), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2950796799), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (49038, 106748392672), (49038, 19946332508), (49038, 0), (47710, 185101337700), (47710, 44681689647), ((228364246 / 5043 : ℚ), 0)]⟩
private def p_13_13_13_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_13_13_13_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (9983015793337499245 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨163720, (17038555266712272493 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨470702, 163848, (283863585305837139061 / 1188249132 : ℚ)⟩,
  ⟨538605, 163848, (346678885798896956533 / 1188249132 : ℚ)⟩,
  ⟨642177, 163848, (442490651150460089461 / 1188249132 : ℚ)⟩,
  ⟨646998, 163848, (446950432952104219765 / 1188249132 : ℚ)⟩,
  ⟨674150, 163848, (472068042468437226613 / 1188249132 : ℚ)⟩,
  ⟨712718, 164538, (507107995814771258485 / 1188249132 : ℚ)⟩,
  ⟨724511, 164538, (518017393613317043317 / 1188249132 : ℚ)⟩,
  ⟨732447, 164538, (525358780955745547381 / 1188249132 : ℚ)⟩,
  ⟨733775, 164538, (526587279240869672053 / 1188249132 : ℚ)⟩,
  ⟨(3712664609 / 5043 : ℚ), 164538, (296322226954628692524055 / 665815596964 : ℚ)⟩,
  ⟨781485, 164538, (570722560252369663093 / 1188249132 : ℚ)⟩
]
private theorem p_13_13_13_0_0_pointwise : p_13_13_13_0_0.Pointwise :=
  pointwise_of_checked p_13_13_13_0_0 p_13_13_13_0_0_chTab p_13_13_13_0_0_chRun p_13_13_13_0_0_frame p_13_13_13_0_0_v0 p_13_13_13_0_0_rest 113121102523896455
    (by decide +kernel) (by decide +kernel) (by rw [p_13_13_13_0_0_seedLimit_eq]; decide +kernel)

private theorem p_13_13_13_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_13_13_13_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_13_13_13_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_13_13_13_0_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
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

theorem p_13_13_13_0_0_valid : p_13_13_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_13_13_13_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_13_13_13_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_13_13_13_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_13_13_13_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_13_13_13_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_13_13_13_0_0

section Prof_p_16_0_0_0_0
def p_16_0_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [275526213, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1315414, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 177484501308686542
  prefixCap := 179312401190586413
  degCap := 302
  widCap := 4836

private def p_16_0_0_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := p_16_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k :=
  running_eq_table 21 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = 650129624 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]
  decide +kernel

private def p_16_0_0_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := p_16_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k :=
  running_eq_table 21 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]
  decide +kernel

private def p_16_0_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def p_16_0_0_0_0_chTab (i : ℕ) : Mass := p_16_0_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_16_0_0_0_0.chargedWeight i k = p_16_0_0_0_0_chTab i k :=
  running_eq_table 21 p_16_0_0_0_0.chargedWeight p_16_0_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_16_0_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 115826941926), (125921, 0), (60692, 562635274), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(825165, 30032357217), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3076306439), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_16_0_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_16_0_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (47174472047811970285 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨207400, (54230011521186743533 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨427895, 159152, (248608089715200455797 / 1188249132 : ℚ)⟩,
  ⟨582285, 170698, (380749361582873998453 / 1188249132 : ℚ)⟩,
  ⟨651109, 170698, (444416655239035712629 / 1188249132 : ℚ)⟩,
  ⟨655793, 170698, (448749701901325923445 / 1188249132 : ℚ)⟩,
  ⟨716250, 171417, (504011773103694115957 / 1188249132 : ℚ)⟩,
  ⟨741774, 171417, (527623362131938210933 / 1188249132 : ℚ)⟩,
  ⟨759088, 171417, (543640093539045962869 / 1188249132 : ℚ)⟩,
  ⟨777244, 171417, (560435737262474884213 / 1188249132 : ℚ)⟩,
  ⟨778355, 171417, (561463494487454479477 / 1188249132 : ℚ)⟩,
  ⟨(2908740615 / 3721 : ℚ), 171417, (2100752122254009670809757 / 4421475020172 : ℚ)⟩,
  ⟨825165, 173856, (602509953379956388981 / 1188249132 : ℚ)⟩
]
private theorem p_16_0_0_0_0_pointwise : p_16_0_0_0_0.Pointwise :=
  pointwise_of_checked p_16_0_0_0_0 p_16_0_0_0_0_chTab p_16_0_0_0_0_chRun p_16_0_0_0_0_frame p_16_0_0_0_0_v0 p_16_0_0_0_0_rest 120977366889596179
    (by decide +kernel) (by decide +kernel) (by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_16_0_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_16_0_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_16_0_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_16_0_0_0_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 42 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 61 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 57 (by decide)).trans (by decide +kernel))

theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_16_0_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_16_0_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_16_0_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_16_0_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_16_0_0_0_0

section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [275526213, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1315414, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 173855574750901445
  prefixCap := 175683474632801316
  degCap := 302
  widCap := 4306

private def p_16_16_0_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![115188, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := p_16_16_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k :=
  running_eq_table 21 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = 643069241 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]
  decide +kernel

private def p_16_16_0_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 115188, 10038],
  ![0, 0, 391000, 10038]
]
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := p_16_16_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k :=
  running_eq_table 21 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]
  decide +kernel

private def p_16_16_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_16_16_0_0_0_chTab (i : ℕ) : Mass := p_16_16_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_16_16_0_0_0.chargedWeight i k = p_16_16_0_0_0_chTab i k :=
  running_eq_table 21 p_16_16_0_0_0.chargedWeight p_16_16_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_16_16_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 115826941926), (125921, 0), (60692, 562635274), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(825165, 30032357217), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3076306439), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_16_16_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_16_16_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (47174472047811970285 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨207400, (54230011521186743533 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨427895, 159152, (248608089715200455797 / 1188249132 : ℚ)⟩,
  ⟨582285, 170698, (380749361582873998453 / 1188249132 : ℚ)⟩,
  ⟨651109, 170698, (444416655239035712629 / 1188249132 : ℚ)⟩,
  ⟨655793, 170698, (448749701901325923445 / 1188249132 : ℚ)⟩,
  ⟨716250, 171417, (504011773103694115957 / 1188249132 : ℚ)⟩,
  ⟨741774, 171417, (527623362131938210933 / 1188249132 : ℚ)⟩,
  ⟨759088, 171417, (543640093539045962869 / 1188249132 : ℚ)⟩,
  ⟨780484, 171417, (563432977054494585973 / 1188249132 : ℚ)⟩,
  ⟨781174, 171417, (564071278121313596533 / 1188249132 : ℚ)⟩,
  ⟨(401976113 / 512 : ℚ), 171417, (567711995419680265333 / 1188249132 : ℚ)⟩,
  ⟨825165, 174371, (602033540264866837621 / 1188249132 : ℚ)⟩
]
private theorem p_16_16_0_0_0_pointwise : p_16_16_0_0_0.Pointwise :=
  pointwise_of_checked p_16_16_0_0_0 p_16_16_0_0_0_chTab p_16_16_0_0_0_chRun p_16_16_0_0_0_frame p_16_16_0_0_0_v0 p_16_16_0_0_0_rest 117825794667591806
    (by decide +kernel) (by decide +kernel) (by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_16_16_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_16_16_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_16_16_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_16_16_0_0_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))

theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_16_16_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_16_16_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_16_16_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_16_16_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_16_16_0_0_0

end
end Koala6972.Band2283.WideProfiles
