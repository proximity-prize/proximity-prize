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

section Prof_p_18_0_0_0_0
def p_18_0_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [262929957, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1379848, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 173096369703524034
  prefixCap := 174924269585423905
  degCap := 302
  widCap := 4836

private def p_18_0_0_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_18_0_0_0_0_seedTab (i : ℕ) : Mass := p_18_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_0_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_0_0_0_0.cutWeight 0) i k = p_18_0_0_0_0_seedTab i k :=
  running_eq_table 21 (p_18_0_0_0_0.cutWeight 0) p_18_0_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_0_0_0_0_seedLimit_eq : p_18_0_0_0_0.seedLimit = 638417240 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_0_0_0_0.cutWeight 0) p_18_0_0_0_0.history p_18_0_0_0_0_seedTab p_18_0_0_0_0_seedRun]
  decide +kernel

private def p_18_0_0_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_18_0_0_0_0_pointTab (i : ℕ) : Mass := p_18_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_0_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_0_0_0_0.cutWeight 2) i k = p_18_0_0_0_0_pointTab i k :=
  running_eq_table 21 (p_18_0_0_0_0.cutWeight 2) p_18_0_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_0_0_0_0_pointLimit_eq : p_18_0_0_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_0_0_0_0.cutWeight 2) (fun _ => p_18_0_0_0_0.initialMass) p_18_0_0_0_0_pointTab p_18_0_0_0_0_pointRun]
  decide +kernel

private def p_18_0_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def p_18_0_0_0_0_chTab (i : ℕ) : Mass := p_18_0_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_0_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_0_0_0_0.chargedWeight i k = p_18_0_0_0_0_chTab i k :=
  running_eq_table 21 p_18_0_0_0_0.chargedWeight p_18_0_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_18_0_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 110341032822), (117713, 0), (56756, 2861288120), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(825165, 28659365313), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 4449298343), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_18_0_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_18_0_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (53693098778870868013 / 925074009882624 : ℚ), 110341032822⟩,
  ⟨247576, (97914411673289943085 / 925074009882624 : ℚ), 110341032822⟩,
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
private theorem p_18_0_0_0_0_pointwise : p_18_0_0_0_0.Pointwise :=
  pointwise_of_checked p_18_0_0_0_0 p_18_0_0_0_0_chTab p_18_0_0_0_0_chRun p_18_0_0_0_0_frame p_18_0_0_0_0_v0 p_18_0_0_0_0_rest 120977366889596179
    (by decide +kernel) (by decide +kernel) (by rw [p_18_0_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_0_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_0_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_0_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_0_0_0_0.history (i.val + 1) k := by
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

theorem p_18_0_0_0_0_valid : p_18_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_0_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_0_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_18_0_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_18_0_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_0_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_0_0_0_0

section Prof_p_18_2_0_0_0
def p_18_2_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [244414627, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1493991, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 167576946099893494
  prefixCap := 169404845981793365
  degCap := 302
  widCap := 4836

private def p_18_2_0_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_18_2_0_0_0_seedTab (i : ℕ) : Mass := p_18_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_2_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_2_0_0_0.cutWeight 0) i k = p_18_2_0_0_0_seedTab i k :=
  running_eq_table 21 (p_18_2_0_0_0.cutWeight 0) p_18_2_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_2_0_0_0_seedLimit_eq : p_18_2_0_0_0.seedLimit = 621201048 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_2_0_0_0.cutWeight 0) p_18_2_0_0_0.history p_18_2_0_0_0_seedTab p_18_2_0_0_0_seedRun]
  decide +kernel

private def p_18_2_0_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_18_2_0_0_0_pointTab (i : ℕ) : Mass := p_18_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_2_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_2_0_0_0.cutWeight 2) i k = p_18_2_0_0_0_pointTab i k :=
  running_eq_table 21 (p_18_2_0_0_0.cutWeight 2) p_18_2_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_2_0_0_0_pointLimit_eq : p_18_2_0_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_2_0_0_0.cutWeight 2) (fun _ => p_18_2_0_0_0.initialMass) p_18_2_0_0_0_pointTab p_18_2_0_0_0_pointRun]
  decide +kernel

private def p_18_2_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def p_18_2_0_0_0_chTab (i : ℕ) : Mass := p_18_2_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_2_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_2_0_0_0.chargedWeight i k = p_18_2_0_0_0_chTab i k :=
  running_eq_table 21 p_18_2_0_0_0.chargedWeight p_18_2_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_18_2_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 102189898360), (105648, 0), (50970, 6406525198), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(825165, 26641194343), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 6467469313), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_18_2_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_18_2_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (63378677228157654997 / 925074009882624 : ℚ), 102189898360⟩,
  ⟨306631, 159152, (136429914980793939061 / 1188249132 : ℚ)⟩,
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
private theorem p_18_2_0_0_0_pointwise : p_18_2_0_0_0.Pointwise :=
  pointwise_of_checked p_18_2_0_0_0 p_18_2_0_0_0_chTab p_18_2_0_0_0_chRun p_18_2_0_0_0_frame p_18_2_0_0_0_v0 p_18_2_0_0_0_rest 120977366889596179
    (by decide +kernel) (by decide +kernel) (by rw [p_18_2_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_2_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_2_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_2_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_2_0_0_0.history (i.val + 1) k := by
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

theorem p_18_2_0_0_0_valid : p_18_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_2_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_2_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_18_2_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_18_2_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_2_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_2_0_0_0

section Prof_p_18_2_2_0_0
def p_18_2_2_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [232270320, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1593831, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 164530975397618382
  prefixCap := 166358875279518253
  degCap := 302
  widCap := 4836

private def p_18_2_2_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_18_2_2_0_0_seedTab (i : ℕ) : Mass := p_18_2_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_2_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_2_2_0_0.cutWeight 0) i k = p_18_2_2_0_0_seedTab i k :=
  running_eq_table 21 (p_18_2_2_0_0.cutWeight 0) p_18_2_2_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_2_2_0_0_seedLimit_eq : p_18_2_2_0_0.seedLimit = 609909002 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_2_2_0_0.cutWeight 0) p_18_2_2_0_0.history p_18_2_2_0_0_seedTab p_18_2_2_0_0_seedRun]
  decide +kernel

private def p_18_2_2_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_18_2_2_0_0_pointTab (i : ℕ) : Mass := p_18_2_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_2_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_2_2_0_0.cutWeight 2) i k = p_18_2_2_0_0_pointTab i k :=
  running_eq_table 21 (p_18_2_2_0_0.cutWeight 2) p_18_2_2_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_2_2_0_0_pointLimit_eq : p_18_2_2_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_2_2_0_0.cutWeight 2) (fun _ => p_18_2_2_0_0.initialMass) p_18_2_2_0_0_pointTab p_18_2_2_0_0_pointRun]
  decide +kernel

private def p_18_2_2_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def p_18_2_2_0_0_chTab (i : ℕ) : Mass := p_18_2_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_2_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_2_2_0_0.chargedWeight i k = p_18_2_2_0_0_chTab i k :=
  running_eq_table 21 p_18_2_2_0_0.chargedWeight p_18_2_2_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_18_2_2_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 96812766903), (97734, 0), (47176, 9003913329), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(825165, 25317464880), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 7791198776), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_18_2_2_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_18_2_2_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (69768049014587800321 / 925074009882624 : ℚ), 96812766903⟩,
  ⟨345366, 159152, (172262656753597379701 / 1188249132 : ℚ)⟩,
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
private theorem p_18_2_2_0_0_pointwise : p_18_2_2_0_0.Pointwise :=
  pointwise_of_checked p_18_2_2_0_0 p_18_2_2_0_0_chTab p_18_2_2_0_0_chRun p_18_2_2_0_0_frame p_18_2_2_0_0_v0 p_18_2_2_0_0_rest 120977366889596179
    (by decide +kernel) (by decide +kernel) (by rw [p_18_2_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_2_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_2_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_2_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_2_2_0_0.history (i.val + 1) k := by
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

theorem p_18_2_2_0_0_valid : p_18_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_2_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_2_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_18_2_2_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_18_2_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_2_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_2_2_0_0

section Prof_p_18_16_0_0_0
def p_18_16_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [262929957, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1379848, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 169467443145738937
  prefixCap := 171295343027638808
  degCap := 302
  widCap := 4306

private def p_18_16_0_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![115188, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_18_16_0_0_0_seedTab (i : ℕ) : Mass := p_18_16_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_16_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_16_0_0_0.cutWeight 0) i k = p_18_16_0_0_0_seedTab i k :=
  running_eq_table 21 (p_18_16_0_0_0.cutWeight 0) p_18_16_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_16_0_0_0_seedLimit_eq : p_18_16_0_0_0.seedLimit = 631356857 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_16_0_0_0.cutWeight 0) p_18_16_0_0_0.history p_18_16_0_0_0_seedTab p_18_16_0_0_0_seedRun]
  decide +kernel

private def p_18_16_0_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 115188, 10038],
  ![0, 0, 391000, 10038]
]
private def p_18_16_0_0_0_pointTab (i : ℕ) : Mass := p_18_16_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_16_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_16_0_0_0.cutWeight 2) i k = p_18_16_0_0_0_pointTab i k :=
  running_eq_table 21 (p_18_16_0_0_0.cutWeight 2) p_18_16_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_16_0_0_0_pointLimit_eq : p_18_16_0_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_16_0_0_0.cutWeight 2) (fun _ => p_18_16_0_0_0.initialMass) p_18_16_0_0_0_pointTab p_18_16_0_0_0_pointRun]
  decide +kernel

private def p_18_16_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_18_16_0_0_0_chTab (i : ℕ) : Mass := p_18_16_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_16_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_16_0_0_0.chargedWeight i k = p_18_16_0_0_0_chTab i k :=
  running_eq_table 21 p_18_16_0_0_0.chargedWeight p_18_16_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_18_16_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 110341032822), (117713, 0), (56756, 2861288120), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(825165, 28659365313), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 4449298343), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_18_16_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_18_16_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (53693098778870868013 / 925074009882624 : ℚ), 110341032822⟩,
  ⟨247576, (97914411673289943085 / 925074009882624 : ℚ), 110341032822⟩,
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
private theorem p_18_16_0_0_0_pointwise : p_18_16_0_0_0.Pointwise :=
  pointwise_of_checked p_18_16_0_0_0 p_18_16_0_0_0_chTab p_18_16_0_0_0_chRun p_18_16_0_0_0_frame p_18_16_0_0_0_v0 p_18_16_0_0_0_rest 117825794667591806
    (by decide +kernel) (by decide +kernel) (by rw [p_18_16_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_16_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_16_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_16_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_16_0_0_0.history (i.val + 1) k := by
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

theorem p_18_16_0_0_0_valid : p_18_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_16_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_18_16_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_18_16_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_16_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_16_0_0_0

section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [262929957, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1379848, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 167570805640038762
  prefixCap := 169398705521938633
  degCap := 302
  widCap := 3970

private def p_18_16_16_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![115188, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := p_18_16_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k :=
  running_eq_table 21 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = 626333975 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]
  decide +kernel

private def p_18_16_16_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 115188, 10038],
  ![0, 0, 391000, 10038]
]
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := p_18_16_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k :=
  running_eq_table 21 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]
  decide +kernel

private def p_18_16_16_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_18_16_16_0_0_chTab (i : ℕ) : Mass := p_18_16_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_16_16_0_0.chargedWeight i k = p_18_16_16_0_0_chTab i k :=
  running_eq_table 21 p_18_16_16_0_0.chargedWeight p_18_16_16_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_18_16_16_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 110341032822), (117713, 0), (56756, 2861288120), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(825165, 28659365313), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 4449298343), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_18_16_16_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_18_16_16_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (53693098778870868013 / 925074009882624 : ℚ), 110341032822⟩,
  ⟨247576, (97914411673289943085 / 925074009882624 : ℚ), 110341032822⟩,
  ⟨427895, 159152, (248608089715200455797 / 1188249132 : ℚ)⟩,
  ⟨582285, 170698, (380749361582873998453 / 1188249132 : ℚ)⟩,
  ⟨651109, 170698, (444416655239035712629 / 1188249132 : ℚ)⟩,
  ⟨655793, 170698, (448749701901325923445 / 1188249132 : ℚ)⟩,
  ⟨716250, 171417, (504011773103694115957 / 1188249132 : ℚ)⟩,
  ⟨741774, 171417, (527623362131938210933 / 1188249132 : ℚ)⟩,
  ⟨759088, 171417, (543640093539045962869 / 1188249132 : ℚ)⟩,
  ⟨783052, 171417, (565808567111873164405 / 1188249132 : ℚ)⟩,
  ⟨(5479678215 / 6962 : ℚ), (553565228479312337160685 / 3220182628401414144 : ℚ), 478929049280⟩,
  ⟨825165, 174697, (601731966137645102197 / 1188249132 : ℚ)⟩
]
private theorem p_18_16_16_0_0_pointwise : p_18_16_16_0_0.Pointwise :=
  pointwise_of_checked p_18_16_16_0_0 p_18_16_16_0_0_chTab p_18_16_16_0_0_chRun p_18_16_16_0_0_frame p_18_16_16_0_0_v0 p_18_16_16_0_0_rest 116201320186402100
    (by decide +kernel) (by decide +kernel) (by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_16_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_16_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_16_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_16_16_0_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))

theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_16_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_18_16_16_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_18_16_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_16_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_16_16_0_0

section Prof_p_18_18_0_0_0
def p_18_18_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [244414627, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1493991, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 163948019542108397
  prefixCap := 165775919424008268
  degCap := 302
  widCap := 4306

private def p_18_18_0_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![115188, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_18_18_0_0_0_seedTab (i : ℕ) : Mass := p_18_18_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_18_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_0_0_0.cutWeight 0) i k = p_18_18_0_0_0_seedTab i k :=
  running_eq_table 21 (p_18_18_0_0_0.cutWeight 0) p_18_18_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_18_0_0_0_seedLimit_eq : p_18_18_0_0_0.seedLimit = 614140665 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_0_0_0.cutWeight 0) p_18_18_0_0_0.history p_18_18_0_0_0_seedTab p_18_18_0_0_0_seedRun]
  decide +kernel

private def p_18_18_0_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 115188, 10038],
  ![0, 0, 391000, 10038]
]
private def p_18_18_0_0_0_pointTab (i : ℕ) : Mass := p_18_18_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_18_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_0_0_0.cutWeight 2) i k = p_18_18_0_0_0_pointTab i k :=
  running_eq_table 21 (p_18_18_0_0_0.cutWeight 2) p_18_18_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_18_0_0_0_pointLimit_eq : p_18_18_0_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_0_0_0.cutWeight 2) (fun _ => p_18_18_0_0_0.initialMass) p_18_18_0_0_0_pointTab p_18_18_0_0_0_pointRun]
  decide +kernel

private def p_18_18_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_18_18_0_0_0_chTab (i : ℕ) : Mass := p_18_18_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_18_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_18_0_0_0.chargedWeight i k = p_18_18_0_0_0_chTab i k :=
  running_eq_table 21 p_18_18_0_0_0.chargedWeight p_18_18_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_18_18_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 102189898360), (105648, 0), (50970, 6406525198), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(825165, 26641194343), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 6467469313), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_18_18_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_18_18_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (63378677228157654997 / 925074009882624 : ℚ), 102189898360⟩,
  ⟨306631, 159152, (136429914980793939061 / 1188249132 : ℚ)⟩,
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
private theorem p_18_18_0_0_0_pointwise : p_18_18_0_0_0.Pointwise :=
  pointwise_of_checked p_18_18_0_0_0 p_18_18_0_0_0_chTab p_18_18_0_0_0_chRun p_18_18_0_0_0_frame p_18_18_0_0_0_v0 p_18_18_0_0_0_rest 117825794667591806
    (by decide +kernel) (by decide +kernel) (by rw [p_18_18_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_18_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_18_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_18_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_18_0_0_0.history (i.val + 1) k := by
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

theorem p_18_18_0_0_0_valid : p_18_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_18_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_18_18_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_18_18_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_18_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_18_0_0_0

section Prof_p_18_18_2_0_0
def p_18_18_2_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [232270320, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1593831, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 160902048839833285
  prefixCap := 162729948721733156
  degCap := 302
  widCap := 4306

private def p_18_18_2_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![115188, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_18_18_2_0_0_seedTab (i : ℕ) : Mass := p_18_18_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_18_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_2_0_0.cutWeight 0) i k = p_18_18_2_0_0_seedTab i k :=
  running_eq_table 21 (p_18_18_2_0_0.cutWeight 0) p_18_18_2_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_18_2_0_0_seedLimit_eq : p_18_18_2_0_0.seedLimit = 602848619 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_2_0_0.cutWeight 0) p_18_18_2_0_0.history p_18_18_2_0_0_seedTab p_18_18_2_0_0_seedRun]
  decide +kernel

private def p_18_18_2_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 115188, 10038],
  ![0, 0, 391000, 10038]
]
private def p_18_18_2_0_0_pointTab (i : ℕ) : Mass := p_18_18_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_18_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_2_0_0.cutWeight 2) i k = p_18_18_2_0_0_pointTab i k :=
  running_eq_table 21 (p_18_18_2_0_0.cutWeight 2) p_18_18_2_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_18_2_0_0_pointLimit_eq : p_18_18_2_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_2_0_0.cutWeight 2) (fun _ => p_18_18_2_0_0.initialMass) p_18_18_2_0_0_pointTab p_18_18_2_0_0_pointRun]
  decide +kernel

private def p_18_18_2_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_18_18_2_0_0_chTab (i : ℕ) : Mass := p_18_18_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_18_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_18_2_0_0.chargedWeight i k = p_18_18_2_0_0_chTab i k :=
  running_eq_table 21 p_18_18_2_0_0.chargedWeight p_18_18_2_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_18_18_2_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 96812766903), (97734, 0), (47176, 9003913329), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(825165, 25317464880), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 7791198776), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_18_18_2_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_18_18_2_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (69768049014587800321 / 925074009882624 : ℚ), 96812766903⟩,
  ⟨345366, 159152, (172262656753597379701 / 1188249132 : ℚ)⟩,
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
private theorem p_18_18_2_0_0_pointwise : p_18_18_2_0_0.Pointwise :=
  pointwise_of_checked p_18_18_2_0_0 p_18_18_2_0_0_chTab p_18_18_2_0_0_chRun p_18_18_2_0_0_frame p_18_18_2_0_0_v0 p_18_18_2_0_0_rest 117825794667591806
    (by decide +kernel) (by decide +kernel) (by rw [p_18_18_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_18_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_18_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_18_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_18_2_0_0.history (i.val + 1) k := by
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

theorem p_18_18_2_0_0_valid : p_18_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_18_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_18_18_2_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_18_18_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_18_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_18_2_0_0

section Prof_p_18_18_16_0_0
def p_18_18_16_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [244414627, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1493991, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 162051382036408222
  prefixCap := 163879281918308093
  degCap := 302
  widCap := 3970

private def p_18_18_16_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![115188, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_18_18_16_0_0_seedTab (i : ℕ) : Mass := p_18_18_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_18_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_16_0_0.cutWeight 0) i k = p_18_18_16_0_0_seedTab i k :=
  running_eq_table 21 (p_18_18_16_0_0.cutWeight 0) p_18_18_16_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_18_16_0_0_seedLimit_eq : p_18_18_16_0_0.seedLimit = 609117783 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_16_0_0.cutWeight 0) p_18_18_16_0_0.history p_18_18_16_0_0_seedTab p_18_18_16_0_0_seedRun]
  decide +kernel

private def p_18_18_16_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 115188, 10038],
  ![0, 0, 391000, 10038]
]
private def p_18_18_16_0_0_pointTab (i : ℕ) : Mass := p_18_18_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_18_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_16_0_0.cutWeight 2) i k = p_18_18_16_0_0_pointTab i k :=
  running_eq_table 21 (p_18_18_16_0_0.cutWeight 2) p_18_18_16_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_18_16_0_0_pointLimit_eq : p_18_18_16_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_16_0_0.cutWeight 2) (fun _ => p_18_18_16_0_0.initialMass) p_18_18_16_0_0_pointTab p_18_18_16_0_0_pointRun]
  decide +kernel

private def p_18_18_16_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_18_18_16_0_0_chTab (i : ℕ) : Mass := p_18_18_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_18_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_18_16_0_0.chargedWeight i k = p_18_18_16_0_0_chTab i k :=
  running_eq_table 21 p_18_18_16_0_0.chargedWeight p_18_18_16_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_18_18_16_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 102189898360), (105648, 0), (50970, 6406525198), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(825165, 26641194343), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 6467469313), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_18_18_16_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_18_18_16_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (63378677228157654997 / 925074009882624 : ℚ), 102189898360⟩,
  ⟨306631, 159152, (136429914980793939061 / 1188249132 : ℚ)⟩,
  ⟨427895, 159152, (248608089715200455797 / 1188249132 : ℚ)⟩,
  ⟨582285, 170698, (380749361582873998453 / 1188249132 : ℚ)⟩,
  ⟨651109, 170698, (444416655239035712629 / 1188249132 : ℚ)⟩,
  ⟨655793, 170698, (448749701901325923445 / 1188249132 : ℚ)⟩,
  ⟨716250, 171417, (504011773103694115957 / 1188249132 : ℚ)⟩,
  ⟨741774, 171417, (527623362131938210933 / 1188249132 : ℚ)⟩,
  ⟨759088, 171417, (543640093539045962869 / 1188249132 : ℚ)⟩,
  ⟨783052, 171417, (565808567111873164405 / 1188249132 : ℚ)⟩,
  ⟨(5479678215 / 6962 : ℚ), (553565228479312337160685 / 3220182628401414144 : ℚ), 478929049280⟩,
  ⟨825165, 174697, (601731966137645102197 / 1188249132 : ℚ)⟩
]
private theorem p_18_18_16_0_0_pointwise : p_18_18_16_0_0.Pointwise :=
  pointwise_of_checked p_18_18_16_0_0 p_18_18_16_0_0_chTab p_18_18_16_0_0_chRun p_18_18_16_0_0_frame p_18_18_16_0_0_v0 p_18_18_16_0_0_rest 116201320186402100
    (by decide +kernel) (by decide +kernel) (by rw [p_18_18_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_18_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_18_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_18_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_18_16_0_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))

theorem p_18_18_16_0_0_valid : p_18_18_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_18_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_18_18_16_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_18_18_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_18_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_18_16_0_0

section Prof_p_18_18_18_0_0
def p_18_18_18_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [232270320, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1593831, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 159005411334133110
  prefixCap := 160833311216032981
  degCap := 302
  widCap := 3970

private def p_18_18_18_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![115188, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_18_18_18_0_0_seedTab (i : ℕ) : Mass := p_18_18_18_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_18_0_0.cutWeight 0) i k = p_18_18_18_0_0_seedTab i k :=
  running_eq_table 21 (p_18_18_18_0_0.cutWeight 0) p_18_18_18_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_18_18_0_0_seedLimit_eq : p_18_18_18_0_0.seedLimit = 597825737 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_18_0_0.cutWeight 0) p_18_18_18_0_0.history p_18_18_18_0_0_seedTab p_18_18_18_0_0_seedRun]
  decide +kernel

private def p_18_18_18_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 115188, 10038],
  ![0, 0, 391000, 10038]
]
private def p_18_18_18_0_0_pointTab (i : ℕ) : Mass := p_18_18_18_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_18_18_18_0_0.cutWeight 2) i k = p_18_18_18_0_0_pointTab i k :=
  running_eq_table 21 (p_18_18_18_0_0.cutWeight 2) p_18_18_18_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_18_18_18_0_0_pointLimit_eq : p_18_18_18_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_18_18_18_0_0.cutWeight 2) (fun _ => p_18_18_18_0_0.initialMass) p_18_18_18_0_0_pointTab p_18_18_18_0_0_pointRun]
  decide +kernel

private def p_18_18_18_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_18_18_18_0_0_chTab (i : ℕ) : Mass := p_18_18_18_0_0_chTabList.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_18_18_18_0_0.chargedWeight i k = p_18_18_18_0_0_chTab i k :=
  running_eq_table 21 p_18_18_18_0_0.chargedWeight p_18_18_18_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_18_18_18_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 96812766903), (97734, 0), (47176, 9003913329), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(825165, 25317464880), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 7791198776), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_18_18_18_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_18_18_18_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (69768049014587800321 / 925074009882624 : ℚ), 96812766903⟩,
  ⟨345366, 159152, (172262656753597379701 / 1188249132 : ℚ)⟩,
  ⟨427895, 159152, (248608089715200455797 / 1188249132 : ℚ)⟩,
  ⟨582285, 170698, (380749361582873998453 / 1188249132 : ℚ)⟩,
  ⟨651109, 170698, (444416655239035712629 / 1188249132 : ℚ)⟩,
  ⟨655793, 170698, (448749701901325923445 / 1188249132 : ℚ)⟩,
  ⟨716250, 171417, (504011773103694115957 / 1188249132 : ℚ)⟩,
  ⟨741774, 171417, (527623362131938210933 / 1188249132 : ℚ)⟩,
  ⟨759088, 171417, (543640093539045962869 / 1188249132 : ℚ)⟩,
  ⟨783052, 171417, (565808567111873164405 / 1188249132 : ℚ)⟩,
  ⟨(5479678215 / 6962 : ℚ), (553565228479312337160685 / 3220182628401414144 : ℚ), 478929049280⟩,
  ⟨825165, 174697, (601731966137645102197 / 1188249132 : ℚ)⟩
]
private theorem p_18_18_18_0_0_pointwise : p_18_18_18_0_0.Pointwise :=
  pointwise_of_checked p_18_18_18_0_0 p_18_18_18_0_0_chTab p_18_18_18_0_0_chRun p_18_18_18_0_0_frame p_18_18_18_0_0_v0 p_18_18_18_0_0_rest 116201320186402100
    (by decide +kernel) (by decide +kernel) (by rw [p_18_18_18_0_0_seedLimit_eq]; decide +kernel)

private theorem p_18_18_18_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_18_18_18_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_18_18_18_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_18_18_18_0_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))

theorem p_18_18_18_0_0_valid : p_18_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_18_18_18_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_18_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_18_18_18_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_18_18_18_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_18_18_18_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_18_18_18_0_0

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [260620672, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1391661, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 170044736384258512
  prefixCap := 171845559379583678
  degCap := 302
  widCap := 4836

private def p_19_0_0_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := p_19_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k :=
  running_eq_table 21 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = 636107955 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]
  decide +kernel

private def p_19_0_0_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := p_19_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k :=
  running_eq_table 21 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]
  decide +kernel

private def p_19_0_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def p_19_0_0_0_0_chTab (i : ℕ) : Mass := p_19_0_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_0_0_0_0.chargedWeight i k = p_19_0_0_0_0_chTab i k :=
  running_eq_table 21 p_19_0_0_0_0.chargedWeight p_19_0_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_0_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 109543656040), (117713, 0), (56756, 3658664902), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(812460, 28407653248), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 4701010408), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_19_0_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_0_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (42887515752400583317 / 925074009882624 : ℚ), 109543656040⟩,
  ⟨234871, (87108828646819658389 / 925074009882624 : ℚ), 109543656040⟩,
  ⟨415190, 156732, (239093703523557667957 / 1188249132 : ℚ)⟩,
  ⟨569580, 168278, (371234975391231210613 / 1188249132 : ℚ)⟩,
  ⟨638404, 168278, (434902269047392924789 / 1188249132 : ℚ)⟩,
  ⟨643088, 168278, (439235315709683135605 / 1188249132 : ℚ)⟩,
  ⟨703545, 168997, (494497386912051328117 / 1188249132 : ℚ)⟩,
  ⟨729069, 168997, (518108975940295423093 / 1188249132 : ℚ)⟩,
  ⟨746383, 168997, (534125707347403175029 / 1188249132 : ℚ)⟩,
  ⟨764539, 168997, (550921351070832096373 / 1188249132 : ℚ)⟩,
  ⟨765650, 168997, (551949108295811691637 / 1188249132 : ℚ)⟩,
  ⟨(2861465310 / 3721 : ℚ), 168997, (2065349091234906857257117 / 4421475020172 : ℚ)⟩,
  ⟨812460, 171436, (592995567188313601141 / 1188249132 : ℚ)⟩
]
private theorem p_19_0_0_0_0_pointwise : p_19_0_0_0_0.Pointwise :=
  pointwise_of_checked p_19_0_0_0_0 p_19_0_0_0_0_chTab p_19_0_0_0_0_chRun p_19_0_0_0_0_frame p_19_0_0_0_0_v0 p_19_0_0_0_0_rest 118162106183297075
    (by decide +kernel) (by decide +kernel) (by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_0_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_0_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_0_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_0_0_0_0.history (i.val + 1) k := by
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

theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_0_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_0_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_0_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_0_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [256803672, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1411186, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 165094951125981172
  prefixCap := 166851018936885338
  degCap := 302
  widCap := 4836

private def p_19_1_0_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![115188, 7830, 2208, 0],
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := p_19_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k :=
  running_eq_table 21 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = 632290955 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]
  decide +kernel

private def p_19_1_0_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 115188, 10038],
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := p_19_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k :=
  running_eq_table 21 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]
  decide +kernel

private def p_19_1_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def p_19_1_0_0_0_chTab (i : ℕ) : Mass := p_19_1_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_1_0_0_0.chargedWeight i k = p_19_1_0_0_0_chTab i k :=
  running_eq_table 21 p_19_1_0_0_0.chargedWeight p_19_1_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_1_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 108225673440), (117713, 0), (56756, 4976647502), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(791460, 27991600248), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 5117063408), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_19_1_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_1_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (25027053225306582517 / 925074009882624 : ℚ), 108225673440⟩,
  ⟨213871, (69248366119725657589 / 925074009882624 : ℚ), 108225673440⟩,
  ⟨394190, 152732, (223367445355553059957 / 1188249132 : ℚ)⟩,
  ⟨548580, 164278, (355508717223226602613 / 1188249132 : ℚ)⟩,
  ⟨617404, 164278, (419176010879388316789 / 1188249132 : ℚ)⟩,
  ⟨622088, 164278, (423509057541678527605 / 1188249132 : ℚ)⟩,
  ⟨682545, 164278, (479436256957152326773 / 1188249132 : ℚ)⟩,
  ⟨708069, 164997, (502382717772290815093 / 1188249132 : ℚ)⟩,
  ⟨725383, 164997, (518399449179398567029 / 1188249132 : ℚ)⟩,
  ⟨743539, 164997, (535195092902827488373 / 1188249132 : ℚ)⟩,
  ⟨744650, 164997, (536222850127807083637 / 1188249132 : ℚ)⟩,
  ⟨(2783324310 / 3721 : ℚ), 164997, (2006831684591761710889117 / 4421475020172 : ℚ)⟩,
  ⟨791460, 167436, (577269309020308993141 / 1188249132 : ℚ)⟩
]
private theorem p_19_1_0_0_0_pointwise : p_19_1_0_0_0.Pointwise :=
  pointwise_of_checked p_19_1_0_0_0 p_19_1_0_0_0_chTab p_19_1_0_0_0_chRun p_19_1_0_0_0_frame p_19_1_0_0_0_v0 p_19_1_0_0_0_rest 113603747104254260
    (by decide +kernel) (by decide +kernel) (by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_1_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_1_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_1_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_1_0_0_0.history (i.val + 1) k := by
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

theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_1_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_1_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_1_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_1_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_1_0_0_0

end
end Koala6972.Band2283.WideProfiles
