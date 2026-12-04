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

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [256803672, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1411186, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 159540357768954447
  prefixCap := 161296425579858613
  degCap := 302
  widCap := 3970

private def p_19_17_16_0_0_seedTabList : List Mass := [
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
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := p_19_17_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k :=
  running_eq_table 21 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = 620207690 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]
  decide +kernel

private def p_19_17_16_0_0_pointTabList : List Mass := [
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
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := p_19_17_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k :=
  running_eq_table 21 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]
  decide +kernel

private def p_19_17_16_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_19_17_16_0_0_chTab (i : ℕ) : Mass := p_19_17_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_17_16_0_0.chargedWeight i k = p_19_17_16_0_0_chTab i k :=
  running_eq_table 21 p_19_17_16_0_0.chargedWeight p_19_17_16_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_17_16_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 108225673440), (117713, 0), (56756, 4976647502), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(791460, 27991600248), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 5117063408), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_19_17_16_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_17_16_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (25027053225306582517 / 925074009882624 : ℚ), 108225673440⟩,
  ⟨213871, (69248366119725657589 / 925074009882624 : ℚ), 108225673440⟩,
  ⟨394190, 152732, (223367445355553059957 / 1188249132 : ℚ)⟩,
  ⟨548580, 164278, (355508717223226602613 / 1188249132 : ℚ)⟩,
  ⟨617404, 164278, (419176010879388316789 / 1188249132 : ℚ)⟩,
  ⟨622088, 164278, (423509057541678527605 / 1188249132 : ℚ)⟩,
  ⟨682545, 164278, (479436256957152326773 / 1188249132 : ℚ)⟩,
  ⟨708069, 164997, (502382717772290815093 / 1188249132 : ℚ)⟩,
  ⟨725383, 164997, (518399449179398567029 / 1188249132 : ℚ)⟩,
  ⟨749347, 164997, (540567922752225768565 / 1188249132 : ℚ)⟩,
  ⟨(5245024005 / 6962 : ℚ), 164997, (1894700441173768472005357 / 4136295228492 : ℚ)⟩,
  ⟨791460, 168277, (576491321777997706357 / 1188249132 : ℚ)⟩
]
private theorem p_19_17_16_0_0_pointwise : p_19_17_16_0_0.Pointwise :=
  pointwise_of_checked p_19_17_16_0_0 p_19_17_16_0_0_chTab p_19_17_16_0_0_chRun p_19_17_16_0_0_frame p_19_17_16_0_0_v0 p_19_17_16_0_0_rest 108798671107518728
    (by decide +kernel) (by decide +kernel) (by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_17_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_17_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_17_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_17_16_0_0.history (i.val + 1) k := by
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

theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_17_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_17_16_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_17_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_17_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_17_17_0_0
def p_19_17_17_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [254990597, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1420460, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 157221755391810945
  prefixCap := 158956564490115136
  degCap := 302
  widCap := 3970

private def p_19_17_17_0_0_seedTabList : List Mass := [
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
private def p_19_17_17_0_0_seedTab (i : ℕ) : Mass := p_19_17_17_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_17_17_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_17_17_0_0.cutWeight 0) i k = p_19_17_17_0_0_seedTab i k :=
  running_eq_table 21 (p_19_17_17_0_0.cutWeight 0) p_19_17_17_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_17_17_0_0_seedLimit_eq : p_19_17_17_0_0.seedLimit = 618394615 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_17_17_0_0.cutWeight 0) p_19_17_17_0_0.history p_19_17_17_0_0_seedTab p_19_17_17_0_0_seedRun]
  decide +kernel

private def p_19_17_17_0_0_pointTabList : List Mass := [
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
private def p_19_17_17_0_0_pointTab (i : ℕ) : Mass := p_19_17_17_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_17_17_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_17_17_0_0.cutWeight 2) i k = p_19_17_17_0_0_pointTab i k :=
  running_eq_table 21 (p_19_17_17_0_0.cutWeight 2) p_19_17_17_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_17_17_0_0_pointLimit_eq : p_19_17_17_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_17_17_0_0.cutWeight 2) (fun _ => p_19_17_17_0_0.initialMass) p_19_17_17_0_0_pointTab p_19_17_17_0_0_pointRun]
  decide +kernel

private def p_19_17_17_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_19_17_17_0_0_chTab (i : ℕ) : Mass := p_19_17_17_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_17_17_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_17_17_0_0.chargedWeight i k = p_19_17_17_0_0_chTab i k :=
  running_eq_table 21 p_19_17_17_0_0.chargedWeight p_19_17_17_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_17_17_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 107599629014), (117713, 0), (56756, 5602691928), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(781485, 27793975073), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 5314688583), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_19_17_17_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_17_17_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (16543336722515346349 / 925074009882624 : ℚ), 107599629014⟩,
  ⟨203896, (60764649616934421421 / 925074009882624 : ℚ), 107599629014⟩,
  ⟨384215, 150832, (215897472725750871157 / 1188249132 : ℚ)⟩,
  ⟨538605, 162378, (348038744593424413813 / 1188249132 : ℚ)⟩,
  ⟨607429, 162378, (411706038249586127989 / 1188249132 : ℚ)⟩,
  ⟨612113, 162378, (416039084911876338805 / 1188249132 : ℚ)⟩,
  ⟨672570, 162378, (471966284327350137973 / 1188249132 : ℚ)⟩,
  ⟨698094, 163097, (494912745142488626293 / 1188249132 : ℚ)⟩,
  ⟨715408, 163097, (510929476549596378229 / 1188249132 : ℚ)⟩,
  ⟨739372, 163097, (533097950122423579765 / 1188249132 : ℚ)⟩,
  ⟨(5175578055 / 6962 : ℚ), 163097, (1868697466449427052792557 / 4136295228492 : ℚ)⟩,
  ⟨781485, (153845360593891625845 / 925074009882624 : ℚ), 478929049280⟩
]
private theorem p_19_17_17_0_0_pointwise : p_19_17_17_0_0.Pointwise :=
  pointwise_of_checked p_19_17_17_0_0 p_19_17_17_0_0_chTab p_19_17_17_0_0_chRun p_19_17_17_0_0_frame p_19_17_17_0_0_v0 p_19_17_17_0_0_rest 106666313797328315
    (by decide +kernel) (by decide +kernel) (by rw [p_19_17_17_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_17_17_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_17_17_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_17_17_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_17_17_0_0.history (i.val + 1) k := by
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

theorem p_19_17_17_0_0_valid : p_19_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_17_17_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_17_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_17_17_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_17_17_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_17_17_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_17_17_0_0

section Prof_p_19_18_0_0_0
def p_19_18_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [242105342, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1512976, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 160963467404018959
  prefixCap := 162764290399344125
  degCap := 302
  widCap := 4306

private def p_19_18_0_0_0_seedTabList : List Mass := [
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
private def p_19_18_0_0_0_seedTab (i : ℕ) : Mass := p_19_18_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_18_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_18_0_0_0.cutWeight 0) i k = p_19_18_0_0_0_seedTab i k :=
  running_eq_table 21 (p_19_18_0_0_0.cutWeight 0) p_19_18_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_18_0_0_0_seedLimit_eq : p_19_18_0_0_0.seedLimit = 611831380 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_18_0_0_0.cutWeight 0) p_19_18_0_0_0.history p_19_18_0_0_0_seedTab p_19_18_0_0_0_seedRun]
  decide +kernel

private def p_19_18_0_0_0_pointTabList : List Mass := [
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
private def p_19_18_0_0_0_pointTab (i : ℕ) : Mass := p_19_18_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_18_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_18_0_0_0.cutWeight 2) i k = p_19_18_0_0_0_pointTab i k :=
  running_eq_table 21 (p_19_18_0_0_0.cutWeight 2) p_19_18_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_18_0_0_0_pointLimit_eq : p_19_18_0_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_18_0_0_0.cutWeight 2) (fun _ => p_19_18_0_0_0.initialMass) p_19_18_0_0_0_pointTab p_19_18_0_0_0_pointRun]
  decide +kernel

private def p_19_18_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_19_18_0_0_0_chTab (i : ℕ) : Mass := p_19_18_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_18_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_18_0_0_0.chargedWeight i k = p_19_18_0_0_0_chTab i k :=
  running_eq_table 21 p_19_18_0_0_0.chargedWeight p_19_18_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_18_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 101419876900), (105648, 0), (50970, 7176546658), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(812460, 26389482278), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 6719181378), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_19_18_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_18_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (52540589264065289797 / 925074009882624 : ℚ), 101419876900⟩,
  ⟨293926, (142864622474976724333 / 925074009882624 : ℚ), 108596423558⟩,
  ⟨415190, 156732, (239093703523557667957 / 1188249132 : ℚ)⟩,
  ⟨569580, 168278, (371234975391231210613 / 1188249132 : ℚ)⟩,
  ⟨638404, 168278, (434902269047392924789 / 1188249132 : ℚ)⟩,
  ⟨643088, 168278, (439235315709683135605 / 1188249132 : ℚ)⟩,
  ⟨703545, 168997, (494497386912051328117 / 1188249132 : ℚ)⟩,
  ⟨729069, 168997, (518108975940295423093 / 1188249132 : ℚ)⟩,
  ⟨746383, 168997, (534125707347403175029 / 1188249132 : ℚ)⟩,
  ⟨767779, 168997, (553918590862851798133 / 1188249132 : ℚ)⟩,
  ⟨768469, 168997, (554556891929670808693 / 1188249132 : ℚ)⟩,
  ⟨(395471153 / 512 : ℚ), 168997, (558197609228037477493 / 1188249132 : ℚ)⟩,
  ⟨812460, 171951, (592519154073224049781 / 1188249132 : ℚ)⟩
]
private theorem p_19_18_0_0_0_pointwise : p_19_18_0_0_0.Pointwise :=
  pointwise_of_checked p_19_18_0_0_0 p_19_18_0_0_0_chTab p_19_18_0_0_0_chRun p_19_18_0_0_0_frame p_19_18_0_0_0_v0 p_19_18_0_0_0_rest 115004429670594733
    (by decide +kernel) (by decide +kernel) (by rw [p_19_18_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_18_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_18_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_18_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_18_0_0_0.history (i.val + 1) k := by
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

theorem p_19_18_0_0_0_valid : p_19_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_18_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_18_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_18_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_18_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_18_0_0_0

section Prof_p_19_18_2_0_0
def p_19_18_2_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [229961035, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1612816, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 157936457914460777
  prefixCap := 159737280909785943
  degCap := 302
  widCap := 4306

private def p_19_18_2_0_0_seedTabList : List Mass := [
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
private def p_19_18_2_0_0_seedTab (i : ℕ) : Mass := p_19_18_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 0) i k = p_19_18_2_0_0_seedTab i k :=
  running_eq_table 21 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_18_2_0_0_seedLimit_eq : p_19_18_2_0_0.seedLimit = 600539334 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0.history p_19_18_2_0_0_seedTab p_19_18_2_0_0_seedRun]
  decide +kernel

private def p_19_18_2_0_0_pointTabList : List Mass := [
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
private def p_19_18_2_0_0_pointTab (i : ℕ) : Mass := p_19_18_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 2) i k = p_19_18_2_0_0_pointTab i k :=
  running_eq_table 21 (p_19_18_2_0_0.cutWeight 2) p_19_18_2_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_18_2_0_0_pointLimit_eq : p_19_18_2_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_18_2_0_0.cutWeight 2) (fun _ => p_19_18_2_0_0.initialMass) p_19_18_2_0_0_pointTab p_19_18_2_0_0_pointRun]
  decide +kernel

private def p_19_18_2_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_19_18_2_0_0_chTab (i : ℕ) : Mass := p_19_18_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_18_2_0_0.chargedWeight i k = p_19_18_2_0_0_chTab i k :=
  running_eq_table 21 p_19_18_2_0_0.chargedWeight p_19_18_2_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_18_2_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 96026930938), (97734, 0), (47176, 9789749294), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(812460, 25065752815), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 8042910841), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_19_18_2_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_18_2_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (58948752622334694781 / 925074009882624 : ℚ), 96026930938⟩,
  ⟨332661, 156732, (162748270561954591861 / 1188249132 : ℚ)⟩,
  ⟨415190, 156732, (239093703523557667957 / 1188249132 : ℚ)⟩,
  ⟨569580, 168278, (371234975391231210613 / 1188249132 : ℚ)⟩,
  ⟨638404, 168278, (434902269047392924789 / 1188249132 : ℚ)⟩,
  ⟨643088, 168278, (439235315709683135605 / 1188249132 : ℚ)⟩,
  ⟨703545, 168997, (494497386912051328117 / 1188249132 : ℚ)⟩,
  ⟨729069, 168997, (518108975940295423093 / 1188249132 : ℚ)⟩,
  ⟨746383, 168997, (534125707347403175029 / 1188249132 : ℚ)⟩,
  ⟨767779, 168997, (553918590862851798133 / 1188249132 : ℚ)⟩,
  ⟨768469, 168997, (554556891929670808693 / 1188249132 : ℚ)⟩,
  ⟨(395471153 / 512 : ℚ), 168997, (558197609228037477493 / 1188249132 : ℚ)⟩,
  ⟨812460, 171951, (592519154073224049781 / 1188249132 : ℚ)⟩
]
private theorem p_19_18_2_0_0_pointwise : p_19_18_2_0_0.Pointwise :=
  pointwise_of_checked p_19_18_2_0_0 p_19_18_2_0_0_chTab p_19_18_2_0_0_chRun p_19_18_2_0_0_frame p_19_18_2_0_0_v0 p_19_18_2_0_0_rest 115004429670594733
    (by decide +kernel) (by decide +kernel) (by rw [p_19_18_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_18_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_18_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_18_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_18_2_0_0.history (i.val + 1) k := by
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

theorem p_19_18_2_0_0_valid : p_19_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_18_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_18_2_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_18_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_18_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_18_2_0_0

section Prof_p_19_18_16_0_0
def p_19_18_16_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [242105342, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1512976, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 159061991682728541
  prefixCap := 160862814678053707
  degCap := 302
  widCap := 3970

private def p_19_18_16_0_0_seedTabList : List Mass := [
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
private def p_19_18_16_0_0_seedTab (i : ℕ) : Mass := p_19_18_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_18_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_18_16_0_0.cutWeight 0) i k = p_19_18_16_0_0_seedTab i k :=
  running_eq_table 21 (p_19_18_16_0_0.cutWeight 0) p_19_18_16_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_18_16_0_0_seedLimit_eq : p_19_18_16_0_0.seedLimit = 606808498 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_18_16_0_0.cutWeight 0) p_19_18_16_0_0.history p_19_18_16_0_0_seedTab p_19_18_16_0_0_seedRun]
  decide +kernel

private def p_19_18_16_0_0_pointTabList : List Mass := [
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
private def p_19_18_16_0_0_pointTab (i : ℕ) : Mass := p_19_18_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_18_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_18_16_0_0.cutWeight 2) i k = p_19_18_16_0_0_pointTab i k :=
  running_eq_table 21 (p_19_18_16_0_0.cutWeight 2) p_19_18_16_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_18_16_0_0_pointLimit_eq : p_19_18_16_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_18_16_0_0.cutWeight 2) (fun _ => p_19_18_16_0_0.initialMass) p_19_18_16_0_0_pointTab p_19_18_16_0_0_pointRun]
  decide +kernel

private def p_19_18_16_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_19_18_16_0_0_chTab (i : ℕ) : Mass := p_19_18_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_18_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_18_16_0_0.chargedWeight i k = p_19_18_16_0_0_chTab i k :=
  running_eq_table 21 p_19_18_16_0_0.chargedWeight p_19_18_16_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_18_16_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 101419876900), (105648, 0), (50970, 7176546658), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(812460, 26389482278), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 6719181378), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_19_18_16_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_18_16_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (52540589264065289797 / 925074009882624 : ℚ), 101419876900⟩,
  ⟨293926, (142864622474976724333 / 925074009882624 : ℚ), 108596423558⟩,
  ⟨415190, 156732, (239093703523557667957 / 1188249132 : ℚ)⟩,
  ⟨569580, 168278, (371234975391231210613 / 1188249132 : ℚ)⟩,
  ⟨638404, 168278, (434902269047392924789 / 1188249132 : ℚ)⟩,
  ⟨643088, 168278, (439235315709683135605 / 1188249132 : ℚ)⟩,
  ⟨703545, 168997, (494497386912051328117 / 1188249132 : ℚ)⟩,
  ⟨729069, 168997, (518108975940295423093 / 1188249132 : ℚ)⟩,
  ⟨746383, 168997, (534125707347403175029 / 1188249132 : ℚ)⟩,
  ⟨770347, 168997, (556294180920230376565 / 1188249132 : ℚ)⟩,
  ⟨(5391226005 / 6962 : ℚ), 168997, (1949443545856592512453357 / 4136295228492 : ℚ)⟩,
  ⟨812460, 172277, (592217579946002314357 / 1188249132 : ℚ)⟩
]
private theorem p_19_18_16_0_0_pointwise : p_19_18_16_0_0.Pointwise :=
  pointwise_of_checked p_19_18_16_0_0 p_19_18_16_0_0_chTab p_19_18_16_0_0_chRun p_19_18_16_0_0_frame p_19_18_16_0_0_v0 p_19_18_16_0_0_rest 113375116973814784
    (by decide +kernel) (by decide +kernel) (by rw [p_19_18_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_18_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_18_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_18_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_18_16_0_0.history (i.val + 1) k := by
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

theorem p_19_18_16_0_0_valid : p_19_18_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_18_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_18_16_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_18_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_18_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_18_16_0_0

section Prof_p_19_18_18_0_0
def p_19_18_18_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [229961035, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1612816, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 156034982193170359
  prefixCap := 157835805188495525
  degCap := 302
  widCap := 3970

private def p_19_18_18_0_0_seedTabList : List Mass := [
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
private def p_19_18_18_0_0_seedTab (i : ℕ) : Mass := p_19_18_18_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 0) i k = p_19_18_18_0_0_seedTab i k :=
  running_eq_table 21 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_18_18_0_0_seedLimit_eq : p_19_18_18_0_0.seedLimit = 595516452 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0.history p_19_18_18_0_0_seedTab p_19_18_18_0_0_seedRun]
  decide +kernel

private def p_19_18_18_0_0_pointTabList : List Mass := [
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
private def p_19_18_18_0_0_pointTab (i : ℕ) : Mass := p_19_18_18_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 2) i k = p_19_18_18_0_0_pointTab i k :=
  running_eq_table 21 (p_19_18_18_0_0.cutWeight 2) p_19_18_18_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_18_18_0_0_pointLimit_eq : p_19_18_18_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_18_18_0_0.cutWeight 2) (fun _ => p_19_18_18_0_0.initialMass) p_19_18_18_0_0_pointTab p_19_18_18_0_0_pointRun]
  decide +kernel

private def p_19_18_18_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_19_18_18_0_0_chTab (i : ℕ) : Mass := p_19_18_18_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_18_18_0_0.chargedWeight i k = p_19_18_18_0_0_chTab i k :=
  running_eq_table 21 p_19_18_18_0_0.chargedWeight p_19_18_18_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_18_18_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 96026930938), (97734, 0), (47176, 9789749294), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(812460, 25065752815), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 8042910841), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_19_18_18_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_18_18_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (58948752622334694781 / 925074009882624 : ℚ), 96026930938⟩,
  ⟨332661, 156732, (162748270561954591861 / 1188249132 : ℚ)⟩,
  ⟨415190, 156732, (239093703523557667957 / 1188249132 : ℚ)⟩,
  ⟨569580, 168278, (371234975391231210613 / 1188249132 : ℚ)⟩,
  ⟨638404, 168278, (434902269047392924789 / 1188249132 : ℚ)⟩,
  ⟨643088, 168278, (439235315709683135605 / 1188249132 : ℚ)⟩,
  ⟨703545, 168997, (494497386912051328117 / 1188249132 : ℚ)⟩,
  ⟨729069, 168997, (518108975940295423093 / 1188249132 : ℚ)⟩,
  ⟨746383, 168997, (534125707347403175029 / 1188249132 : ℚ)⟩,
  ⟨770347, 168997, (556294180920230376565 / 1188249132 : ℚ)⟩,
  ⟨(5391226005 / 6962 : ℚ), 168997, (1949443545856592512453357 / 4136295228492 : ℚ)⟩,
  ⟨812460, 172277, (592217579946002314357 / 1188249132 : ℚ)⟩
]
private theorem p_19_18_18_0_0_pointwise : p_19_18_18_0_0.Pointwise :=
  pointwise_of_checked p_19_18_18_0_0 p_19_18_18_0_0_chTab p_19_18_18_0_0_chRun p_19_18_18_0_0_frame p_19_18_18_0_0_v0 p_19_18_18_0_0_rest 113375116973814784
    (by decide +kernel) (by decide +kernel) (by rw [p_19_18_18_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_18_18_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_18_18_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_18_18_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_18_18_0_0.history (i.val + 1) k := by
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

theorem p_19_18_18_0_0_valid : p_19_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_18_18_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_18_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_18_18_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_18_18_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_18_18_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_18_18_0_0

section Prof_p_19_19_0_0_0
def p_19_19_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [238288342, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1544356, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 156124118433408106
  prefixCap := 157880186244312272
  degCap := 302
  widCap := 4306

private def p_19_19_0_0_0_seedTabList : List Mass := [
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
private def p_19_19_0_0_0_seedTab (i : ℕ) : Mass := p_19_19_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 0) i k = p_19_19_0_0_0_seedTab i k :=
  running_eq_table 21 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_0_0_0_seedLimit_eq : p_19_19_0_0_0.seedLimit = 608014380 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0.history p_19_19_0_0_0_seedTab p_19_19_0_0_0_seedRun]
  decide +kernel

private def p_19_19_0_0_0_pointTabList : List Mass := [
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
private def p_19_19_0_0_0_pointTab (i : ℕ) : Mass := p_19_19_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 2) i k = p_19_19_0_0_0_pointTab i k :=
  running_eq_table 21 (p_19_19_0_0_0.cutWeight 2) p_19_19_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_0_0_0_pointLimit_eq : p_19_19_0_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_0_0_0.cutWeight 2) (fun _ => p_19_19_0_0_0.initialMass) p_19_19_0_0_0_pointTab p_19_19_0_0_0_pointRun]
  decide +kernel

private def p_19_19_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_19_19_0_0_0_chTab (i : ℕ) : Mass := p_19_19_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_19_0_0_0.chargedWeight i k = p_19_19_0_0_0_chTab i k :=
  running_eq_table 21 p_19_19_0_0_0.chargedWeight p_19_19_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_19_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 100147113180), (105648, 0), (50970, 8449310378), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(791460, 25973429278), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 7135234378), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_19_19_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_19_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (34626395442061276837 / 925074009882624 : ℚ), 100147113180⟩,
  ⟨272926, (123438068267441620333 / 925074009882624 : ℚ), 108596423558⟩,
  ⟨394190, 152732, (223367445355553059957 / 1188249132 : ℚ)⟩,
  ⟨548580, 164278, (355508717223226602613 / 1188249132 : ℚ)⟩,
  ⟨617404, 164278, (419176010879388316789 / 1188249132 : ℚ)⟩,
  ⟨622088, 164278, (423509057541678527605 / 1188249132 : ℚ)⟩,
  ⟨682545, 164278, (479436256957152326773 / 1188249132 : ℚ)⟩,
  ⟨708069, 164997, (502382717772290815093 / 1188249132 : ℚ)⟩,
  ⟨725383, 164997, (518399449179398567029 / 1188249132 : ℚ)⟩,
  ⟨746779, 164997, (538192332694847190133 / 1188249132 : ℚ)⟩,
  ⟨747469, 164997, (538830633761666200693 / 1188249132 : ℚ)⟩,
  ⟨(384719153 / 512 : ℚ), 164997, (542471351060032869493 / 1188249132 : ℚ)⟩,
  ⟨791460, 167951, (576792895905219441781 / 1188249132 : ℚ)⟩
]
private theorem p_19_19_0_0_0_pointwise : p_19_19_0_0_0.Pointwise :=
  pointwise_of_checked p_19_19_0_0_0 p_19_19_0_0_0_chTab p_19_19_0_0_0_chRun p_19_19_0_0_0_frame p_19_19_0_0_0_v0 p_19_19_0_0_0_rest 110435980854861060
    (by decide +kernel) (by decide +kernel) (by rw [p_19_19_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_19_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_19_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_19_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_19_0_0_0.history (i.val + 1) k := by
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

theorem p_19_19_0_0_0_valid : p_19_19_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_19_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_19_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_19_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_19_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_19_0_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [236475267, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1559262, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 153866371748901734
  prefixCap := 155601180847205925
  degCap := 302
  widCap := 4306

private def p_19_19_1_0_0_seedTabList : List Mass := [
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
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := p_19_19_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k :=
  running_eq_table 21 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = 606201305 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]
  decide +kernel

private def p_19_19_1_0_0_pointTabList : List Mass := [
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
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := p_19_19_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k :=
  running_eq_table 21 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]
  decide +kernel

private def p_19_19_1_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_19_19_1_0_0_chTab (i : ℕ) : Mass := p_19_19_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_19_1_0_0.chargedWeight i k = p_19_19_1_0_0_chTab i k :=
  running_eq_table 21 p_19_19_1_0_0.chargedWeight p_19_19_1_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_19_1_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 99542553366), (105648, 0), (50970, 9053870192), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(781485, 25775804103), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 7332859553), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_19_19_1_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_19_1_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (26117149867709683885 / 925074009882624 : ℚ), 99542553366⟩,
  ⟨262951, (114210455018862445933 / 925074009882624 : ℚ), 108596423558⟩,
  ⟨384215, 150832, (215897472725750871157 / 1188249132 : ℚ)⟩,
  ⟨538605, 162378, (348038744593424413813 / 1188249132 : ℚ)⟩,
  ⟨607429, 162378, (411706038249586127989 / 1188249132 : ℚ)⟩,
  ⟨612113, 162378, (416039084911876338805 / 1188249132 : ℚ)⟩,
  ⟨672570, 162378, (471966284327350137973 / 1188249132 : ℚ)⟩,
  ⟨698094, 163097, (494912745142488626293 / 1188249132 : ℚ)⟩,
  ⟨715408, 163097, (510929476549596378229 / 1188249132 : ℚ)⟩,
  ⟨736804, 163097, (530722360065045001333 / 1188249132 : ℚ)⟩,
  ⟨737494, 163097, (531360661131864011893 / 1188249132 : ℚ)⟩,
  ⟨(379611953 / 512 : ℚ), 163097, (535001378430230680693 / 1188249132 : ℚ)⟩,
  ⟨781485, 166051, (569322923275417252981 / 1188249132 : ℚ)⟩
]
private theorem p_19_19_1_0_0_pointwise : p_19_19_1_0_0.Pointwise :=
  pointwise_of_checked p_19_19_1_0_0 p_19_19_1_0_0_chTab p_19_19_1_0_0_chRun p_19_19_1_0_0_frame p_19_19_1_0_0_v0 p_19_19_1_0_0_rest 108307422143687779
    (by decide +kernel) (by decide +kernel) (by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_19_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_19_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_19_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_19_1_0_0.history (i.val + 1) k := by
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

theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_19_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_19_1_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_19_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_19_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_19_2_0_0
def p_19_19_2_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [226144035, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1644196, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 153128449791315924
  prefixCap := 154884517602220090
  degCap := 302
  widCap := 4306

private def p_19_19_2_0_0_seedTabList : List Mass := [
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
private def p_19_19_2_0_0_seedTab (i : ℕ) : Mass := p_19_19_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 0) i k = p_19_19_2_0_0_seedTab i k :=
  running_eq_table 21 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_2_0_0_seedLimit_eq : p_19_19_2_0_0.seedLimit = 596722334 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0.history p_19_19_2_0_0_seedTab p_19_19_2_0_0_seedRun]
  decide +kernel

private def p_19_19_2_0_0_pointTabList : List Mass := [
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
private def p_19_19_2_0_0_pointTab (i : ℕ) : Mass := p_19_19_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 2) i k = p_19_19_2_0_0_pointTab i k :=
  running_eq_table 21 (p_19_19_2_0_0.cutWeight 2) p_19_19_2_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_2_0_0_pointLimit_eq : p_19_19_2_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_2_0_0.cutWeight 2) (fun _ => p_19_19_2_0_0.initialMass) p_19_19_2_0_0_pointTab p_19_19_2_0_0_pointRun]
  decide +kernel

private def p_19_19_2_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_19_19_2_0_0_chTab (i : ℕ) : Mass := p_19_19_2_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_19_2_0_0.chargedWeight i k = p_19_19_2_0_0_chTab i k :=
  running_eq_table 21 p_19_19_2_0_0.chargedWeight p_19_19_2_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_19_2_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 94728027678), (97734, 0), (47176, 11088652554), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(791460, 24649699815), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 8458963841), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_19_19_2_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_19_2_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (41065619086046561101 / 925074009882624 : ℚ), 94728027678⟩,
  ⟨311661, 152732, (147022012393949983861 / 1188249132 : ℚ)⟩,
  ⟨394190, 152732, (223367445355553059957 / 1188249132 : ℚ)⟩,
  ⟨548580, 164278, (355508717223226602613 / 1188249132 : ℚ)⟩,
  ⟨617404, 164278, (419176010879388316789 / 1188249132 : ℚ)⟩,
  ⟨622088, 164278, (423509057541678527605 / 1188249132 : ℚ)⟩,
  ⟨682545, 164278, (479436256957152326773 / 1188249132 : ℚ)⟩,
  ⟨708069, 164997, (502382717772290815093 / 1188249132 : ℚ)⟩,
  ⟨725383, 164997, (518399449179398567029 / 1188249132 : ℚ)⟩,
  ⟨746779, 164997, (538192332694847190133 / 1188249132 : ℚ)⟩,
  ⟨747469, 164997, (538830633761666200693 / 1188249132 : ℚ)⟩,
  ⟨(384719153 / 512 : ℚ), 164997, (542471351060032869493 / 1188249132 : ℚ)⟩,
  ⟨791460, 167951, (576792895905219441781 / 1188249132 : ℚ)⟩
]
private theorem p_19_19_2_0_0_pointwise : p_19_19_2_0_0.Pointwise :=
  pointwise_of_checked p_19_19_2_0_0 p_19_19_2_0_0_chTab p_19_19_2_0_0_chRun p_19_19_2_0_0_frame p_19_19_2_0_0_v0 p_19_19_2_0_0_rest 110435980854861060
    (by decide +kernel) (by decide +kernel) (by rw [p_19_19_2_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_19_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_19_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_19_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_19_2_0_0.history (i.val + 1) k := by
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

theorem p_19_19_2_0_0_valid : p_19_19_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_19_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_19_2_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_19_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_19_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_19_2_0_0

section Prof_p_19_19_3_0_0
def p_19_19_3_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [224330960, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1659101, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 150885589928957938
  prefixCap := 152620399027262129
  degCap := 302
  widCap := 4306

private def p_19_19_3_0_0_seedTabList : List Mass := [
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
private def p_19_19_3_0_0_seedTab (i : ℕ) : Mass := p_19_19_3_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 0) i k = p_19_19_3_0_0_seedTab i k :=
  running_eq_table 21 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_3_0_0_seedLimit_eq : p_19_19_3_0_0.seedLimit = 594909259 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0.history p_19_19_3_0_0_seedTab p_19_19_3_0_0_seedRun]
  decide +kernel

private def p_19_19_3_0_0_pointTabList : List Mass := [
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
private def p_19_19_3_0_0_pointTab (i : ℕ) : Mass := p_19_19_3_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 2) i k = p_19_19_3_0_0_pointTab i k :=
  running_eq_table 21 (p_19_19_3_0_0.cutWeight 2) p_19_19_3_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_3_0_0_pointLimit_eq : p_19_19_3_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_3_0_0.cutWeight 2) (fun _ => p_19_19_3_0_0.initialMass) p_19_19_3_0_0_pointTab p_19_19_3_0_0_pointRun]
  decide +kernel

private def p_19_19_3_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_19_19_3_0_0_chTab (i : ℕ) : Mass := p_19_19_3_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_19_3_0_0.chargedWeight i k = p_19_19_3_0_0_chTab i k :=
  running_eq_table 21 p_19_19_3_0_0.chargedWeight p_19_19_3_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_19_3_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 94111046093), (97734, 0), (47176, 11705634139), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(781485, 24452074640), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 8656589016), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_19_19_3_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_19_3_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (32571133670303620921 / 925074009882624 : ℚ), 94111046093⟩,
  ⟨301686, 150832, (139552039764147795061 / 1188249132 : ℚ)⟩,
  ⟨384215, 150832, (215897472725750871157 / 1188249132 : ℚ)⟩,
  ⟨538605, 162378, (348038744593424413813 / 1188249132 : ℚ)⟩,
  ⟨607429, 162378, (411706038249586127989 / 1188249132 : ℚ)⟩,
  ⟨612113, 162378, (416039084911876338805 / 1188249132 : ℚ)⟩,
  ⟨672570, 162378, (471966284327350137973 / 1188249132 : ℚ)⟩,
  ⟨698094, 163097, (494912745142488626293 / 1188249132 : ℚ)⟩,
  ⟨715408, 163097, (510929476549596378229 / 1188249132 : ℚ)⟩,
  ⟨736804, 163097, (530722360065045001333 / 1188249132 : ℚ)⟩,
  ⟨737494, 163097, (531360661131864011893 / 1188249132 : ℚ)⟩,
  ⟨(379611953 / 512 : ℚ), 163097, (535001378430230680693 / 1188249132 : ℚ)⟩,
  ⟨781485, 166051, (569322923275417252981 / 1188249132 : ℚ)⟩
]
private theorem p_19_19_3_0_0_pointwise : p_19_19_3_0_0.Pointwise :=
  pointwise_of_checked p_19_19_3_0_0 p_19_19_3_0_0_chTab p_19_19_3_0_0_chRun p_19_19_3_0_0_frame p_19_19_3_0_0_v0 p_19_19_3_0_0_rest 108307422143687779
    (by decide +kernel) (by decide +kernel) (by rw [p_19_19_3_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_19_3_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_19_3_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_19_3_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_19_3_0_0.history (i.val + 1) k := by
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

theorem p_19_19_3_0_0_valid : p_19_19_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_19_3_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_3_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_19_3_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_19_3_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_19_3_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_19_3_0_0

end
end Koala6972.Band2283.WideProfiles
