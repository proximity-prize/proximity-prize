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

section Prof_pk1_18_18_16_0
def pk1_18_18_16_0 : Profile where
  helperShape := ![⟨354, 491, 109, 6571⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14788, 180039, 831768, 4485760],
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
  degreeRates := [246775538, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1474582, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 163895995499301961
  prefixCap := 165737973235233171
  degCap := 302
  widCap := 3970

private def pk1_18_18_16_0_seedTabList : List Mass := [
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
private def pk1_18_18_16_0_seedTab (i : ℕ) : Mass := pk1_18_18_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 0) i k = pk1_18_18_16_0_seedTab i k :=
  running_eq_table 21 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_18_18_16_0_seedLimit_eq : pk1_18_18_16_0.seedLimit = 611478694 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0.history pk1_18_18_16_0_seedTab pk1_18_18_16_0_seedRun]
  decide +kernel

private def pk1_18_18_16_0_pointTabList : List Mass := [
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
private def pk1_18_18_16_0_pointTab (i : ℕ) : Mass := pk1_18_18_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 2) i k = pk1_18_18_16_0_pointTab i k :=
  running_eq_table 21 (pk1_18_18_16_0.cutWeight 2) pk1_18_18_16_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_18_18_16_0_pointLimit_eq : pk1_18_18_16_0.pointLimit = 370249346880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_18_18_16_0.cutWeight 2) (fun _ => pk1_18_18_16_0.initialMass) pk1_18_18_16_0_pointTab pk1_18_18_16_0_pointRun]
  decide +kernel

private def pk1_18_18_16_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1457456327428, 102977136808, 26898533642, 160729438],
  ![1457456327428, 102977136808, 26898533642, 265921959],
  ![1569604536680, 108596423558, 26898533642, 401084289],
  ![1569604536680, 108596423558, 26898533642, 482182482],
  ![1569604536680, 108596423558, 26898533642, 760916200],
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
private def pk1_18_18_16_0_chTab (i : ℕ) : Mass := pk1_18_18_16_0_chTabList.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_18_18_16_0.chargedWeight i k = pk1_18_18_16_0_chTab i k :=
  running_eq_table 21 pk1_18_18_16_0.chargedWeight pk1_18_18_16_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_18_18_16_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 180039, 831768, [(180039, 102977136808), (105648, 0), (50970, 5619286750), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(831768, 26898533642), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 6210130014), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk1_18_18_16_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_18_18_16_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨206376, (68551505512899594133 / 925074009882624 : ℚ), 102977136808⟩,
  ⟨313234, 160217, (141552974847523910773 / 1188249132 : ℚ)⟩,
  ⟨434498, 160217, (253731149581930427509 / 1188249132 : ℚ)⟩,
  ⟨588888, 171763, (385872421449603970165 / 1188249132 : ℚ)⟩,
  ⟨657712, 171763, (449539715105765684341 / 1188249132 : ℚ)⟩,
  ⟨662396, 171763, (453872761768055895157 / 1188249132 : ℚ)⟩,
  ⟨722853, 172482, (509134832970424087669 / 1188249132 : ℚ)⟩,
  ⟨748377, 172482, (532746421998668182645 / 1188249132 : ℚ)⟩,
  ⟨765691, 172482, (548763153405775934581 / 1188249132 : ℚ)⟩,
  ⟨789655, (161403215254632663925 / 925074009882624 : ℚ), 478929049280⟩,
  ⟨(5525648301 / 6962 : ℚ), 175762, (1989834296564631450061549 / 4136295228492 : ℚ)⟩,
  ⟨831768, 175762, (606855026004375073909 / 1188249132 : ℚ)⟩
]
private theorem pk1_18_18_16_0_pointwise : pk1_18_18_16_0.Pointwise :=
  pointwise_of_checked pk1_18_18_16_0 pk1_18_18_16_0_chTab pk1_18_18_16_0_chRun pk1_18_18_16_0_frame pk1_18_18_16_0_v0 pk1_18_18_16_0_rest 117596216687277516
    (by decide +kernel) (by decide +kernel) (by rw [pk1_18_18_16_0_seedLimit_eq]; decide +kernel)

private theorem pk1_18_18_16_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_18_18_16_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_18_18_16_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_18_18_16_0.history (i.val + 1) k := by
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

theorem pk1_18_18_16_0_valid : pk1_18_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_18_18_16_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_16_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_18_18_16_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_18_18_16_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_18_18_16_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_18_18_16_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile where
  helperShape := ![⟨354, 491, 109, 6571⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14788, 180039, 831768, 4485760],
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
  degreeRates := [234457134, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1575853, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 160764017064821198
  prefixCap := 162605994800752408
  degCap := 302
  widCap := 3970

private def pk1_18_18_18_0_seedTabList : List Mass := [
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
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := pk1_18_18_18_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k :=
  running_eq_table 21 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = 600012551 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]
  decide +kernel

private def pk1_18_18_18_0_pointTabList : List Mass := [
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
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := pk1_18_18_18_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k :=
  running_eq_table 21 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 370249346880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]
  decide +kernel

private def pk1_18_18_18_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1189401040782, 97556927457, 25555827606, 171767977],
  ![1189401040782, 97556927457, 25555827606, 283953066],
  ![1484779059646, 105816680232, 25555827606, 425979308],
  ![1484779059646, 105816680232, 25555827606, 489174791],
  ![1484779059646, 105816680232, 25555827606, 760916200],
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
private def pk1_18_18_18_0_chTab (i : ℕ) : Mass := pk1_18_18_18_0_chTabList.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_18_18_18_0.chargedWeight i k = pk1_18_18_18_0_chTab i k :=
  running_eq_table 21 pk1_18_18_18_0.chargedWeight pk1_18_18_18_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_18_18_18_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 180039, 831768, [(180039, 97556927457), (97734, 0), (47176, 8259752775), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(831768, 25555827606), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 7552836050), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk1_18_18_18_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_18_18_18_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨206376, (74992064569483627465 / 925074009882624 : ℚ), 97556927457⟩,
  ⟨351969, 160217, (177385716620327351413 / 1188249132 : ℚ)⟩,
  ⟨434498, 160217, (253731149581930427509 / 1188249132 : ℚ)⟩,
  ⟨588888, 171763, (385872421449603970165 / 1188249132 : ℚ)⟩,
  ⟨657712, 171763, (449539715105765684341 / 1188249132 : ℚ)⟩,
  ⟨662396, 171763, (453872761768055895157 / 1188249132 : ℚ)⟩,
  ⟨722853, 172482, (509134832970424087669 / 1188249132 : ℚ)⟩,
  ⟨748377, 172482, (532746421998668182645 / 1188249132 : ℚ)⟩,
  ⟨765691, 172482, (548763153405775934581 / 1188249132 : ℚ)⟩,
  ⟨789655, (161403215254632663925 / 925074009882624 : ℚ), 478929049280⟩,
  ⟨(5525648301 / 6962 : ℚ), 175762, (1989834296564631450061549 / 4136295228492 : ℚ)⟩,
  ⟨831768, 175762, (606855026004375073909 / 1188249132 : ℚ)⟩
]
private theorem pk1_18_18_18_0_pointwise : pk1_18_18_18_0.Pointwise :=
  pointwise_of_checked pk1_18_18_18_0 pk1_18_18_18_0_chTab pk1_18_18_18_0_chRun pk1_18_18_18_0_frame pk1_18_18_18_0_v0 pk1_18_18_18_0_rest 117596216687277516
    (by decide +kernel) (by decide +kernel) (by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel)

private theorem pk1_18_18_18_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_18_18_18_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_18_18_18_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_18_18_18_0.history (i.val + 1) k := by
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

theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_18_18_18_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_18_18_18_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_18_18_18_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_18_18_18_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_18_16_16_0
def pk1_18_16_16_0 : Profile where
  helperShape := ![⟨354, 491, 109, 7176⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14788, 182459, 844473, 4614625],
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
  degreeRates := [267865583, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1354600, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 172765993161189021
  prefixCap := 174635047783694936
  degCap := 302
  widCap := 3970

private def pk1_18_16_16_0_seedTabList : List Mass := [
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
private def pk1_18_16_16_0_seedTab (i : ℕ) : Mass := pk1_18_16_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 0) i k = pk1_18_16_16_0_seedTab i k :=
  running_eq_table 21 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_18_16_16_0_seedLimit_eq : pk1_18_16_16_0.seedLimit = 631269601 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0.history pk1_18_16_16_0_seedTab pk1_18_16_16_0_seedRun]
  decide +kernel

private def pk1_18_16_16_0_pointTabList : List Mass := [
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
private def pk1_18_16_16_0_pointTab (i : ℕ) : Mass := pk1_18_16_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 2) i k = pk1_18_16_16_0_pointTab i k :=
  running_eq_table 21 (pk1_18_16_16_0.cutWeight 2) pk1_18_16_16_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_18_16_16_0_pointLimit_eq : pk1_18_16_16_0.pointLimit = 376510548750 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_18_16_16_0.cutWeight 2) (fun _ => pk1_18_16_16_0.initialMass) pk1_18_16_16_0_pointTab pk1_18_16_16_0_pointRun]
  decide +kernel

private def pk1_18_16_16_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1922203423608, 112045262306, 29197348547, 147651400],
  ![1922203423608, 112045262306, 29197348547, 239603473],
  ![1922203423608, 113202320942, 29197348547, 368668813],
  ![1922203423608, 113202320942, 29197348547, 482182482],
  ![1922203423608, 113202320942, 29197348547, 760916200],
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
private def pk1_18_16_16_0_chTab (i : ℕ) : Mass := pk1_18_16_16_0_chTabList.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_18_16_16_0.chargedWeight i k = pk1_18_16_16_0_chTab i k :=
  running_eq_table 21 pk1_18_16_16_0.chargedWeight pk1_18_16_16_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_18_16_16_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 182459, 844473, [(182459, 112045262306), (117713, 0), (56756, 1157058636), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(844473, 29197348547), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 3911315109), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk1_18_16_16_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_18_16_16_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨219081, (69529378556592764317 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨266884, (113750691451011839389 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨447203, (158416238997571082917 / 925074009882624 : ℚ), 214837572060⟩,
  ⟨601593, 174183, (395386807641246758005 / 1188249132 : ℚ)⟩,
  ⟨670417, 174183, (459054101297408472181 / 1188249132 : ℚ)⟩,
  ⟨675101, 174183, (463387147959698682997 / 1188249132 : ℚ)⟩,
  ⟨735558, 174902, (518649219162066875509 / 1188249132 : ℚ)⟩,
  ⟨761082, 174902, (542260808190310970485 / 1188249132 : ℚ)⟩,
  ⟨778396, 174902, (558277539597418722421 / 1188249132 : ℚ)⟩,
  ⟨802360, 178182, (577411770417830917237 / 1188249132 : ℚ)⟩,
  ⟨(5614100511 / 6962 : ℚ), 178182, (2022953874897739994532589 / 4136295228492 : ℚ)⟩,
  ⟨844473, 178182, (616369412196017861749 / 1188249132 : ℚ)⟩
]
private theorem pk1_18_16_16_0_pointwise : pk1_18_16_16_0.Pointwise :=
  pointwise_of_checked pk1_18_16_16_0 pk1_18_16_16_0_chTab pk1_18_16_16_0_chRun pk1_18_16_16_0_frame pk1_18_16_16_0_v0 pk1_18_16_16_0_rest 120512320982003037
    (by decide +kernel) (by decide +kernel) (by rw [pk1_18_16_16_0_seedLimit_eq]; decide +kernel)

private theorem pk1_18_16_16_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_18_16_16_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_18_16_16_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_18_16_16_0.history (i.val + 1) k := by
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

theorem pk1_18_16_16_0_valid : pk1_18_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_18_16_16_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_16_16_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_18_16_16_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_18_16_16_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_18_16_16_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_18_16_16_0

section Prof_pk1_30_0_0_0
def pk1_30_0_0_0 : Profile where
  helperShape := ![⟨354, 491, 109, 7176⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 9382⟩, ⟨1200, 1673, 368, 17772⟩, ⟨2387, 3322, 747, 40206⟩]
  historyTable := [
    ![14788, 182459, 844473, 4614625],
    ![8316, 117713, 625392, 3305124],
    ![3993, 56756, 577589, 3305124],
    ![3576, 47138, 373763, 2142224],
    ![2448, 32255, 242880, 1294716],
    ![1403, 18663, 163860, 952461],
    ![1403, 18663, 163860, 952461],
    ![1348, 18663, 159890, 952461],
    ![1098, 12518, 107335, 528314],
    ![692, 7939, 80044, 407215],
    ![497, 7939, 80044, 407215],
    ![497, 7939, 80044, 336896],
    ![457, 7939, 80044, 336896],
    ![457, 7227, 66077, 286381],
    ![302, 7227, 66077, 286381],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [267865583, 172809710, 159019063, 117873895, 78646016, 98083276, 98083276, 107151391, 75348926, 61128803, 97298542, 98238369, 95876782, 93677579, 80111256, 118724248, 124420464, 122236098, 175171314, 180408621, 172885309]
  heightRates := [1354600, 2198197, 2416717, 3322653, 5078964, 4035201, 4035201, 3676590, 5306652, 6588483, 4068318, 4028656, 4128319, 4229518, 4977779, 3298885, 3139666, 3200722, 2169722, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4855958720]
  lossCap := 177965722627049848
  prefixCap := 179834777249555763
  degCap := 302
  widCap := 4836

private def pk1_30_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7176, 382, 109, 0],
  ![7176, 382, 109, 0],
  ![9382, 544, 157, 0],
  ![9382, 544, 157, 0],
  ![9382, 544, 157, 0],
  ![18764, 1088, 314, 0],
  ![18764, 1088, 314, 0],
  ![18764, 1305, 368, 0],
  ![18764, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![35544, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![71088, 5220, 1472, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![106632, 7830, 2208, 0],
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def pk1_30_0_0_0_seedTab (i : ℕ) : Mass := pk1_30_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 0) i k = pk1_30_0_0_0_seedTab i k :=
  running_eq_table 21 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_0_0_0_seedLimit_eq : pk1_30_0_0_0.seedLimit = 634507762 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0.history pk1_30_0_0_0_seedTab pk1_30_0_0_0_seedRun]
  decide +kernel

private def pk1_30_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7176, 491],
  ![0, 0, 7176, 491],
  ![0, 0, 9382, 701],
  ![0, 0, 9382, 701],
  ![0, 0, 9382, 701],
  ![0, 0, 18764, 1402],
  ![0, 0, 18764, 1402],
  ![0, 0, 18764, 1673],
  ![0, 0, 18764, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 35544, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 71088, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 106632, 10038],
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def pk1_30_0_0_0_pointTab (i : ℕ) : Mass := pk1_30_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 2) i k = pk1_30_0_0_0_pointTab i k :=
  running_eq_table 21 (pk1_30_0_0_0.cutWeight 2) pk1_30_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_0_0_0_pointLimit_eq : pk1_30_0_0_0.pointLimit = 376510548750 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_0_0_0.cutWeight 2) (fun _ => pk1_30_0_0_0.initialMass) pk1_30_0_0_0_pointTab pk1_30_0_0_0_pointRun]
  decide +kernel

private def pk1_30_0_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1922203423608, 112045262306, 29197348547, 147651400],
  ![1922203423608, 112045262306, 29197348547, 239603473],
  ![1922203423608, 112045262306, 29197348547, 379424569],
  ![1922203423608, 112045262306, 29197348547, 521656521],
  ![1922203423608, 112045262306, 29197348547, 797397348],
  ![1922203423608, 182431115852, 30798148664, 1267053114],
  ![1922203423608, 182431115852, 30798148664, 1267053114],
  ![1922203423608, 205172922735, 39431711888, 1352985120],
  ![1922203423608, 205172922735, 39431711888, 1952847936],
  ![1922203423608, 282685187349, 39431711888, 2424561744],
  ![3458379376848, 398553489612, 71611726912, 2994282048],
  ![3677553343515, 407214880450, 72303439584, 2994282048],
  ![3677553343515, 407214880450, 72303439584, 3038442784],
  ![5269832206645, 479151301015, 72303439584, 3159449946],
  ![5269832206645, 479151301015, 72303439584, 3718400913],
  ![8439869341824, 854251711440, 174762093056, 4855958720],
  ![10904831567280, 915941416170, 185884173216, 4855958720],
  ![10904831567280, 915941416170, 185884173216, 4855958720],
  ![18678867554448, 1602953184924, 386778261312, 4855958720],
  ![21760527047778, 1647747098721, 404295719661, 4855958720],
  ![67598155819000, 1647747098721, 404295719661, 4855958720]
]
private def pk1_30_0_0_0_chTab (i : ℕ) : Mass := pk1_30_0_0_0_chTabList.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_30_0_0_0.chargedWeight i k = pk1_30_0_0_0_chTab i k :=
  running_eq_table 21 pk1_30_0_0_0.chargedWeight pk1_30_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_30_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 182459, 844473, [(182459, 112045262306), (117713, 0), (56756, 0), (47138, 0), (32255, 0), (18663, 70385853546), (18663, 0), (18663, 22741806883), (12518, 0), (7939, 77512264614), (7939, 115868302263), (7939, 8661390838), (7939, 0), (7227, 71936420565), (7227, 0), (5118, 375100410425), (5118, 61689704730), (5118, 0), (5059, 687011768754), (5059, 44793913797), ((20335942 / 4205 : ℚ), 0)], [(844473, 29197348547), (625392, 0), (577589, 0), (373763, 0), (242880, 0), (163860, 1600800117), (163860, 0), (159890, 8633563224), (107335, 0), (80044, 0), (80044, 32180015024), (80044, 691712672), (80044, 0), (66077, 0), (66077, 0), (47921, 102458653472), (47921, 11122080160), (47921, 0), (46810, 200894088096), (46810, 17517458349), ((161698350 / 3721 : ℚ), 0)]⟩
private def pk1_30_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_30_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨219081, (69529378556592764317 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨266884, (113750691451011839389 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨470710, 174520, (273998596064448836725 / 1188249132 : ℚ)⟩,
  ⟨601593, 174520, (395075057699916313717 / 1188249132 : ℚ)⟩,
  ⟨680613, 174520, (468174405960841262197 / 1188249132 : ℚ)⟩,
  ⟨684583, 174520, (471846949780075279477 / 1188249132 : ℚ)⟩,
  ⟨737138, 175232, (519805561674420155509 / 1188249132 : ℚ)⟩,
  ⟨764429, 175232, (545051756478126847093 / 1188249132 : ℚ)⟩,
  ⟨778396, 175232, (557972265174157456501 / 1188249132 : ℚ)⟩,
  ⟨796552, 177341, (572816927810743923829 / 1188249132 : ℚ)⟩,
  ⟨797663, 177341, (573844685035723519093 / 1188249132 : ℚ)⟩,
  ⟨(2980585683 / 3721 : ℚ), 177341, (2146822532284118767220893 / 4421475020172 : ℚ)⟩,
  ⟨844473, 177341, (617147399438329148533 / 1188249132 : ℚ)⟩
]
private theorem pk1_30_0_0_0_pointwise : pk1_30_0_0_0.Pointwise :=
  pointwise_of_checked pk1_30_0_0_0 pk1_30_0_0_0_chTab pk1_30_0_0_0_chRun pk1_30_0_0_0_frame pk1_30_0_0_0_v0 pk1_30_0_0_0_rest 125255414020646072
    (by decide +kernel) (by decide +kernel) (by rw [pk1_30_0_0_0_seedLimit_eq]; decide +kernel)

private theorem pk1_30_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_30_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_30_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_30_0_0_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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

theorem pk1_30_0_0_0_valid : pk1_30_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_30_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_30_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_30_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_30_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_30_0_0_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile where
  helperShape := ![⟨354, 491, 109, 6571⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 7705⟩, ⟨1200, 1673, 368, 14760⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14788, 180039, 831768, 4485760],
    ![8316, 105648, 625392, 3305124],
    ![3993, 50970, 518534, 2933806],
    ![3576, 42317, 335565, 1759309],
    ![2448, 28969, 242880, 1218816],
    ![1403, 16781, 147291, 782212],
    ![1403, 16781, 147291, 782212],
    ![1348, 16781, 144483, 782212],
    ![1098, 11394, 107335, 517537],
    ![692, 7229, 72975, 338200],
    ![497, 7229, 72975, 338200],
    ![497, 7229, 72975, 305813],
    ![457, 7229, 72975, 305813],
    ![457, 6531, 59946, 255138],
    ![302, 6531, 59946, 255138],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [246775538, 157639560, 139903583, 103257233, 72753136, 86127332, 86127332, 94965429, 70574930, 57600861, 87248730, 91182485, 86067930, 87305522, 70207309, 102146356, 111412162, 102164016, 153219534, 153246024, 165239189]
  heightRates := [1474582, 2439651, 2771816, 3816852, 5506825, 4617743, 4617743, 4166779, 5679928, 7004863, 4553677, 4355327, 4621270, 4550814, 5709143, 3863733, 3528693, 3862987, 2513133, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5771302578]
  lossCap := 161887791461099728
  prefixCap := 163729769197030938
  degCap := 302
  widCap := 3970

private def pk1_30_30_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5906, 382, 109, 0],
  ![5906, 382, 109, 0],
  ![7705, 544, 157, 0],
  ![7705, 544, 157, 0],
  ![7705, 544, 157, 0],
  ![15410, 1088, 314, 0],
  ![15410, 1088, 314, 0],
  ![15410, 1305, 368, 0],
  ![15410, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![30798, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![59040, 5220, 1472, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![88560, 7830, 2208, 0],
  ![88560, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := pk1_30_30_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k :=
  running_eq_table 21 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = 587444570 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]
  decide +kernel

private def pk1_30_30_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5906, 491],
  ![0, 0, 5906, 491],
  ![0, 0, 7705, 701],
  ![0, 0, 7705, 701],
  ![0, 0, 7705, 701],
  ![0, 0, 15410, 1402],
  ![0, 0, 15410, 1402],
  ![0, 0, 15410, 1673],
  ![0, 0, 15410, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 30798, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 59040, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 88560, 10038],
  ![0, 0, 88560, 10038],
  ![0, 0, 391000, 10038]
]
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := pk1_30_30_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k :=
  running_eq_table 21 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 370249346880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]
  decide +kernel

private def pk1_30_30_16_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1457456327428, 102977136808, 26898533642, 160729438],
  ![1457456327428, 102977136808, 26898533642, 265921959],
  ![1457456327428, 102977136808, 26898533642, 435175112],
  ![1457456327428, 102977136808, 26898533642, 599245764],
  ![1457456327428, 102977136808, 26898533642, 864571525],
  ![1457456327428, 164865956846, 27043982248, 1449971302],
  ![1457456327428, 164865956846, 27043982248, 1449971302],
  ![1457456327428, 185431542885, 34947277872, 1533374672],
  ![1457456327428, 185431542885, 34947277872, 2090213504],
  ![1773991317078, 290904894279, 34947277872, 2577789584],
  ![2575582509600, 362143730340, 64215065280, 3351506272],
  ![3413416325975, 401027952095, 67110308960, 3351506272],
  ![3413416325975, 401027952095, 67110308960, 3401254720],
  ![4911372140110, 480817760720, 67110308960, 3401254720],
  ![4911372140110, 480817760720, 67110308960, 4264729821],
  ![6030720858240, 761318774640, 150359436032, 5687414976],
  ![9764718938490, 883044932285, 166449770028, 5687414976],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![13569121931040, 1422272009700, 338308731072, 5771302578],
  ![13569121931040, 1422272009700, 343424339784, 5771302578],
  ![64608522899000, 1440704596305, 343424339784, 5771302578]
]
private def pk1_30_30_16_0_chTab (i : ℕ) : Mass := pk1_30_30_16_0_chTabList.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_30_30_16_0.chargedWeight i k = pk1_30_30_16_0_chTab i k :=
  running_eq_table 21 pk1_30_30_16_0.chargedWeight pk1_30_30_16_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_30_30_16_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 180039, 831768, [(180039, 102977136808), (105648, 0), (50970, 0), (42317, 0), (28969, 0), (16781, 61888820038), (16781, 0), (16781, 20565586039), (11394, 0), (7229, 105473351394), (7229, 71238836061), (7229, 38884221755), (7229, 0), (6531, 79789808625), (6531, 0), (4277, 280501013920), (4277, 121726157645), (4277, 0), (4277, 539227077415), (4277, 0), ((66783493 / 16820 : ℚ), 18432586605)], [(831768, 26898533642), (625392, 0), (518534, 0), (335565, 0), (242880, 0), (147291, 145448606), (147291, 0), (144483, 7903295624), (107335, 0), (72975, 0), (72975, 29267787408), (72975, 2895243680), (72975, 0), (59946, 0), (59946, 0), (42113, 83249127072), (42113, 16090333996), (42113, 0), (42113, 171858961044), (42113, 5115608712), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk1_30_30_16_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_30_30_16_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨206376, (68551505512899594133 / 925074009882624 : ℚ), 102977136808⟩,
  ⟨313234, 163258, (138739824783470851189 / 1188249132 : ℚ)⟩,
  ⟨496203, 172810, (299163384355285857397 / 1188249132 : ℚ)⟩,
  ⟨588888, 172810, (384903868961256862837 / 1188249132 : ℚ)⟩,
  ⟨684477, 172810, (473330768491927008373 / 1188249132 : ℚ)⟩,
  ⟨687285, 172810, (475928376311677416565 / 1188249132 : ℚ)⟩,
  ⟨724433, 173508, (509647323971899061365 / 1188249132 : ℚ)⟩,
  ⟨758793, 173508, (541432866951466022005 / 1188249132 : ℚ)⟩,
  ⟨771822, 173508, (553485656226226730101 / 1188249132 : ℚ)⟩,
  ⟨789655, 173508, (569982501044463563893 / 1188249132 : ℚ)⟩,
  ⟨(5525648301 / 6962 : ℚ), 175762, (1989834296564631450061549 / 4136295228492 : ℚ)⟩,
  ⟨831768, 175762, (606855026004375073909 / 1188249132 : ℚ)⟩
]
private theorem pk1_30_30_16_0_pointwise : pk1_30_30_16_0.Pointwise :=
  pointwise_of_checked pk1_30_30_16_0 pk1_30_30_16_0_chTab pk1_30_30_16_0_chRun pk1_30_30_16_0_frame pk1_30_30_16_0_v0 pk1_30_30_16_0_rest 116651313736919787
    (by decide +kernel) (by decide +kernel) (by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel)

private theorem pk1_30_30_16_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_30_30_16_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_30_30_16_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_30_30_16_0.history (i.val + 1) k := by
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

theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_30_30_16_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_30_30_16_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_30_30_16_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_30_30_16_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile where
  helperShape := ![⟨354, 491, 109, 6571⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14788, 180039, 831768, 4485760],
    ![8316, 97734, 625392, 3305124],
    ![3993, 47176, 479799, 2520013],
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [234457134, 147689184, 127413868, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1575853, 2605074, 3055995, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 158030045259182162
  prefixCap := 159872022995113372
  degCap := 302
  widCap := 3970

private def pk1_30_30_30_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5073, 382, 109, 0],
  ![5073, 382, 109, 0],
  ![6617, 544, 157, 0],
  ![6617, 544, 157, 0],
  ![6617, 544, 157, 0],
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 7830, 2208, 0],
  ![87645, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := pk1_30_30_30_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k :=
  running_eq_table 21 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = 566757824 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]
  decide +kernel

private def pk1_30_30_30_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5073, 491],
  ![0, 0, 5073, 491],
  ![0, 0, 6617, 701],
  ![0, 0, 6617, 701],
  ![0, 0, 6617, 701],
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 10038],
  ![0, 0, 87645, 10038],
  ![0, 0, 391000, 10038]
]
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := pk1_30_30_30_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k :=
  running_eq_table 21 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 370249346880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]
  decide +kernel

private def pk1_30_30_30_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1189401040782, 97556927457, 25555827606, 171767977],
  ![1189401040782, 97556927457, 25555827606, 283953066],
  ![1189401040782, 97556927457, 25555827606, 479791215],
  ![1189401040782, 97556927457, 25555827606, 663269893],
  ![1189401040782, 97556927457, 25555827606, 913907205],
  ![1189401040782, 152885164468, 25555827606, 1581930116],
  ![1189401040782, 152885164468, 25555827606, 1581930116],
  ![1189401040782, 172925224185, 32117763776, 1675237200],
  ![1189401040782, 172925224185, 32117763776, 2182040176],
  ![1709298300996, 296472287628, 32117763776, 2677067888],
  ![2107536105580, 339345711980, 59811312320, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 4484441943],
  ![5185784009616, 727042900292, 147171166464, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![11668014021636, 1373999032032, 331135124544, 5821964608],
  ![13107592170792, 1398743705769, 343424339784, 5821964608],
  ![64608522899000, 1440704596305, 343424339784, 5821964608]
]
private def pk1_30_30_30_0_chTab (i : ℕ) : Mass := pk1_30_30_30_0_chTabList.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_30_30_30_0.chargedWeight i k = pk1_30_30_30_0_chTab i k :=
  running_eq_table 21 pk1_30_30_30_0.chargedWeight pk1_30_30_30_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_30_30_30_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 180039, 831768, [(180039, 97556927457), (97734, 0), (47176, 0), (39189, 0), (26836, 0), (15560, 55328237011), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(831768, 25555827606), (625392, 0), (479799, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 6561936170), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk1_30_30_30_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_30_30_30_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨206376, (74992064569483627465 / 925074009882624 : ℚ), 97556927457⟩,
  ⟨351969, 164479, (173443051190207607925 / 1188249132 : ℚ)⟩,
  ⟨520985, 173233, (321697262162016695413 / 1188249132 : ℚ)⟩,
  ⟨588888, 173233, (384512562655076512885 / 1188249132 : ℚ)⟩,
  ⟨692460, 173923, (479686026939820635253 / 1188249132 : ℚ)⟩,
  ⟨697281, 173923, (484145808741464765557 / 1188249132 : ℚ)⟩,
  ⟨724433, 173923, (509263418257797772405 / 1188249132 : ℚ)⟩,
  ⟨763001, 173923, (544941672670950814837 / 1188249132 : ℚ)⟩,
  ⟨774794, 173923, (555851070469496599669 / 1188249132 : ℚ)⟩,
  ⟨789655, 173923, (569598595330362274933 / 1188249132 : ℚ)⟩,
  ⟨(5525648301 / 6962 : ℚ), 173923, (1995756212418261650672365 / 4136295228492 : ℚ)⟩,
  ⟨831768, 175762, (606855026004375073909 / 1188249132 : ℚ)⟩
]
private theorem pk1_30_30_30_0_pointwise : pk1_30_30_30_0.Pointwise :=
  pointwise_of_checked pk1_30_30_30_0 pk1_30_30_30_0_chTab pk1_30_30_30_0_chRun pk1_30_30_30_0_frame pk1_30_30_30_0_v0 pk1_30_30_30_0_rest 116647878119522725
    (by decide +kernel) (by decide +kernel) (by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel)

private theorem pk1_30_30_30_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_30_30_30_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_30_30_30_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_30_30_30_0.history (i.val + 1) k := by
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

theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_30_30_30_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_30_30_30_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_30_30_30_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_30_30_30_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk1_30_28_16_0
def pk1_30_28_16_0 : Profile where
  helperShape := ![⟨354, 491, 109, 7176⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 7705⟩, ⟨1200, 1673, 368, 14760⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14788, 182459, 844473, 4614625],
    ![8316, 117713, 625392, 3305124],
    ![3993, 56756, 577589, 3305124],
    ![3576, 42317, 335565, 1759309],
    ![2448, 28969, 242880, 1218816],
    ![1403, 16781, 147291, 782212],
    ![1403, 16781, 147291, 782212],
    ![1348, 16781, 144483, 782212],
    ![1098, 11394, 107335, 517537],
    ![692, 7229, 72975, 338200],
    ![497, 7229, 72975, 338200],
    ![497, 7229, 72975, 305813],
    ![457, 7229, 72975, 305813],
    ![457, 6531, 59946, 255138],
    ![302, 6531, 59946, 255138],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [267865583, 172809710, 152322802, 103257233, 72753136, 86127332, 86127332, 94965429, 70574930, 57600861, 87248730, 91182485, 86067930, 87305522, 70207309, 102146356, 111412162, 102164016, 153219534, 153246024, 165239189]
  heightRates := [1354600, 2198197, 2528041, 3816852, 5506825, 4617743, 4617743, 4166779, 5679928, 7004863, 4553677, 4355327, 4621270, 4550814, 5709143, 3863733, 3528693, 3862987, 2513133, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5771302578]
  lossCap := 171387250758075476
  prefixCap := 173256305380581391
  degCap := 302
  widCap := 3970

private def pk1_30_28_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7176, 382, 109, 0],
  ![7176, 382, 109, 0],
  ![7705, 544, 157, 0],
  ![7705, 544, 157, 0],
  ![7705, 544, 157, 0],
  ![15410, 1088, 314, 0],
  ![15410, 1088, 314, 0],
  ![15410, 1305, 368, 0],
  ![15410, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![30798, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![59040, 5220, 1472, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![88560, 7830, 2208, 0],
  ![88560, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def pk1_30_28_16_0_seedTab (i : ℕ) : Mass := pk1_30_28_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 0) i k = pk1_30_28_16_0_seedTab i k :=
  running_eq_table 21 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_28_16_0_seedLimit_eq : pk1_30_28_16_0.seedLimit = 607235477 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0.history pk1_30_28_16_0_seedTab pk1_30_28_16_0_seedRun]
  decide +kernel

private def pk1_30_28_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7176, 491],
  ![0, 0, 7176, 491],
  ![0, 0, 7705, 701],
  ![0, 0, 7705, 701],
  ![0, 0, 7705, 701],
  ![0, 0, 15410, 1402],
  ![0, 0, 15410, 1402],
  ![0, 0, 15410, 1673],
  ![0, 0, 15410, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 30798, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 59040, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 88560, 10038],
  ![0, 0, 88560, 10038],
  ![0, 0, 391000, 10038]
]
private def pk1_30_28_16_0_pointTab (i : ℕ) : Mass := pk1_30_28_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 2) i k = pk1_30_28_16_0_pointTab i k :=
  running_eq_table 21 (pk1_30_28_16_0.cutWeight 2) pk1_30_28_16_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_28_16_0_pointLimit_eq : pk1_30_28_16_0.pointLimit = 376510548750 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_28_16_0.cutWeight 2) (fun _ => pk1_30_28_16_0.initialMass) pk1_30_28_16_0_pointTab pk1_30_28_16_0_pointRun]
  decide +kernel

private def pk1_30_28_16_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1922203423608, 112045262306, 29197348547, 147651400],
  ![1922203423608, 112045262306, 29197348547, 239603473],
  ![1922203423608, 112045262306, 29197348547, 396902437],
  ![1922203423608, 112045262306, 29197348547, 599245764],
  ![1922203423608, 112045262306, 29197348547, 864571525],
  ![1922203423608, 164865956846, 29197348547, 1449971302],
  ![1922203423608, 164865956846, 29197348547, 1449971302],
  ![1922203423608, 185431542885, 34947277872, 1533374672],
  ![1922203423608, 185431542885, 34947277872, 2090213504],
  ![1922203423608, 290904894279, 34947277872, 2577789584],
  ![2575582509600, 362143730340, 64215065280, 3351506272],
  ![3413416325975, 401027952095, 67110308960, 3351506272],
  ![3413416325975, 401027952095, 67110308960, 3401254720],
  ![4911372140110, 480817760720, 67110308960, 3401254720],
  ![4911372140110, 480817760720, 67110308960, 4264729821],
  ![6030720858240, 761318774640, 150359436032, 5687414976],
  ![9764718938490, 883044932285, 166449770028, 5687414976],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![13569121931040, 1422272009700, 338308731072, 5771302578],
  ![13569121931040, 1422272009700, 343424339784, 5771302578],
  ![64608522899000, 1440704596305, 343424339784, 5771302578]
]
private def pk1_30_28_16_0_chTab (i : ℕ) : Mass := pk1_30_28_16_0_chTabList.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_30_28_16_0.chargedWeight i k = pk1_30_28_16_0_chTab i k :=
  running_eq_table 21 pk1_30_28_16_0.chargedWeight pk1_30_28_16_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_30_28_16_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 182459, 844473, [(182459, 112045262306), (117713, 0), (56756, 0), (42317, 0), (28969, 0), (16781, 52820694540), (16781, 0), (16781, 20565586039), (11394, 0), (7229, 105473351394), (7229, 71238836061), (7229, 38884221755), (7229, 0), (6531, 79789808625), (6531, 0), (4277, 280501013920), (4277, 121726157645), (4277, 0), (4277, 539227077415), (4277, 0), ((66783493 / 16820 : ℚ), 18432586605)], [(844473, 29197348547), (625392, 0), (577589, 0), (335565, 0), (242880, 0), (147291, 0), (147291, 0), (144483, 5749929325), (107335, 0), (72975, 0), (72975, 29267787408), (72975, 2895243680), (72975, 0), (59946, 0), (59946, 0), (42113, 83249127072), (42113, 16090333996), (42113, 0), (42113, 171858961044), (42113, 5115608712), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk1_30_28_16_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_30_28_16_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨219081, (69529378556592764317 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨266884, (113750691451011839389 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨508908, 175230, (308677770546928645237 / 1188249132 : ℚ)⟩,
  ⟨601593, 175230, (394418255152899650677 / 1188249132 : ℚ)⟩,
  ⟨697182, 175928, (482199453024671724661 / 1188249132 : ℚ)⟩,
  ⟨699990, 175928, (484797060844422132853 / 1188249132 : ℚ)⟩,
  ⟨737138, 175928, (519161710163541849205 / 1188249132 : ℚ)⟩,
  ⟨771498, 175928, (550947253143108809845 / 1188249132 : ℚ)⟩,
  ⟨784527, 175928, (563000042417869517941 / 1188249132 : ℚ)⟩,
  ⟨802360, 178182, (577411770417830917237 / 1188249132 : ℚ)⟩,
  ⟨(5614100511 / 6962 : ℚ), 178182, (2022953874897739994532589 / 4136295228492 : ℚ)⟩,
  ⟨844473, 178182, (616369412196017861749 / 1188249132 : ℚ)⟩
]
private theorem pk1_30_28_16_0_pointwise : pk1_30_28_16_0.Pointwise :=
  pointwise_of_checked pk1_30_28_16_0 pk1_30_28_16_0_chTab pk1_30_28_16_0_chRun pk1_30_28_16_0_frame pk1_30_28_16_0_v0 pk1_30_28_16_0_rest 119563525623228637
    (by decide +kernel) (by decide +kernel) (by rw [pk1_30_28_16_0_seedLimit_eq]; decide +kernel)

private theorem pk1_30_28_16_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_30_28_16_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_30_28_16_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_30_28_16_0.history (i.val + 1) k := by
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

theorem pk1_30_28_16_0_valid : pk1_30_28_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_30_28_16_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_16_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_30_28_16_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_30_28_16_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_30_28_16_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_30_28_16_0

section Prof_pk1_30_28_28_0
def pk1_30_28_28_0 : Profile where
  helperShape := ![⟨354, 491, 109, 7176⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14788, 182459, 844473, 4614625],
    ![8316, 117713, 625392, 3305124],
    ![3993, 56756, 577589, 3305124],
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [267865583, 172809710, 147978418, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1354600, 2198197, 2600266, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 171325511664241863
  prefixCap := 173194566286747778
  degCap := 302
  widCap := 3970

private def pk1_30_28_28_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7176, 382, 109, 0],
  ![7176, 382, 109, 0],
  ![7176, 544, 157, 0],
  ![7176, 544, 157, 0],
  ![7176, 544, 157, 0],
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 7830, 2208, 0],
  ![87645, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def pk1_30_28_28_0_seedTab (i : ℕ) : Mass := pk1_30_28_28_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_28_28_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_28_0.cutWeight 0) i k = pk1_30_28_28_0_seedTab i k :=
  running_eq_table 21 (pk1_30_28_28_0.cutWeight 0) pk1_30_28_28_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_28_28_0_seedLimit_eq : pk1_30_28_28_0.seedLimit = 599462684 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_28_28_0.cutWeight 0) pk1_30_28_28_0.history pk1_30_28_28_0_seedTab pk1_30_28_28_0_seedRun]
  decide +kernel

private def pk1_30_28_28_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7176, 491],
  ![0, 0, 7176, 491],
  ![0, 0, 7176, 701],
  ![0, 0, 7176, 701],
  ![0, 0, 7176, 701],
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 10038],
  ![0, 0, 87645, 10038],
  ![0, 0, 391000, 10038]
]
private def pk1_30_28_28_0_pointTab (i : ℕ) : Mass := pk1_30_28_28_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_28_28_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_28_0.cutWeight 2) i k = pk1_30_28_28_0_pointTab i k :=
  running_eq_table 21 (pk1_30_28_28_0.cutWeight 2) pk1_30_28_28_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_28_28_0_pointLimit_eq : pk1_30_28_28_0.pointLimit = 376510548750 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_28_28_0.cutWeight 2) (fun _ => pk1_30_28_28_0.initialMass) pk1_30_28_28_0_pointTab pk1_30_28_28_0_pointRun]
  decide +kernel

private def pk1_30_28_28_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1922203423608, 112045262306, 29197348547, 147651400],
  ![1922203423608, 112045262306, 29197348547, 239603473],
  ![1922203423608, 112045262306, 29197348547, 408241762],
  ![1922203423608, 112045262306, 29197348547, 663269893],
  ![1922203423608, 112045262306, 29197348547, 913907205],
  ![1922203423608, 152885164468, 29197348547, 1581930116],
  ![1922203423608, 152885164468, 29197348547, 1581930116],
  ![1922203423608, 172925224185, 32117763776, 1675237200],
  ![1922203423608, 172925224185, 32117763776, 2182040176],
  ![1922203423608, 296472287628, 32117763776, 2677067888],
  ![2107536105580, 339345711980, 59811312320, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 4484441943],
  ![5185784009616, 727042900292, 147171166464, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![11668014021636, 1373999032032, 331135124544, 5821964608],
  ![13107592170792, 1398743705769, 343424339784, 5821964608],
  ![64608522899000, 1440704596305, 343424339784, 5821964608]
]
private def pk1_30_28_28_0_chTab (i : ℕ) : Mass := pk1_30_28_28_0_chTabList.getD i (fun _ => 0)
private theorem pk1_30_28_28_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_30_28_28_0.chargedWeight i k = pk1_30_28_28_0_chTab i k :=
  running_eq_table 21 pk1_30_28_28_0.chargedWeight pk1_30_28_28_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_30_28_28_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 182459, 844473, [(182459, 112045262306), (117713, 0), (56756, 0), (39189, 0), (26836, 0), (15560, 40839902162), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(844473, 29197348547), (625392, 0), (577589, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2920415229), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk1_30_28_28_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_30_28_28_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨219081, (69529378556592764317 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨266884, (113750691451011839389 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨533690, 175653, (331211648353659483253 / 1188249132 : ℚ)⟩,
  ⟨601593, 175653, (394026948846719300725 / 1188249132 : ℚ)⟩,
  ⟨705165, 176343, (489200413131463423093 / 1188249132 : ℚ)⟩,
  ⟨709986, 176343, (493660194933107553397 / 1188249132 : ℚ)⟩,
  ⟨737138, 176343, (518777804449440560245 / 1188249132 : ℚ)⟩,
  ⟨775706, 176343, (554456058862593602677 / 1188249132 : ℚ)⟩,
  ⟨787499, 176343, (565365456661139387509 / 1188249132 : ℚ)⟩,
  ⟨802360, 178182, (577411770417830917237 / 1188249132 : ℚ)⟩,
  ⟨(5614100511 / 6962 : ℚ), 178182, (2022953874897739994532589 / 4136295228492 : ℚ)⟩,
  ⟨844473, 178182, (616369412196017861749 / 1188249132 : ℚ)⟩
]
private theorem pk1_30_28_28_0_pointwise : pk1_30_28_28_0.Pointwise :=
  pointwise_of_checked pk1_30_28_28_0 pk1_30_28_28_0_chTab pk1_30_28_28_0_chRun pk1_30_28_28_0_frame pk1_30_28_28_0_v0 pk1_30_28_28_0_rest 119556313754644989
    (by decide +kernel) (by decide +kernel) (by rw [pk1_30_28_28_0_seedLimit_eq]; decide +kernel)

private theorem pk1_30_28_28_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_30_28_28_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_30_28_28_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_30_28_28_0.history (i.val + 1) k := by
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

theorem pk1_30_28_28_0_valid : pk1_30_28_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_30_28_28_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_28_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_30_28_28_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_30_28_28_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_30_28_28_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_30_28_28_0

section Prof_pk1_30_16_16_0
def pk1_30_16_16_0 : Profile where
  helperShape := ![⟨354, 491, 109, 7176⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 9382⟩, ⟨1200, 1673, 368, 17772⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14788, 182459, 844473, 4614625],
    ![8316, 117713, 625392, 3305124],
    ![3993, 56756, 577589, 3305124],
    ![3576, 47138, 373763, 2142224],
    ![2448, 32255, 242880, 1294716],
    ![1403, 18663, 163860, 952461],
    ![1403, 18663, 163860, 952461],
    ![1348, 18663, 159890, 952461],
    ![1098, 12518, 107335, 528314],
    ![692, 7939, 80044, 407215],
    ![497, 7939, 80044, 407215],
    ![497, 7939, 80044, 336896],
    ![457, 7939, 80044, 336896],
    ![457, 7227, 66077, 286381],
    ![302, 7227, 66077, 286381],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [267865583, 172809710, 159019063, 117873895, 78646016, 98083276, 98083276, 107151391, 75348926, 61128803, 97298542, 98238369, 95876782, 93677579, 76579366, 105784852, 111412162, 102164016, 158677278, 153246024, 165239189]
  heightRates := [1354600, 2198197, 2416717, 3322653, 5078964, 4035201, 4035201, 3676590, 5306652, 6588483, 4068318, 4028656, 4128319, 4229518, 5221681, 3724024, 3528693, 3862987, 2422399, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1500748336908, 350359429824, 5771302578]
  lossCap := 172060122689340865
  prefixCap := 173929177311846780
  degCap := 302
  widCap := 3970

private def pk1_30_16_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7176, 382, 109, 0],
  ![7176, 382, 109, 0],
  ![9382, 544, 157, 0],
  ![9382, 544, 157, 0],
  ![9382, 544, 157, 0],
  ![18764, 1088, 314, 0],
  ![18764, 1088, 314, 0],
  ![18764, 1305, 368, 0],
  ![18764, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![35544, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![71088, 5220, 1472, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![106632, 7830, 2208, 0],
  ![106632, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def pk1_30_16_16_0_seedTab (i : ℕ) : Mass := pk1_30_16_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 0) i k = pk1_30_16_16_0_seedTab i k :=
  running_eq_table 21 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_16_16_0_seedLimit_eq : pk1_30_16_16_0.seedLimit = 622424497 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0.history pk1_30_16_16_0_seedTab pk1_30_16_16_0_seedRun]
  decide +kernel

private def pk1_30_16_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7176, 491],
  ![0, 0, 7176, 491],
  ![0, 0, 9382, 701],
  ![0, 0, 9382, 701],
  ![0, 0, 9382, 701],
  ![0, 0, 18764, 1402],
  ![0, 0, 18764, 1402],
  ![0, 0, 18764, 1673],
  ![0, 0, 18764, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 35544, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 71088, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 106632, 10038],
  ![0, 0, 106632, 10038],
  ![0, 0, 391000, 10038]
]
private def pk1_30_16_16_0_pointTab (i : ℕ) : Mass := pk1_30_16_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 2) i k = pk1_30_16_16_0_pointTab i k :=
  running_eq_table 21 (pk1_30_16_16_0.cutWeight 2) pk1_30_16_16_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_30_16_16_0_pointLimit_eq : pk1_30_16_16_0.pointLimit = 376510548750 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_30_16_16_0.cutWeight 2) (fun _ => pk1_30_16_16_0.initialMass) pk1_30_16_16_0_pointTab pk1_30_16_16_0_pointRun]
  decide +kernel

private def pk1_30_16_16_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1922203423608, 112045262306, 29197348547, 147651400],
  ![1922203423608, 112045262306, 29197348547, 239603473],
  ![1922203423608, 112045262306, 29197348547, 379424569],
  ![1922203423608, 112045262306, 29197348547, 521656521],
  ![1922203423608, 112045262306, 29197348547, 797397348],
  ![1922203423608, 182431115852, 30798148664, 1267053114],
  ![1922203423608, 182431115852, 30798148664, 1267053114],
  ![1922203423608, 205172922735, 39431711888, 1352985120],
  ![1922203423608, 205172922735, 39431711888, 1952847936],
  ![1922203423608, 282685187349, 39431711888, 2424561744],
  ![3458379376848, 398553489612, 71611726912, 2994282048],
  ![3677553343515, 407214880450, 72303439584, 2994282048],
  ![3677553343515, 407214880450, 72303439584, 3038442784],
  ![5269832206645, 479151301015, 72303439584, 3159449946],
  ![5269832206645, 479151301015, 72303439584, 3900595707],
  ![7520033558976, 816930345552, 155715302144, 5481763328],
  ![9764718938490, 883044932285, 166449770028, 5481763328],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![16920075507696, 1500748336908, 350359429824, 5771302578],
  ![16920075507696, 1500748336908, 350359429824, 5771302578],
  ![64608522899000, 1500748336908, 350359429824, 5771302578]
]
private def pk1_30_16_16_0_chTab (i : ℕ) : Mass := pk1_30_16_16_0_chTabList.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_30_16_16_0.chargedWeight i k = pk1_30_16_16_0_chTab i k :=
  running_eq_table 21 pk1_30_16_16_0.chargedWeight pk1_30_16_16_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_30_16_16_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 182459, 844473, [(182459, 112045262306), (117713, 0), (56756, 0), (47138, 0), (32255, 0), (18663, 70385853546), (18663, 0), (18663, 22741806883), (12518, 0), (7939, 77512264614), (7939, 115868302263), (7939, 8661390838), (7939, 0), (7227, 71936420565), (7227, 0), (4277, 337779044537), (4277, 66114586733), (4277, 0), (4277, 617703404623), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(844473, 29197348547), (625392, 0), (577589, 0), (373763, 0), (242880, 0), (163860, 1600800117), (163860, 0), (159890, 8633563224), (107335, 0), (80044, 0), (80044, 32180015024), (80044, 691712672), (80044, 0), (66077, 0), (66077, 0), (42113, 83411862560), (42113, 10734467884), (42113, 0), (42113, 183909659796), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk1_30_16_16_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_30_16_16_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨219081, (69529378556592764317 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨266884, (113750691451011839389 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨470710, 174520, (273998596064448836725 / 1188249132 : ℚ)⟩,
  ⟨601593, 174520, (395075057699916313717 / 1188249132 : ℚ)⟩,
  ⟨680613, 174520, (468174405960841262197 / 1188249132 : ℚ)⟩,
  ⟨684583, 174520, (471846949780075279477 / 1188249132 : ℚ)⟩,
  ⟨737138, 175232, (519805561674420155509 / 1188249132 : ℚ)⟩,
  ⟨764429, 175232, (545051756478126847093 / 1188249132 : ℚ)⟩,
  ⟨778396, 175232, (557972265174157456501 / 1188249132 : ℚ)⟩,
  ⟨802360, 178182, (577411770417830917237 / 1188249132 : ℚ)⟩,
  ⟨(5614100511 / 6962 : ℚ), 178182, (2022953874897739994532589 / 4136295228492 : ℚ)⟩,
  ⟨844473, 178182, (616369412196017861749 / 1188249132 : ℚ)⟩
]
private theorem pk1_30_16_16_0_pointwise : pk1_30_16_16_0.Pointwise :=
  pointwise_of_checked pk1_30_16_16_0 pk1_30_16_16_0_chTab pk1_30_16_16_0_chRun pk1_30_16_16_0_frame pk1_30_16_16_0_v0 pk1_30_16_16_0_rest 120118040083828413
    (by decide +kernel) (by decide +kernel) (by rw [pk1_30_16_16_0_seedLimit_eq]; decide +kernel)

private theorem pk1_30_16_16_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_30_16_16_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_30_16_16_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_30_16_16_0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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

theorem pk1_30_16_16_0_valid : pk1_30_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_30_16_16_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_16_16_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_30_16_16_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_30_16_16_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_30_16_16_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_30_16_16_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨506, 701, 157, 8040⟩, ⟨506, 701, 157, 7705⟩, ⟨1200, 1673, 368, 14760⟩, ⟨2387, 3322, 747, 33049⟩]
  historyTable := [
    ![14579, 172554, 791460, 4143895],
    ![11919, 147737, 664325, 3654180],
    ![5723, 71289, 664325, 3654180],
    ![3576, 42317, 335565, 1759309],
    ![2448, 28969, 242880, 1218816],
    ![1403, 16781, 147291, 782212],
    ![1403, 16781, 147291, 782212],
    ![1348, 16781, 144483, 782212],
    ![1098, 11394, 107335, 517537],
    ![692, 7229, 72975, 338200],
    ![497, 7229, 72975, 338200],
    ![497, 7229, 72975, 305813],
    ![457, 7229, 72975, 305813],
    ![457, 6531, 59946, 255138],
    ![302, 6531, 59946, 255138],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [335343756, 280496713, 187175956, 103257233, 72753136, 86127332, 86127332, 94965429, 70574930, 57600861, 87248730, 91182485, 86067930, 87305522, 71577785, 107628172, 116927654, 110420460, 159918738, 164084400, 168106066]
  heightRates := [1027341, 1289988, 2024975, 3816852, 5506825, 4617743, 4617743, 4166779, 5679928, 7004863, 4553677, 4355327, 4621270, 4550814, 5600230, 3660040, 3349102, 3563117, 2401760, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1498812962382, 367713140400, 5387578880]
  lossCap := 172394233630008850
  prefixCap := 174150379533054206
  degCap := 302
  widCap := 4306

private def pk2_29_29_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![15410, 1088, 314, 0],
  ![15410, 1088, 314, 0],
  ![15410, 1305, 368, 0],
  ![15410, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![30798, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![59040, 5220, 1472, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![88560, 7830, 2208, 0],
  ![99147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := pk2_29_29_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k :=
  running_eq_table 21 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = 640235486 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]
  decide +kernel

private def pk2_29_29_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 15410, 1402],
  ![0, 0, 15410, 1402],
  ![0, 0, 15410, 1673],
  ![0, 0, 15410, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 30798, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 59040, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 88560, 10038],
  ![0, 0, 99147, 10038],
  ![0, 0, 391000, 10038]
]
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := pk2_29_29_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k :=
  running_eq_table 21 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]
  decide +kernel

private def pk2_29_29_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2696163798240, 190686824904, 52648969692, 161292537],
  ![2696163798240, 190686824904, 52648969692, 202528116],
  ![2696163798240, 190686824904, 52648969692, 317921075],
  ![2696163798240, 190686824904, 52648969692, 599245764],
  ![2696163798240, 190686824904, 52648969692, 864571525],
  ![2696163798240, 190686824904, 52648969692, 1449971302],
  ![2696163798240, 190686824904, 52648969692, 1449971302],
  ![2696163798240, 190686824904, 52648969692, 1533374672],
  ![2696163798240, 190686824904, 52648969692, 2090213504],
  ![2696163798240, 290904894279, 52648969692, 2577789584],
  ![2696163798240, 362143730340, 64215065280, 3351506272],
  ![3413416325975, 401027952095, 67110308960, 3351506272],
  ![3413416325975, 401027952095, 67110308960, 3401254720],
  ![4911372140110, 480817760720, 67110308960, 3401254720],
  ![4911372140110, 480817760720, 67110308960, 4183371810],
  ![6354367274880, 777907819440, 158428669184, 5387578880],
  ![10248124234830, 895709462890, 174689915076, 5387578880],
  ![10248124234830, 895709462890, 174689915076, 5387578880],
  ![14162403437280, 1464863584140, 353100573504, 5387578880],
  ![16268476006800, 1498812962382, 367713140400, 5387578880],
  ![65729471806000, 1498812962382, 367713140400, 5387578880]
]
private def pk2_29_29_0_0_chTab (i : ℕ) : Mass := pk2_29_29_0_0_chTabList.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk2_29_29_0_0.chargedWeight i k = pk2_29_29_0_0_chTab i k :=
  running_eq_table 21 pk2_29_29_0_0.chargedWeight pk2_29_29_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk2_29_29_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 190686824904), (147737, 0), (71289, 0), (42317, 0), (28969, 0), (16781, 0), (16781, 0), (16781, 0), (11394, 0), (7229, 100218069375), (7229, 71238836061), (7229, 38884221755), (7229, 0), (6531, 79789808625), (6531, 0), (4603, 297090058720), (4603, 117801643450), (4603, 0), (4603, 569154121250), (4603, 33949378242), ((72433303 / 16820 : ℚ), 0)], [(791460, 52648969692), (664325, 0), (664325, 0), (335565, 0), (242880, 0), (147291, 0), (147291, 0), (144483, 0), (107335, 0), (72975, 0), (72975, 11566095588), (72975, 2895243680), (72975, 0), (59946, 0), (59946, 0), (44681, 91318360224), (44681, 16261245892), (44681, 0), (43991, 178410658428), (43991, 14612566896), ((20508367 / 512 : ℚ), 0)]⟩
private def pk2_29_29_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk2_29_29_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨127135, 0, (117610209323741836405 / 1188249132 : ℚ)⟩,
  ⟨455895, 165325, (268799680128908489845 / 1188249132 : ℚ)⟩,
  ⟨548580, 165325, (354540164734879495285 / 1188249132 : ℚ)⟩,
  ⟨644169, 165325, (442967064265549640821 / 1188249132 : ℚ)⟩,
  ⟨646977, 165325, (445564672085300049013 / 1188249132 : ℚ)⟩,
  ⟨684125, 166023, (479283619745521693813 / 1188249132 : ℚ)⟩,
  ⟨718485, 166023, (511069162725088654453 / 1188249132 : ℚ)⟩,
  ⟨731514, 166023, (523121951999849362549 / 1188249132 : ℚ)⟩,
  ⟨746779, 166023, (537243206760707617909 / 1188249132 : ℚ)⟩,
  ⟨747469, 166023, (537881507827526628469 / 1188249132 : ℚ)⟩,
  ⟨(384719153 / 512 : ℚ), 166023, (541522225125893297269 / 1188249132 : ℚ)⟩,
  ⟨791460, 167951, (576792895905219441781 / 1188249132 : ℚ)⟩
]
private theorem pk2_29_29_0_0_pointwise : pk2_29_29_0_0.Pointwise :=
  pointwise_of_checked pk2_29_29_0_0 pk2_29_29_0_0_chTab pk2_29_29_0_0_chRun pk2_29_29_0_0_frame pk2_29_29_0_0_v0 pk2_29_29_0_0_rest 109917194654907440
    (by decide +kernel) (by decide +kernel) (by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel)

private theorem pk2_29_29_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk2_29_29_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk2_29_29_0_0.movingShape j) (WideData.reserve j) true k) ≤
      pk2_29_29_0_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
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

theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk2_29_29_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk2_29_29_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk2_29_29_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk2_29_29_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk2_29_29_0_0

section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨506, 701, 157, 8040⟩, ⟨506, 701, 157, 7705⟩, ⟨1200, 1673, 368, 14760⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14579, 172554, 791460, 4143895],
    ![11919, 147737, 664325, 3654180],
    ![5723, 71289, 664325, 3654180],
    ![3576, 42317, 335565, 1759309],
    ![2448, 28969, 242880, 1218816],
    ![1403, 16781, 147291, 782212],
    ![1403, 16781, 147291, 782212],
    ![1348, 16781, 144483, 782212],
    ![1098, 11394, 107335, 517537],
    ![692, 7229, 72975, 338200],
    ![497, 7229, 72975, 338200],
    ![497, 7229, 72975, 305813],
    ![457, 7229, 72975, 305813],
    ![457, 6531, 59946, 255138],
    ![302, 6531, 59946, 255138],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [335343756, 280496713, 187175956, 103257233, 72753136, 86127332, 86127332, 94965429, 70574930, 57600861, 87248730, 91182485, 86067930, 87305522, 70207309, 102146356, 111412162, 102164016, 153219534, 153246024, 165239189]
  heightRates := [1027341, 1289988, 2024975, 3816852, 5506825, 4617743, 4617743, 4166779, 5679928, 7004863, 4553677, 4355327, 4621270, 4550814, 5709143, 3863733, 3528693, 3862987, 2513133, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5771302578]
  lossCap := 170024512215204276
  prefixCap := 171780658118249632
  degCap := 302
  widCap := 3970

private def pk2_29_29_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![15410, 1088, 314, 0],
  ![15410, 1088, 314, 0],
  ![15410, 1305, 368, 0],
  ![15410, 1305, 368, 0],
  ![30798, 1305, 368, 0],
  ![30798, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![37435, 2610, 736, 0],
  ![56255, 2610, 747, 0],
  ![56255, 2610, 747, 0],
  ![59040, 5220, 1472, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![88560, 7830, 2208, 0],
  ![88560, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := pk2_29_29_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k :=
  running_eq_table 21 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = 635212604 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]
  decide +kernel

private def pk2_29_29_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 15410, 1402],
  ![0, 0, 15410, 1402],
  ![0, 0, 15410, 1673],
  ![0, 0, 15410, 1673],
  ![0, 0, 30798, 1673],
  ![0, 0, 30798, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 37435, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 56255, 3346],
  ![0, 0, 59040, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 88560, 10038],
  ![0, 0, 88560, 10038],
  ![0, 0, 391000, 10038]
]
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := pk2_29_29_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k :=
  running_eq_table 21 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]
  decide +kernel

private def pk2_29_29_16_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2696163798240, 190686824904, 52648969692, 161292537],
  ![2696163798240, 190686824904, 52648969692, 202528116],
  ![2696163798240, 190686824904, 52648969692, 317921075],
  ![2696163798240, 190686824904, 52648969692, 599245764],
  ![2696163798240, 190686824904, 52648969692, 864571525],
  ![2696163798240, 190686824904, 52648969692, 1449971302],
  ![2696163798240, 190686824904, 52648969692, 1449971302],
  ![2696163798240, 190686824904, 52648969692, 1533374672],
  ![2696163798240, 190686824904, 52648969692, 2090213504],
  ![2696163798240, 290904894279, 52648969692, 2577789584],
  ![2696163798240, 362143730340, 64215065280, 3351506272],
  ![3413416325975, 401027952095, 67110308960, 3351506272],
  ![3413416325975, 401027952095, 67110308960, 3401254720],
  ![4911372140110, 480817760720, 67110308960, 3401254720],
  ![4911372140110, 480817760720, 67110308960, 4264729821],
  ![6030720858240, 761318774640, 150359436032, 5687414976],
  ![9764718938490, 883044932285, 166449770028, 5687414976],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![13569121931040, 1422272009700, 338308731072, 5771302578],
  ![13569121931040, 1422272009700, 343424339784, 5771302578],
  ![64608522899000, 1440704596305, 343424339784, 5771302578]
]
private def pk2_29_29_16_0_chTab (i : ℕ) : Mass := pk2_29_29_16_0_chTabList.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk2_29_29_16_0.chargedWeight i k = pk2_29_29_16_0_chTab i k :=
  running_eq_table 21 pk2_29_29_16_0.chargedWeight pk2_29_29_16_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk2_29_29_16_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 190686824904), (147737, 0), (71289, 0), (42317, 0), (28969, 0), (16781, 0), (16781, 0), (16781, 0), (11394, 0), (7229, 100218069375), (7229, 71238836061), (7229, 38884221755), (7229, 0), (6531, 79789808625), (6531, 0), (4277, 280501013920), (4277, 121726157645), (4277, 0), (4277, 539227077415), (4277, 0), ((66783493 / 16820 : ℚ), 18432586605)], [(791460, 52648969692), (664325, 0), (664325, 0), (335565, 0), (242880, 0), (147291, 0), (147291, 0), (144483, 0), (107335, 0), (72975, 0), (72975, 11566095588), (72975, 2895243680), (72975, 0), (59946, 0), (59946, 0), (42113, 83249127072), (42113, 16090333996), (42113, 0), (42113, 171858961044), (42113, 5115608712), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk2_29_29_16_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk2_29_29_16_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨127135, 0, (117610209323741836405 / 1188249132 : ℚ)⟩,
  ⟨455895, 165325, (268799680128908489845 / 1188249132 : ℚ)⟩,
  ⟨548580, 165325, (354540164734879495285 / 1188249132 : ℚ)⟩,
  ⟨644169, 165325, (442967064265549640821 / 1188249132 : ℚ)⟩,
  ⟨646977, 165325, (445564672085300049013 / 1188249132 : ℚ)⟩,
  ⟨684125, 166023, (479283619745521693813 / 1188249132 : ℚ)⟩,
  ⟨718485, 166023, (511069162725088654453 / 1188249132 : ℚ)⟩,
  ⟨731514, 166023, (523121951999849362549 / 1188249132 : ℚ)⟩,
  ⟨749347, 166023, (539618796818086196341 / 1188249132 : ℚ)⟩,
  ⟨(5245024005 / 6962 : ℚ), 166023, (1891396533797028621093613 / 4136295228492 : ℚ)⟩,
  ⟨791460, 168277, (576491321777997706357 / 1188249132 : ℚ)⟩
]
private theorem pk2_29_29_16_0_pointwise : pk2_29_29_16_0.Pointwise :=
  pointwise_of_checked pk2_29_29_16_0 pk2_29_29_16_0_chTab pk2_29_29_16_0_chRun pk2_29_29_16_0_frame pk2_29_29_16_0_v0 pk2_29_29_16_0_rest 107829098168885833
    (by decide +kernel) (by decide +kernel) (by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel)

private theorem pk2_29_29_16_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk2_29_29_16_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk2_29_29_16_0.movingShape j) (WideData.reserve j) true k) ≤
      pk2_29_29_16_0.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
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

theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk2_29_29_16_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk2_29_29_16_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk2_29_29_16_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk2_29_29_16_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk2_29_29_16_0

end
end Koala6972.Band2283.WideProfiles
