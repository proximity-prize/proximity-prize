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

section Prof_p_16_16_16_0_0
def p_16_16_16_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [275526213, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1315414, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 171958937245201270
  prefixCap := 173786837127101141
  degCap := 302
  widCap := 3970

private def p_16_16_16_0_0_seedTabList : List Mass := [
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
private def p_16_16_16_0_0_seedTab (i : ℕ) : Mass := p_16_16_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 0) i k = p_16_16_16_0_0_seedTab i k :=
  running_eq_table 21 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_16_16_16_0_0_seedLimit_eq : p_16_16_16_0_0.seedLimit = 638046359 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0.history p_16_16_16_0_0_seedTab p_16_16_16_0_0_seedRun]
  decide +kernel

private def p_16_16_16_0_0_pointTabList : List Mass := [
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
private def p_16_16_16_0_0_pointTab (i : ℕ) : Mass := p_16_16_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 2) i k = p_16_16_16_0_0_pointTab i k :=
  running_eq_table 21 (p_16_16_16_0_0.cutWeight 2) p_16_16_16_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_16_16_16_0_0_pointLimit_eq : p_16_16_16_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_16_16_16_0_0.cutWeight 2) (fun _ => p_16_16_16_0_0.initialMass) p_16_16_16_0_0_pointTab p_16_16_16_0_0_pointRun]
  decide +kernel

private def p_16_16_16_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_16_16_16_0_0_chTab (i : ℕ) : Mass := p_16_16_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_16_16_16_0_0.chargedWeight i k = p_16_16_16_0_0_chTab i k :=
  running_eq_table 21 p_16_16_16_0_0.chargedWeight p_16_16_16_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_16_16_16_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 115826941926), (125921, 0), (60692, 562635274), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(825165, 30032357217), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3076306439), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_16_16_16_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_16_16_16_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (47174472047811970285 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨207400, (54230011521186743533 / 925074009882624 : ℚ), 115826941926⟩,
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
private theorem p_16_16_16_0_0_pointwise : p_16_16_16_0_0.Pointwise :=
  pointwise_of_checked p_16_16_16_0_0 p_16_16_16_0_0_chTab p_16_16_16_0_0_chRun p_16_16_16_0_0_frame p_16_16_16_0_0_v0 p_16_16_16_0_0_rest 116201320186402100
    (by decide +kernel) (by decide +kernel) (by rw [p_16_16_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_16_16_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_16_16_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_16_16_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_16_16_16_0_0.history (i.val + 1) k := by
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

theorem p_16_16_16_0_0_valid : p_16_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_16_16_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_16_16_16_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_16_16_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_16_16_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_16_16_16_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [273216928, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1327226, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 174390213086310583
  prefixCap := 176191036081635749
  degCap := 302
  widCap := 4836

private def p_17_0_0_0_0_seedTabList : List Mass := [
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
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := p_17_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k :=
  running_eq_table 21 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = 647820339 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]
  decide +kernel

private def p_17_0_0_0_0_pointTabList : List Mass := [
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
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := p_17_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k :=
  running_eq_table 21 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]
  decide +kernel

private def p_17_0_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def p_17_0_0_0_0_chTab (i : ℕ) : Mass := p_17_0_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_0_0_0_0.chargedWeight i k = p_17_0_0_0_0_chTab i k :=
  running_eq_table 21 p_17_0_0_0_0.chargedWeight p_17_0_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_17_0_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 115039763536), (125921, 0), (60692, 1349813664), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(812460, 29780645152), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3328018504), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_17_0_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_17_0_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (36356770790899889845 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨194695, (43412310264274663093 / 925074009882624 : ℚ), 115039763536⟩,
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
private theorem p_17_0_0_0_0_pointwise : p_17_0_0_0_0.Pointwise :=
  pointwise_of_checked p_17_0_0_0_0 p_17_0_0_0_0_chTab p_17_0_0_0_0_chRun p_17_0_0_0_0_frame p_17_0_0_0_0_v0 p_17_0_0_0_0_rest 118162106183297075
    (by decide +kernel) (by decide +kernel) (by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_0_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_0_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_0_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_0_0_0_0.history (i.val + 1) k := by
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

theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_0_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_17_0_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_17_0_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_0_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_0_0_0_0

section Prof_p_17_1_0_0_0
def p_17_1_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [269399928, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1346752, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 169397251132868330
  prefixCap := 171153318943772496
  degCap := 302
  widCap := 4836

private def p_17_1_0_0_0_seedTabList : List Mass := [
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
private def p_17_1_0_0_0_seedTab (i : ℕ) : Mass := p_17_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_1_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_1_0_0_0.cutWeight 0) i k = p_17_1_0_0_0_seedTab i k :=
  running_eq_table 21 (p_17_1_0_0_0.cutWeight 0) p_17_1_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_1_0_0_0_seedLimit_eq : p_17_1_0_0_0.seedLimit = 644003339 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_1_0_0_0.cutWeight 0) p_17_1_0_0_0.history p_17_1_0_0_0_seedTab p_17_1_0_0_0_seedRun]
  decide +kernel

private def p_17_1_0_0_0_pointTabList : List Mass := [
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
private def p_17_1_0_0_0_pointTab (i : ℕ) : Mass := p_17_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_1_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_1_0_0_0.cutWeight 2) i k = p_17_1_0_0_0_pointTab i k :=
  running_eq_table 21 (p_17_1_0_0_0.cutWeight 2) p_17_1_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_1_0_0_0_pointLimit_eq : p_17_1_0_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_1_0_0_0.cutWeight 2) (fun _ => p_17_1_0_0_0.initialMass) p_17_1_0_0_0_pointTab p_17_1_0_0_0_pointRun]
  decide +kernel

private def p_17_1_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def p_17_1_0_0_0_chTab (i : ℕ) : Mass := p_17_1_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_1_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_1_0_0_0.chargedWeight i k = p_17_1_0_0_0_chTab i k :=
  running_eq_table 21 p_17_1_0_0_0.chargedWeight p_17_1_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_17_1_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 113738658576), (125921, 0), (60692, 2650918624), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(791460, 29364592152), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3744071504), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_17_1_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_17_1_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (18476253422725680565 / 925074009882624 : ℚ), 113738658576⟩,
  ⟨173695, (25531792896100453813 / 925074009882624 : ℚ), 113738658576⟩,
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
private theorem p_17_1_0_0_0_pointwise : p_17_1_0_0_0.Pointwise :=
  pointwise_of_checked p_17_1_0_0_0 p_17_1_0_0_0_chTab p_17_1_0_0_0_chRun p_17_1_0_0_0_frame p_17_1_0_0_0_v0 p_17_1_0_0_0_rest 113603747104254260
    (by decide +kernel) (by decide +kernel) (by rw [p_17_1_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_1_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_1_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_1_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_1_0_0_0.history (i.val + 1) k := by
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

theorem p_17_1_0_0_0_valid : p_17_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_1_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_1_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_17_1_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_17_1_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_1_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_1_0_0_0

section Prof_p_17_1_1_0_0
def p_17_1_1_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [267586853, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1356026, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 167066957551975372
  prefixCap := 168801766650279563
  degCap := 302
  widCap := 4836

private def p_17_1_1_0_0_seedTabList : List Mass := [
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
private def p_17_1_1_0_0_seedTab (i : ℕ) : Mass := p_17_1_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_1_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_1_1_0_0.cutWeight 0) i k = p_17_1_1_0_0_seedTab i k :=
  running_eq_table 21 (p_17_1_1_0_0.cutWeight 0) p_17_1_1_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_1_1_0_0_seedLimit_eq : p_17_1_1_0_0.seedLimit = 642190264 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_1_1_0_0.cutWeight 0) p_17_1_1_0_0.history p_17_1_1_0_0_seedTab p_17_1_1_0_0_seedRun]
  decide +kernel

private def p_17_1_1_0_0_pointTabList : List Mass := [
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
private def p_17_1_1_0_0_pointTab (i : ℕ) : Mass := p_17_1_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_1_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_1_1_0_0.cutWeight 2) i k = p_17_1_1_0_0_pointTab i k :=
  running_eq_table 21 (p_17_1_1_0_0.cutWeight 2) p_17_1_1_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_1_1_0_0_pointLimit_eq : p_17_1_1_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_1_1_0_0.cutWeight 2) (fun _ => p_17_1_1_0_0.initialMass) p_17_1_1_0_0_pointTab p_17_1_1_0_0_pointRun]
  decide +kernel

private def p_17_1_1_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def p_17_1_1_0_0_chTab (i : ℕ) : Mass := p_17_1_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_1_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_1_1_0_0.chargedWeight i k = p_17_1_1_0_0_chTab i k :=
  running_eq_table 21 p_17_1_1_0_0.chargedWeight p_17_1_1_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_17_1_1_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 113120626886), (125921, 0), (60692, 3268950314), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(781485, 29166966977), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3941696679), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_17_1_1_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_17_1_1_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (9983015793337499245 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨163720, (17038555266712272493 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨384215, 150832, (215897472725750871157 / 1188249132 : ℚ)⟩,
  ⟨538605, 162378, (348038744593424413813 / 1188249132 : ℚ)⟩,
  ⟨607429, 162378, (411706038249586127989 / 1188249132 : ℚ)⟩,
  ⟨612113, 162378, (416039084911876338805 / 1188249132 : ℚ)⟩,
  ⟨672570, 162378, (471966284327350137973 / 1188249132 : ℚ)⟩,
  ⟨698094, 163097, (494912745142488626293 / 1188249132 : ℚ)⟩,
  ⟨715408, 163097, (510929476549596378229 / 1188249132 : ℚ)⟩,
  ⟨733564, 163097, (527725120273025299573 / 1188249132 : ℚ)⟩,
  ⟨734675, 163097, (528752877498004894837 / 1188249132 : ℚ)⟩,
  ⟨(2746207335 / 3721 : ℚ), 163097, (1979035916436267766364317 / 4421475020172 : ℚ)⟩,
  ⟨781485, 165536, (569799336390506804341 / 1188249132 : ℚ)⟩
]
private theorem p_17_1_1_0_0_pointwise : p_17_1_1_0_0.Pointwise :=
  pointwise_of_checked p_17_1_1_0_0 p_17_1_1_0_0_chTab p_17_1_1_0_0_chRun p_17_1_1_0_0_frame p_17_1_1_0_0_v0 p_17_1_1_0_0_rest 111479981018009137
    (by decide +kernel) (by decide +kernel) (by rw [p_17_1_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_1_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_1_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_1_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_1_1_0_0.history (i.val + 1) k := by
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

theorem p_17_1_1_0_0_valid : p_17_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_1_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_1_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_17_1_1_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_17_1_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_1_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_1_1_0_0

section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [273216928, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1327226, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 170755182237827517
  prefixCap := 172556005233152683
  degCap := 302
  widCap := 4306

private def p_17_16_0_0_0_seedTabList : List Mass := [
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
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := p_17_16_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k :=
  running_eq_table 21 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = 640759956 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]
  decide +kernel

private def p_17_16_0_0_0_pointTabList : List Mass := [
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
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := p_17_16_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k :=
  running_eq_table 21 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]
  decide +kernel

private def p_17_16_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_17_16_0_0_0_chTab (i : ℕ) : Mass := p_17_16_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_16_0_0_0.chargedWeight i k = p_17_16_0_0_0_chTab i k :=
  running_eq_table 21 p_17_16_0_0_0.chargedWeight p_17_16_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_17_16_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 115039763536), (125921, 0), (60692, 1349813664), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(812460, 29780645152), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3328018504), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_17_16_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_17_16_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (36356770790899889845 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨194695, (43412310264274663093 / 925074009882624 : ℚ), 115039763536⟩,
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
private theorem p_17_16_0_0_0_pointwise : p_17_16_0_0_0.Pointwise :=
  pointwise_of_checked p_17_16_0_0_0 p_17_16_0_0_0_chTab p_17_16_0_0_0_chRun p_17_16_0_0_0_frame p_17_16_0_0_0_v0 p_17_16_0_0_0_rest 115004429670594733
    (by decide +kernel) (by decide +kernel) (by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_16_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_16_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_16_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_16_0_0_0.history (i.val + 1) k := by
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

theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_16_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_17_16_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_17_16_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_16_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_16_0_0_0

section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [273216928, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1327226, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 168853706516537099
  prefixCap := 170654529511862265
  degCap := 302
  widCap := 3970

private def p_17_16_16_0_0_seedTabList : List Mass := [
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
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := p_17_16_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k :=
  running_eq_table 21 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = 635737074 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]
  decide +kernel

private def p_17_16_16_0_0_pointTabList : List Mass := [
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
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := p_17_16_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k :=
  running_eq_table 21 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]
  decide +kernel

private def p_17_16_16_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_17_16_16_0_0_chTab (i : ℕ) : Mass := p_17_16_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_16_16_0_0.chargedWeight i k = p_17_16_16_0_0_chTab i k :=
  running_eq_table 21 p_17_16_16_0_0.chargedWeight p_17_16_16_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_17_16_16_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 115039763536), (125921, 0), (60692, 1349813664), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(812460, 29780645152), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3328018504), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_17_16_16_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_17_16_16_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (36356770790899889845 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨194695, (43412310264274663093 / 925074009882624 : ℚ), 115039763536⟩,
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
private theorem p_17_16_16_0_0_pointwise : p_17_16_16_0_0.Pointwise :=
  pointwise_of_checked p_17_16_16_0_0 p_17_16_16_0_0_chTab p_17_16_16_0_0_chRun p_17_16_16_0_0_frame p_17_16_16_0_0_v0 p_17_16_16_0_0_rest 113375116973814784
    (by decide +kernel) (by decide +kernel) (by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_16_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_16_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_16_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_16_16_0_0.history (i.val + 1) k := by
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

theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_16_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_17_16_16_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_17_16_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_16_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_16_16_0_0

section Prof_p_17_17_0_0_0
def p_17_17_0_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [269399928, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1346752, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 165752130547694406
  prefixCap := 167508198358598572
  degCap := 302
  widCap := 4306

private def p_17_17_0_0_0_seedTabList : List Mass := [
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
private def p_17_17_0_0_0_seedTab (i : ℕ) : Mass := p_17_17_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_17_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_0_0_0.cutWeight 0) i k = p_17_17_0_0_0_seedTab i k :=
  running_eq_table 21 (p_17_17_0_0_0.cutWeight 0) p_17_17_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_17_0_0_0_seedLimit_eq : p_17_17_0_0_0.seedLimit = 636942956 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_0_0_0.cutWeight 0) p_17_17_0_0_0.history p_17_17_0_0_0_seedTab p_17_17_0_0_0_seedRun]
  decide +kernel

private def p_17_17_0_0_0_pointTabList : List Mass := [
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
private def p_17_17_0_0_0_pointTab (i : ℕ) : Mass := p_17_17_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_17_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_0_0_0.cutWeight 2) i k = p_17_17_0_0_0_pointTab i k :=
  running_eq_table 21 (p_17_17_0_0_0.cutWeight 2) p_17_17_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_17_0_0_0_pointLimit_eq : p_17_17_0_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_0_0_0.cutWeight 2) (fun _ => p_17_17_0_0_0.initialMass) p_17_17_0_0_0_pointTab p_17_17_0_0_0_pointRun]
  decide +kernel

private def p_17_17_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_17_17_0_0_0_chTab (i : ℕ) : Mass := p_17_17_0_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_17_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_17_0_0_0.chargedWeight i k = p_17_17_0_0_0_chTab i k :=
  running_eq_table 21 p_17_17_0_0_0.chargedWeight p_17_17_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_17_17_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 113738658576), (125921, 0), (60692, 2650918624), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(791460, 29364592152), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3744071504), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_17_17_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_17_17_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (18476253422725680565 / 925074009882624 : ℚ), 113738658576⟩,
  ⟨173695, (25531792896100453813 / 925074009882624 : ℚ), 113738658576⟩,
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
private theorem p_17_17_0_0_0_pointwise : p_17_17_0_0_0.Pointwise :=
  pointwise_of_checked p_17_17_0_0_0 p_17_17_0_0_0_chTab p_17_17_0_0_0_chRun p_17_17_0_0_0_frame p_17_17_0_0_0_v0 p_17_17_0_0_0_rest 110435980854861060
    (by decide +kernel) (by decide +kernel) (by rw [p_17_17_0_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_17_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_17_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_17_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_17_0_0_0.history (i.val + 1) k := by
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

theorem p_17_17_0_0_0_valid : p_17_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_17_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_17_17_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_17_17_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_17_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_17_0_0_0

section Prof_p_17_17_1_0_0
def p_17_17_1_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [267586853, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 78799592, 112989276, 116927654, 110420460, 167960394, 164084400, 168106066]
  heightRates := [1356026, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5068359, 3473950, 3349102, 3563117, 2268068, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1576384101804, 370856549952, 5323296798]
  lossCap := 163417044341873290
  prefixCap := 165151853440177481
  degCap := 302
  widCap := 4306

private def p_17_17_1_0_0_seedTabList : List Mass := [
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
private def p_17_17_1_0_0_seedTab (i : ℕ) : Mass := p_17_17_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_17_1_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_1_0_0.cutWeight 0) i k = p_17_17_1_0_0_seedTab i k :=
  running_eq_table 21 (p_17_17_1_0_0.cutWeight 0) p_17_17_1_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_17_1_0_0_seedLimit_eq : p_17_17_1_0_0.seedLimit = 635129881 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_1_0_0.cutWeight 0) p_17_17_1_0_0.history p_17_17_1_0_0_seedTab p_17_17_1_0_0_seedRun]
  decide +kernel

private def p_17_17_1_0_0_pointTabList : List Mass := [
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
private def p_17_17_1_0_0_pointTab (i : ℕ) : Mass := p_17_17_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_17_1_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_1_0_0.cutWeight 2) i k = p_17_17_1_0_0_pointTab i k :=
  running_eq_table 21 (p_17_17_1_0_0.cutWeight 2) p_17_17_1_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_17_1_0_0_pointLimit_eq : p_17_17_1_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_1_0_0.cutWeight 2) (fun _ => p_17_17_1_0_0.initialMass) p_17_17_1_0_0_pointTab p_17_17_1_0_0_pointRun]
  decide +kernel

private def p_17_17_1_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3786064173],
  ![8676672482592, 856575589120, 166320214272, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5113654400],
  ![10248124234830, 895709462890, 174689915076, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![19347021864072, 1576384101804, 370856549952, 5323296798],
  ![65729471806000, 1576384101804, 370856549952, 5323296798]
]
private def p_17_17_1_0_0_chTab (i : ℕ) : Mass := p_17_17_1_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_17_1_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_17_1_0_0.chargedWeight i k = p_17_17_1_0_0_chTab i k :=
  running_eq_table 21 p_17_17_1_0_0.chargedWeight p_17_17_1_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_17_17_1_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 113120626886), (125921, 0), (60692, 3268950314), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4603, 377646539840), (4603, 39133873770), (4603, 0), (4603, 680674638914), (4603, 0), ((72433303 / 16820 : ℚ), 0)], [(781485, 29166966977), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3941696679), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (44681, 91204828544), (44681, 8369700804), (44681, 0), (43991, 196166634876), (43991, 0), ((20508367 / 512 : ℚ), 0)]⟩
private def p_17_17_1_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_17_17_1_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (9983015793337499245 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨163720, (17038555266712272493 / 925074009882624 : ℚ), 113120626886⟩,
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
private theorem p_17_17_1_0_0_pointwise : p_17_17_1_0_0.Pointwise :=
  pointwise_of_checked p_17_17_1_0_0 p_17_17_1_0_0_chTab p_17_17_1_0_0_chRun p_17_17_1_0_0_frame p_17_17_1_0_0_v0 p_17_17_1_0_0_rest 108307422143687779
    (by decide +kernel) (by decide +kernel) (by rw [p_17_17_1_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_17_1_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_17_1_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_17_1_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_17_1_0_0.history (i.val + 1) k := by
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

theorem p_17_17_1_0_0_valid : p_17_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_17_1_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_1_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_17_17_1_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_17_17_1_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_17_1_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_17_1_0_0

section Prof_p_17_17_16_0_0
def p_17_17_16_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [269399928, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1346752, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 163842657775841605
  prefixCap := 165598725586745771
  degCap := 302
  widCap := 3970

private def p_17_17_16_0_0_seedTabList : List Mass := [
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
private def p_17_17_16_0_0_seedTab (i : ℕ) : Mass := p_17_17_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 0) i k = p_17_17_16_0_0_seedTab i k :=
  running_eq_table 21 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_17_16_0_0_seedLimit_eq : p_17_17_16_0_0.seedLimit = 631920074 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0.history p_17_17_16_0_0_seedTab p_17_17_16_0_0_seedRun]
  decide +kernel

private def p_17_17_16_0_0_pointTabList : List Mass := [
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
private def p_17_17_16_0_0_pointTab (i : ℕ) : Mass := p_17_17_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 2) i k = p_17_17_16_0_0_pointTab i k :=
  running_eq_table 21 (p_17_17_16_0_0.cutWeight 2) p_17_17_16_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_17_16_0_0_pointLimit_eq : p_17_17_16_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_16_0_0.cutWeight 2) (fun _ => p_17_17_16_0_0.initialMass) p_17_17_16_0_0_pointTab p_17_17_16_0_0_pointRun]
  decide +kernel

private def p_17_17_16_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_17_17_16_0_0_chTab (i : ℕ) : Mass := p_17_17_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_17_16_0_0.chargedWeight i k = p_17_17_16_0_0_chTab i k :=
  running_eq_table 21 p_17_17_16_0_0.chargedWeight p_17_17_16_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_17_17_16_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 113738658576), (125921, 0), (60692, 2650918624), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(791460, 29364592152), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3744071504), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_17_17_16_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_17_17_16_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (18476253422725680565 / 925074009882624 : ℚ), 113738658576⟩,
  ⟨173695, (25531792896100453813 / 925074009882624 : ℚ), 113738658576⟩,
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
private theorem p_17_17_16_0_0_pointwise : p_17_17_16_0_0.Pointwise :=
  pointwise_of_checked p_17_17_16_0_0 p_17_17_16_0_0_chTab p_17_17_16_0_0_chRun p_17_17_16_0_0_frame p_17_17_16_0_0_v0 p_17_17_16_0_0_rest 108798671107518728
    (by decide +kernel) (by decide +kernel) (by rw [p_17_17_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_17_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_17_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_17_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_17_16_0_0.history (i.val + 1) k := by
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

theorem p_17_17_16_0_0_valid : p_17_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_17_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_17_17_16_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_17_17_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_17_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_17_16_0_0

section Prof_p_17_17_17_0_0
def p_17_17_17_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [267586853, 183130190, 171588655, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1356026, 2073757, 2212920, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 161503772971003357
  prefixCap := 163238582069307548
  degCap := 302
  widCap := 3970

private def p_17_17_17_0_0_seedTabList : List Mass := [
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
private def p_17_17_17_0_0_seedTab (i : ℕ) : Mass := p_17_17_17_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 0) i k = p_17_17_17_0_0_seedTab i k :=
  running_eq_table 21 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_17_17_0_0_seedLimit_eq : p_17_17_17_0_0.seedLimit = 630106999 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0.history p_17_17_17_0_0_seedTab p_17_17_17_0_0_seedRun]
  decide +kernel

private def p_17_17_17_0_0_pointTabList : List Mass := [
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
private def p_17_17_17_0_0_pointTab (i : ℕ) : Mass := p_17_17_17_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 2) i k = p_17_17_17_0_0_pointTab i k :=
  running_eq_table 21 (p_17_17_17_0_0.cutWeight 2) p_17_17_17_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_17_17_17_0_0_pointLimit_eq : p_17_17_17_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_17_17_17_0_0.cutWeight 2) (fun _ => p_17_17_17_0_0.initialMass) p_17_17_17_0_0_pointTab p_17_17_17_0_0_pointRun]
  decide +kernel

private def p_17_17_17_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_17_17_17_0_0_chTab (i : ℕ) : Mass := p_17_17_17_0_0_chTabList.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_17_17_17_0_0.chargedWeight i k = p_17_17_17_0_0_chTab i k :=
  running_eq_table 21 p_17_17_17_0_0.chargedWeight p_17_17_17_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_17_17_17_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 113120626886), (125921, 0), (60692, 3268950314), (50105, 0), (34278, 0), (19822, 76143025444), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(781485, 29166966977), (625392, 0), (617765, 0), (397270, 0), (242880, 0), (174056, 3941696679), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_17_17_17_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_17_17_17_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (9983015793337499245 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨163720, (17038555266712272493 / 925074009882624 : ℚ), 113120626886⟩,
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
private theorem p_17_17_17_0_0_pointwise : p_17_17_17_0_0.Pointwise :=
  pointwise_of_checked p_17_17_17_0_0 p_17_17_17_0_0_chTab p_17_17_17_0_0_chRun p_17_17_17_0_0_frame p_17_17_17_0_0_v0 p_17_17_17_0_0_rest 106666313797328315
    (by decide +kernel) (by decide +kernel) (by rw [p_17_17_17_0_0_seedLimit_eq]; decide +kernel)

private theorem p_17_17_17_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_17_17_17_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_17_17_17_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_17_17_17_0_0.history (i.val + 1) k := by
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

theorem p_17_17_17_0_0_valid : p_17_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_17_17_17_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_17_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_17_17_17_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_17_17_17_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_17_17_17_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_17_17_17_0_0

end
end Koala6972.Band2283.WideProfiles
