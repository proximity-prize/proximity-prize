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

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [238288342, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1544356, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 154214645661555305
  prefixCap := 155970713472459471
  degCap := 302
  widCap := 3970

private def p_19_19_16_0_0_seedTabList : List Mass := [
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
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := p_19_19_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k :=
  running_eq_table 21 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = 602991498 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]
  decide +kernel

private def p_19_19_16_0_0_pointTabList : List Mass := [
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
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := p_19_19_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k :=
  running_eq_table 21 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]
  decide +kernel

private def p_19_19_16_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_19_19_16_0_0_chTab (i : ℕ) : Mass := p_19_19_16_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_19_16_0_0.chargedWeight i k = p_19_19_16_0_0_chTab i k :=
  running_eq_table 21 p_19_19_16_0_0.chargedWeight p_19_19_16_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_19_16_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 100147113180), (105648, 0), (50970, 8449310378), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(791460, 25973429278), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 7135234378), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_19_19_16_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_19_16_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (34626395442061276837 / 925074009882624 : ℚ), 100147113180⟩,
  ⟨272926, (123438068267441620333 / 925074009882624 : ℚ), 108596423558⟩,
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
private theorem p_19_19_16_0_0_pointwise : p_19_19_16_0_0.Pointwise :=
  pointwise_of_checked p_19_19_16_0_0 p_19_19_16_0_0_chTab p_19_19_16_0_0_chRun p_19_19_16_0_0_frame p_19_19_16_0_0_v0 p_19_19_16_0_0_rest 108798671107518728
    (by decide +kernel) (by decide +kernel) (by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_19_16_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_19_16_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_19_16_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_19_16_0_0.history (i.val + 1) k := by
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

theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_19_16_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_19_16_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_19_16_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_19_16_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_17_0_0
def p_19_19_17_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [236475267, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1559262, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 151953100378031801
  prefixCap := 153687909476335992
  degCap := 302
  widCap := 3970

private def p_19_19_17_0_0_seedTabList : List Mass := [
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
private def p_19_19_17_0_0_seedTab (i : ℕ) : Mass := p_19_19_17_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 0) i k = p_19_19_17_0_0_seedTab i k :=
  running_eq_table 21 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_17_0_0_seedLimit_eq : p_19_19_17_0_0.seedLimit = 601178423 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0.history p_19_19_17_0_0_seedTab p_19_19_17_0_0_seedRun]
  decide +kernel

private def p_19_19_17_0_0_pointTabList : List Mass := [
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
private def p_19_19_17_0_0_pointTab (i : ℕ) : Mass := p_19_19_17_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 2) i k = p_19_19_17_0_0_pointTab i k :=
  running_eq_table 21 (p_19_19_17_0_0.cutWeight 2) p_19_19_17_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_17_0_0_pointLimit_eq : p_19_19_17_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_17_0_0.cutWeight 2) (fun _ => p_19_19_17_0_0.initialMass) p_19_19_17_0_0_pointTab p_19_19_17_0_0_pointRun]
  decide +kernel

private def p_19_19_17_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_19_19_17_0_0_chTab (i : ℕ) : Mass := p_19_19_17_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_19_17_0_0.chargedWeight i k = p_19_19_17_0_0_chTab i k :=
  running_eq_table 21 p_19_19_17_0_0.chargedWeight p_19_19_17_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_19_17_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 99542553366), (105648, 0), (50970, 9053870192), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(781485, 25775804103), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 7332859553), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_19_19_17_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_19_17_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (26117149867709683885 / 925074009882624 : ℚ), 99542553366⟩,
  ⟨262951, (114210455018862445933 / 925074009882624 : ℚ), 108596423558⟩,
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
private theorem p_19_19_17_0_0_pointwise : p_19_19_17_0_0.Pointwise :=
  pointwise_of_checked p_19_19_17_0_0 p_19_19_17_0_0_chTab p_19_19_17_0_0_chRun p_19_19_17_0_0_frame p_19_19_17_0_0_v0 p_19_19_17_0_0_rest 106666313797328315
    (by decide +kernel) (by decide +kernel) (by rw [p_19_19_17_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_19_17_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_19_17_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_19_17_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_19_17_0_0.history (i.val + 1) k := by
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

theorem p_19_19_17_0_0_valid : p_19_19_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_19_17_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_17_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_19_17_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_19_17_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_19_17_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_19_17_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [226144035, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1644196, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 151218977019463123
  prefixCap := 152975044830367289
  degCap := 302
  widCap := 3970

private def p_19_19_18_0_0_seedTabList : List Mass := [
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
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := p_19_19_18_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k :=
  running_eq_table 21 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = 591699452 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]
  decide +kernel

private def p_19_19_18_0_0_pointTabList : List Mass := [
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
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := p_19_19_18_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k :=
  running_eq_table 21 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]
  decide +kernel

private def p_19_19_18_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_19_19_18_0_0_chTab (i : ℕ) : Mass := p_19_19_18_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_19_18_0_0.chargedWeight i k = p_19_19_18_0_0_chTab i k :=
  running_eq_table 21 p_19_19_18_0_0.chargedWeight p_19_19_18_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_19_18_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 94728027678), (97734, 0), (47176, 11088652554), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(791460, 24649699815), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 8458963841), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_19_19_18_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_19_18_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (41065619086046561101 / 925074009882624 : ℚ), 94728027678⟩,
  ⟨311661, 152732, (147022012393949983861 / 1188249132 : ℚ)⟩,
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
private theorem p_19_19_18_0_0_pointwise : p_19_19_18_0_0.Pointwise :=
  pointwise_of_checked p_19_19_18_0_0 p_19_19_18_0_0_chTab p_19_19_18_0_0_chRun p_19_19_18_0_0_frame p_19_19_18_0_0_v0 p_19_19_18_0_0_rest 108798671107518728
    (by decide +kernel) (by decide +kernel) (by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_19_18_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_19_18_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_19_18_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_19_18_0_0.history (i.val + 1) k := by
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

theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_19_18_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_19_18_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_19_18_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_19_18_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_19_0_0
def p_19_19_19_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [224330960, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 77429116, 107507460, 111412162, 102164016, 161261190, 153246024, 165239189]
  heightRates := [1659101, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 5163000, 3664230, 3528693, 3862987, 2379442, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1536758282796, 356064707520, 5771302578]
  lossCap := 148972318558088005
  prefixCap := 150707127656392196
  degCap := 302
  widCap := 3970

private def p_19_19_19_0_0_seedTabList : List Mass := [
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
private def p_19_19_19_0_0_seedTab (i : ℕ) : Mass := p_19_19_19_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 0) i k = p_19_19_19_0_0_seedTab i k :=
  running_eq_table 21 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_19_0_0_seedLimit_eq : p_19_19_19_0_0.seedLimit = 589886377 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0.history p_19_19_19_0_0_seedTab p_19_19_19_0_0_seedRun]
  decide +kernel

private def p_19_19_19_0_0_pointTabList : List Mass := [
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
private def p_19_19_19_0_0_pointTab (i : ℕ) : Mass := p_19_19_19_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 2) i k = p_19_19_19_0_0_pointTab i k :=
  running_eq_table 21 (p_19_19_19_0_0.cutWeight 2) p_19_19_19_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_19_19_19_0_0_pointLimit_eq : p_19_19_19_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_19_19_19_0_0.cutWeight 2) (fun _ => p_19_19_19_0_0.initialMass) p_19_19_19_0_0_pointTab p_19_19_19_0_0_pointRun]
  decide +kernel

private def p_19_19_19_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3856761000],
  ![8255712868320, 842572491360, 158250981120, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5393746560],
  ![9764718938490, 883044932285, 166449770028, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![18575353953720, 1536758282796, 356064707520, 5771302578],
  ![64608522899000, 1536758282796, 356064707520, 5771302578]
]
private def p_19_19_19_0_0_chTab (i : ℕ) : Mass := p_19_19_19_0_0_chTabList.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_19_19_19_0_0.chargedWeight i k = p_19_19_19_0_0_chTab i k :=
  running_eq_table 21 p_19_19_19_0_0.chargedWeight p_19_19_19_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_19_19_19_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 94111046093), (97734, 0), (47176, 11705634139), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (4277, 363643442080), (4277, 40472440925), (4277, 0), (4277, 653713350511), (4277, 0), ((66783493 / 16820 : ℚ), 0)], [(781485, 24452074640), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 8656589016), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (42113, 83135595392), (42113, 8198788908), (42113, 0), (42113, 189614937492), (42113, 0), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_19_19_19_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_19_19_19_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (32571133670303620921 / 925074009882624 : ℚ), 94111046093⟩,
  ⟨301686, 150832, (139552039764147795061 / 1188249132 : ℚ)⟩,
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
private theorem p_19_19_19_0_0_pointwise : p_19_19_19_0_0.Pointwise :=
  pointwise_of_checked p_19_19_19_0_0 p_19_19_19_0_0_chTab p_19_19_19_0_0_chRun p_19_19_19_0_0_frame p_19_19_19_0_0_v0 p_19_19_19_0_0_rest 106666313797328315
    (by decide +kernel) (by decide +kernel) (by rw [p_19_19_19_0_0_seedLimit_eq]; decide +kernel)

private theorem p_19_19_19_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_19_19_19_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_19_19_19_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_19_19_19_0_0.history (i.val + 1) k := by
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

theorem p_19_19_19_0_0_valid : p_19_19_19_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_19_19_19_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_19_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_19_19_19_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_19_19_19_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_19_19_19_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_19_19_19_0_0

section Prof_p_28_12_12_0_0
def p_28_12_12_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 234256],
    ![302, 5118, 47921, 234256],
    ![302, 5118, 47921, 234256],
    ![302, 5059, 46810, 234256],
    ![302, 5059, 46810, 234256],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [275526213, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 70450490, 112919808, 124420464, 122236098, 166464654, 180408621, 172885309]
  heightRates := [1315414, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5689817, 3476361, 3139666, 3200722, 2292935, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 5117203392]
  lossCap := 177282472497453981
  prefixCap := 179110372379353852
  degCap := 302
  widCap := 4836

private def p_28_12_12_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 7830, 2208, 0],
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_28_12_12_0_0_seedTab (i : ℕ) : Mass := p_28_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 0) i k = p_28_12_12_0_0_seedTab i k :=
  running_eq_table 21 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_28_12_12_0_0_seedLimit_eq : p_28_12_12_0_0.seedLimit = 620560467 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0.history p_28_12_12_0_0_seedTab p_28_12_12_0_0_seedRun]
  decide +kernel

private def p_28_12_12_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 10038],
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_28_12_12_0_0_pointTab (i : ℕ) : Mass := p_28_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 2) i k = p_28_12_12_0_0_pointTab i k :=
  running_eq_table 21 (p_28_12_12_0_0.cutWeight 2) p_28_12_12_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_28_12_12_0_0_pointLimit_eq : p_28_12_12_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_12_12_0_0.cutWeight 2) (fun _ => p_28_12_12_0_0.initialMass) p_28_12_12_0_0_pointTab p_28_12_12_0_0_pointRun]
  decide +kernel

private def p_28_12_12_0_0_chTabList : List Mass := [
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
  ![4726365815315, 483163796245, 64018286112, 4250293299],
  ![5856924601344, 769753290108, 166217957376, 5117203392],
  ![10904831567280, 915941416170, 185884173216, 5117203392],
  ![10904831567280, 915941416170, 185884173216, 5117203392],
  ![12951283010508, 1481813169690, 367553956032, 5117203392],
  ![21760527047778, 1647747098721, 404295719661, 5117203392],
  ![67598155819000, 1647747098721, 404295719661, 5117203392]
]
private def p_28_12_12_0_0_chTab (i : ℕ) : Mass := p_28_12_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_12_12_0_0.chargedWeight i k = p_28_12_12_0_0_chTab i k :=
  running_eq_table 21 p_28_12_12_0_0.chargedWeight p_28_12_12_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_28_12_12_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 115826941926), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37058222542), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (5118, 286589493863), (5118, 146188126062), (5118, 0), (5059, 565871753520), (5059, 165933929031), ((20335942 / 4205 : ℚ), 0)], [(825165, 30032357217), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2085406559), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (47921, 102199671264), (47921, 19666215840), (47921, 0), (46810, 181669782816), (46810, 36741763629), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_28_12_12_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_28_12_12_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (47174472047811970285 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨207400, (54230011521186743533 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨514382, 172168, (316574202295286723701 / 1188249132 : ℚ)⟩,
  ⟨582285, 172168, (379389502788346541173 / 1188249132 : ℚ)⟩,
  ⟨685857, 172858, (474562967073090663541 / 1188249132 : ℚ)⟩,
  ⟨690678, 172858, (479022748874734793845 / 1188249132 : ℚ)⟩,
  ⟨717830, 172858, (504140358391067800693 / 1188249132 : ℚ)⟩,
  ⟨756398, 172858, (539818612804220843125 / 1188249132 : ℚ)⟩,
  ⟨768191, 172858, (550728010602766627957 / 1188249132 : ℚ)⟩,
  ⟨777244, 172858, (559102705614234023029 / 1188249132 : ℚ)⟩,
  ⟨778355, 172858, (560130462839213618293 / 1188249132 : ℚ)⟩,
  ⟨(2908740615 / 3721 : ℚ), 172858, (2095791911490905426344093 / 4421475020172 : ℚ)⟩,
  ⟨825165, 173856, (602509953379956388981 / 1188249132 : ℚ)⟩
]
private theorem p_28_12_12_0_0_pointwise : p_28_12_12_0_0.Pointwise :=
  pointwise_of_checked p_28_12_12_0_0 p_28_12_12_0_0_chTab p_28_12_12_0_0_chRun p_28_12_12_0_0_frame p_28_12_12_0_0_v0 p_28_12_12_0_0_rest 120970293383552277
    (by decide +kernel) (by decide +kernel) (by rw [p_28_12_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_12_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_12_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_12_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_12_12_0_0.history (i.val + 1) k := by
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

theorem p_28_12_12_0_0_valid : p_28_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_12_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_12_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_28_12_12_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_28_12_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_12_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_12_12_0_0

section Prof_p_29_12_12_0_0
def p_29_12_12_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 234256],
    ![302, 5118, 47921, 234256],
    ![302, 5118, 47921, 234256],
    ![302, 5059, 46810, 234256],
    ![302, 5059, 46810, 234256],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [273216928, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 70450490, 112919808, 124420464, 122236098, 166464654, 180408621, 172885309]
  heightRates := [1327226, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5689817, 3476361, 3139666, 3200722, 2292935, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 5117203392]
  lossCap := 174176646096649832
  prefixCap := 175977469091974998
  degCap := 302
  widCap := 4836

private def p_29_12_12_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 7830, 2208, 0],
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_29_12_12_0_0_seedTab (i : ℕ) : Mass := p_29_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 0) i k = p_29_12_12_0_0_seedTab i k :=
  running_eq_table 21 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_12_12_0_0_seedLimit_eq : p_29_12_12_0_0.seedLimit = 618251182 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0.history p_29_12_12_0_0_seedTab p_29_12_12_0_0_seedRun]
  decide +kernel

private def p_29_12_12_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 10038],
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_29_12_12_0_0_pointTab (i : ℕ) : Mass := p_29_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 2) i k = p_29_12_12_0_0_pointTab i k :=
  running_eq_table 21 (p_29_12_12_0_0.cutWeight 2) p_29_12_12_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_12_12_0_0_pointLimit_eq : p_29_12_12_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_12_12_0_0.cutWeight 2) (fun _ => p_29_12_12_0_0.initialMass) p_29_12_12_0_0_pointTab p_29_12_12_0_0_pointRun]
  decide +kernel

private def p_29_12_12_0_0_chTabList : List Mass := [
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
  ![4726365815315, 483163796245, 64018286112, 4250293299],
  ![5856924601344, 769753290108, 166217957376, 5117203392],
  ![10904831567280, 915941416170, 185884173216, 5117203392],
  ![10904831567280, 915941416170, 185884173216, 5117203392],
  ![12951283010508, 1481813169690, 367553956032, 5117203392],
  ![21760527047778, 1647747098721, 404295719661, 5117203392],
  ![67598155819000, 1647747098721, 404295719661, 5117203392]
]
private def p_29_12_12_0_0_chTab (i : ℕ) : Mass := p_29_12_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_12_12_0_0.chargedWeight i k = p_29_12_12_0_0_chTab i k :=
  running_eq_table 21 p_29_12_12_0_0.chargedWeight p_29_12_12_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_29_12_12_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 115039763536), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37845400932), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (5118, 286589493863), (5118, 146188126062), (5118, 0), (5059, 565871753520), (5059, 165933929031), ((20335942 / 4205 : ℚ), 0)], [(812460, 29780645152), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2337118624), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (47921, 102199671264), (47921, 19666215840), (47921, 0), (46810, 181669782816), (46810, 36741763629), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_29_12_12_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_29_12_12_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (36356770790899889845 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨194695, (43412310264274663093 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨501677, 169748, (307059816103643935861 / 1188249132 : ℚ)⟩,
  ⟨569580, 169748, (369875116596703753333 / 1188249132 : ℚ)⟩,
  ⟨673152, 169748, (465686881948266886261 / 1188249132 : ℚ)⟩,
  ⟨677973, 169748, (470146663749911016565 / 1188249132 : ℚ)⟩,
  ⟨705125, 170438, (494625972199425012853 / 1188249132 : ℚ)⟩,
  ⟨743693, 170438, (530304226612578055285 / 1188249132 : ℚ)⟩,
  ⟨755486, 170438, (541213624411123840117 / 1188249132 : ℚ)⟩,
  ⟨764539, 170438, (549588319422591235189 / 1188249132 : ℚ)⟩,
  ⟨765650, 170438, (550616076647570830453 / 1188249132 : ℚ)⟩,
  ⟨(2861465310 / 3721 : ℚ), 170438, (2060388880471802612791453 / 4421475020172 : ℚ)⟩,
  ⟨812460, 171436, (592995567188313601141 / 1188249132 : ℚ)⟩
]
private theorem p_29_12_12_0_0_pointwise : p_29_12_12_0_0.Pointwise :=
  pointwise_of_checked p_29_12_12_0_0 p_29_12_12_0_0_chTab p_29_12_12_0_0_chRun p_29_12_12_0_0_frame p_29_12_12_0_0_v0 p_29_12_12_0_0_rest 118143494498824983
    (by decide +kernel) (by decide +kernel) (by rw [p_29_12_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_12_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_12_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_12_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_12_12_0_0.history (i.val + 1) k := by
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

theorem p_29_12_12_0_0_valid : p_29_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_12_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_12_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_29_12_12_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_29_12_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_12_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_12_12_0_0

section Prof_p_30_12_12_0_0
def p_30_12_12_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 40206⟩]
  historyTable := [
    ![14579, 178974, 825165, 4485760],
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
    ![302, 5118, 47921, 234256],
    ![302, 5118, 47921, 234256],
    ![302, 5118, 47921, 234256],
    ![302, 5059, 46810, 234256],
    ![302, 5059, 46810, 234256],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [262929957, 172809710, 147978418, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 70450490, 112919808, 124420464, 122236098, 166464654, 180408621, 172885309]
  heightRates := [1379848, 2198197, 2600266, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5689817, 3476361, 3139666, 3200722, 2292935, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 5117203392]
  lossCap := 172620409867228967
  prefixCap := 174448309749128838
  degCap := 302
  widCap := 4836

private def p_30_12_12_0_0_seedTabList : List Mass := [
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
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_30_12_12_0_0_seedTab (i : ℕ) : Mass := p_30_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_30_12_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_30_12_12_0_0.cutWeight 0) i k = p_30_12_12_0_0_seedTab i k :=
  running_eq_table 21 (p_30_12_12_0_0.cutWeight 0) p_30_12_12_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_30_12_12_0_0_seedLimit_eq : p_30_12_12_0_0.seedLimit = 606610323 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_30_12_12_0_0.cutWeight 0) p_30_12_12_0_0.history p_30_12_12_0_0_seedTab p_30_12_12_0_0_seedRun]
  decide +kernel

private def p_30_12_12_0_0_pointTabList : List Mass := [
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
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_30_12_12_0_0_pointTab (i : ℕ) : Mass := p_30_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_30_12_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_30_12_12_0_0.cutWeight 2) i k = p_30_12_12_0_0_pointTab i k :=
  running_eq_table 21 (p_30_12_12_0_0.cutWeight 2) p_30_12_12_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_30_12_12_0_0_pointLimit_eq : p_30_12_12_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_30_12_12_0_0.cutWeight 2) (fun _ => p_30_12_12_0_0.initialMass) p_30_12_12_0_0_pointTab p_30_12_12_0_0_pointRun]
  decide +kernel

private def p_30_12_12_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1886785371432, 110341032822, 28659365313, 150403432],
  ![1886785371432, 110341032822, 28659365313, 239603473],
  ![1886785371432, 110341032822, 28659365313, 408241762],
  ![1886785371432, 110341032822, 28659365313, 663269893],
  ![1886785371432, 110341032822, 28659365313, 913907205],
  ![1886785371432, 152885164468, 28659365313, 1581930116],
  ![1886785371432, 152885164468, 28659365313, 1581930116],
  ![1886785371432, 172925224185, 32117763776, 1675237200],
  ![1886785371432, 172925224185, 32117763776, 2182040176],
  ![1886785371432, 296472287628, 32117763776, 2677067888],
  ![2107536105580, 339345711980, 59811312320, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 4250293299],
  ![5856924601344, 769753290108, 166217957376, 5117203392],
  ![10904831567280, 915941416170, 185884173216, 5117203392],
  ![10904831567280, 915941416170, 185884173216, 5117203392],
  ![12951283010508, 1481813169690, 367553956032, 5117203392],
  ![21760527047778, 1647747098721, 404295719661, 5117203392],
  ![67598155819000, 1647747098721, 404295719661, 5117203392]
]
private def p_30_12_12_0_0_chTab (i : ℕ) : Mass := p_30_12_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_30_12_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_30_12_12_0_0.chargedWeight i k = p_30_12_12_0_0_chTab i k :=
  running_eq_table 21 p_30_12_12_0_0.chargedWeight p_30_12_12_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_30_12_12_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 110341032822), (117713, 0), (56756, 0), (39189, 0), (26836, 0), (15560, 42544131646), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (5118, 286589493863), (5118, 146188126062), (5118, 0), (5059, 565871753520), (5059, 165933929031), ((20335942 / 4205 : ℚ), 0)], [(825165, 28659365313), (625392, 0), (577589, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 3458398463), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (47921, 102199671264), (47921, 19666215840), (47921, 0), (46810, 181669782816), (46810, 36741763629), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_30_12_12_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_30_12_12_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (53693098778870868013 / 925074009882624 : ℚ), 110341032822⟩,
  ⟨247576, (97914411673289943085 / 925074009882624 : ℚ), 110341032822⟩,
  ⟨514382, 172168, (316574202295286723701 / 1188249132 : ℚ)⟩,
  ⟨582285, 172168, (379389502788346541173 / 1188249132 : ℚ)⟩,
  ⟨685857, 172858, (474562967073090663541 / 1188249132 : ℚ)⟩,
  ⟨690678, 172858, (479022748874734793845 / 1188249132 : ℚ)⟩,
  ⟨717830, 172858, (504140358391067800693 / 1188249132 : ℚ)⟩,
  ⟨756398, 172858, (539818612804220843125 / 1188249132 : ℚ)⟩,
  ⟨768191, 172858, (550728010602766627957 / 1188249132 : ℚ)⟩,
  ⟨777244, 172858, (559102705614234023029 / 1188249132 : ℚ)⟩,
  ⟨778355, 172858, (560130462839213618293 / 1188249132 : ℚ)⟩,
  ⟨(2908740615 / 3721 : ℚ), 172858, (2095791911490905426344093 / 4421475020172 : ℚ)⟩,
  ⟨825165, 173856, (602509953379956388981 / 1188249132 : ℚ)⟩
]
private theorem p_30_12_12_0_0_pointwise : p_30_12_12_0_0.Pointwise :=
  pointwise_of_checked p_30_12_12_0_0 p_30_12_12_0_0_chTab p_30_12_12_0_0_chRun p_30_12_12_0_0_frame p_30_12_12_0_0_v0 p_30_12_12_0_0_rest 120970293383552277
    (by decide +kernel) (by decide +kernel) (by rw [p_30_12_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_30_12_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_30_12_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_30_12_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_30_12_12_0_0.history (i.val + 1) k := by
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

theorem p_30_12_12_0_0_valid : p_30_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_30_12_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_12_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_30_12_12_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_30_12_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_30_12_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_30_12_12_0_0

section Prof_p_31_12_12_0_0
def p_31_12_12_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 40206⟩]
  historyTable := [
    ![14579, 176554, 812460, 4356895],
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
    ![302, 5118, 47921, 234256],
    ![302, 5118, 47921, 234256],
    ![302, 5118, 47921, 234256],
    ![302, 5059, 46810, 234256],
    ![302, 5059, 46810, 234256],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [260620672, 172809710, 147978418, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 70450490, 112919808, 124420464, 122236098, 166464654, 180408621, 172885309]
  heightRates := [1391661, 2198197, 2600266, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5689817, 3476361, 3139666, 3200722, 2292935, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 5117203392]
  lossCap := 169542224654716295
  prefixCap := 171343047650041461
  degCap := 302
  widCap := 4836

private def p_31_12_12_0_0_seedTabList : List Mass := [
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
  ![120618, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_31_12_12_0_0_seedTab (i : ℕ) : Mass := p_31_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 0) i k = p_31_12_12_0_0_seedTab i k :=
  running_eq_table 21 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_31_12_12_0_0_seedLimit_eq : p_31_12_12_0_0.seedLimit = 604301038 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0.history p_31_12_12_0_0_seedTab p_31_12_12_0_0_seedRun]
  decide +kernel

private def p_31_12_12_0_0_pointTabList : List Mass := [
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
  ![0, 0, 120618, 10038],
  ![0, 0, 391000, 10038]
]
private def p_31_12_12_0_0_pointTab (i : ℕ) : Mass := p_31_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 2) i k = p_31_12_12_0_0_pointTab i k :=
  running_eq_table 21 (p_31_12_12_0_0.cutWeight 2) p_31_12_12_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_31_12_12_0_0_pointLimit_eq : p_31_12_12_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_31_12_12_0_0.cutWeight 2) (fun _ => p_31_12_12_0_0.initialMass) p_31_12_12_0_0_pointTab p_31_12_12_0_0_pointRun]
  decide +kernel

private def p_31_12_12_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1870213942272, 109543656040, 28407653248, 151691049],
  ![1870213942272, 109543656040, 28407653248, 239603473],
  ![1870213942272, 109543656040, 28407653248, 408241762],
  ![1870213942272, 109543656040, 28407653248, 663269893],
  ![1870213942272, 109543656040, 28407653248, 913907205],
  ![1870213942272, 152885164468, 28407653248, 1581930116],
  ![1870213942272, 152885164468, 28407653248, 1581930116],
  ![1870213942272, 172925224185, 32117763776, 1675237200],
  ![1870213942272, 172925224185, 32117763776, 2182040176],
  ![1870213942272, 296472287628, 32117763776, 2677067888],
  ![2107536105580, 339345711980, 59811312320, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3611125120],
  ![3256147473645, 397992927600, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 3657711712],
  ![4726365815315, 483163796245, 64018286112, 4250293299],
  ![5856924601344, 769753290108, 166217957376, 5117203392],
  ![10904831567280, 915941416170, 185884173216, 5117203392],
  ![10904831567280, 915941416170, 185884173216, 5117203392],
  ![12951283010508, 1481813169690, 367553956032, 5117203392],
  ![21760527047778, 1647747098721, 404295719661, 5117203392],
  ![67598155819000, 1647747098721, 404295719661, 5117203392]
]
private def p_31_12_12_0_0_chTab (i : ℕ) : Mass := p_31_12_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_31_12_12_0_0.chargedWeight i k = p_31_12_12_0_0_chTab i k :=
  running_eq_table 21 p_31_12_12_0_0.chargedWeight p_31_12_12_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_31_12_12_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 109543656040), (117713, 0), (56756, 0), (39189, 0), (26836, 0), (15560, 43341508428), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (5118, 286589493863), (5118, 146188126062), (5118, 0), (5059, 565871753520), (5059, 165933929031), ((20335942 / 4205 : ℚ), 0)], [(812460, 28407653248), (625392, 0), (577589, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 3710110528), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (47921, 102199671264), (47921, 19666215840), (47921, 0), (46810, 181669782816), (46810, 36741763629), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_31_12_12_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_31_12_12_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (42887515752400583317 / 925074009882624 : ℚ), 109543656040⟩,
  ⟨234871, (87108828646819658389 / 925074009882624 : ℚ), 109543656040⟩,
  ⟨501677, 169748, (307059816103643935861 / 1188249132 : ℚ)⟩,
  ⟨569580, 169748, (369875116596703753333 / 1188249132 : ℚ)⟩,
  ⟨673152, 169748, (465686881948266886261 / 1188249132 : ℚ)⟩,
  ⟨677973, 169748, (470146663749911016565 / 1188249132 : ℚ)⟩,
  ⟨705125, 170438, (494625972199425012853 / 1188249132 : ℚ)⟩,
  ⟨743693, 170438, (530304226612578055285 / 1188249132 : ℚ)⟩,
  ⟨755486, 170438, (541213624411123840117 / 1188249132 : ℚ)⟩,
  ⟨764539, 170438, (549588319422591235189 / 1188249132 : ℚ)⟩,
  ⟨765650, 170438, (550616076647570830453 / 1188249132 : ℚ)⟩,
  ⟨(2861465310 / 3721 : ℚ), 170438, (2060388880471802612791453 / 4421475020172 : ℚ)⟩,
  ⟨812460, 171436, (592995567188313601141 / 1188249132 : ℚ)⟩
]
private theorem p_31_12_12_0_0_pointwise : p_31_12_12_0_0.Pointwise :=
  pointwise_of_checked p_31_12_12_0_0 p_31_12_12_0_0_chTab p_31_12_12_0_0_chRun p_31_12_12_0_0_frame p_31_12_12_0_0_v0 p_31_12_12_0_0_rest 118143494498824983
    (by decide +kernel) (by decide +kernel) (by rw [p_31_12_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_31_12_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_31_12_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_31_12_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_31_12_12_0_0.history (i.val + 1) k := by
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

theorem p_31_12_12_0_0_valid : p_31_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_31_12_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_12_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_31_12_12_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_31_12_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_31_12_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_31_12_12_0_0

section Prof_p_28_4_4_0_0
def p_28_4_4_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 17772⟩, ⟨2387, 3322, 747, 40206⟩]
  historyTable := [
    ![14579, 178974, 825165, 4485760],
    ![8316, 125921, 625392, 3654180],
    ![3993, 60692, 617765, 3654180],
    ![3576, 39189, 310783, 1510882],
    ![2448, 26836, 242880, 1218816],
    ![1403, 15560, 139308, 715716],
    ![1403, 15560, 139308, 715716],
    ![1348, 15560, 134487, 707281],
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
  degreeRates := [275526213, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 93753672, 75348926, 61128803, 97298542, 98238369, 95876782, 93677579, 80111256, 118724248, 124420464, 122236098, 175171314, 180408621, 172885309]
  heightRates := [1315414, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4225681, 5306652, 6588483, 4068318, 4028656, 4128319, 4229518, 4977779, 3298885, 3139666, 3200722, 2169722, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4855958720]
  lossCap := 177383814304920425
  prefixCap := 179211714186820296
  degCap := 302
  widCap := 4836

private def p_28_4_4_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 382, 109, 0],
  ![8040, 382, 109, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
  ![13234, 1088, 314, 0],
  ![13234, 1088, 314, 0],
  ![17772, 1305, 368, 0],
  ![17772, 1305, 368, 0],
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
private def p_28_4_4_0_0_seedTab (i : ℕ) : Mass := p_28_4_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_4_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_4_4_0_0.cutWeight 0) i k = p_28_4_4_0_0_seedTab i k :=
  running_eq_table 21 (p_28_4_4_0_0.cutWeight 0) p_28_4_4_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_28_4_4_0_0_seedLimit_eq : p_28_4_4_0_0.seedLimit = 629266029 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_4_4_0_0.cutWeight 0) p_28_4_4_0_0.history p_28_4_4_0_0_seedTab p_28_4_4_0_0_seedRun]
  decide +kernel

private def p_28_4_4_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 491],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
  ![0, 0, 13234, 1402],
  ![0, 0, 13234, 1402],
  ![0, 0, 17772, 1673],
  ![0, 0, 17772, 1673],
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
private def p_28_4_4_0_0_pointTab (i : ℕ) : Mass := p_28_4_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_4_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_4_4_0_0.cutWeight 2) i k = p_28_4_4_0_0_pointTab i k :=
  running_eq_table 21 (p_28_4_4_0_0.cutWeight 2) p_28_4_4_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_28_4_4_0_0_pointLimit_eq : p_28_4_4_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_4_4_0_0.cutWeight 2) (fun _ => p_28_4_4_0_0.initialMass) p_28_4_4_0_0_pointTab p_28_4_4_0_0_pointRun]
  decide +kernel

private def p_28_4_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2215230752520, 115826941926, 30032357217, 143380126],
  ![2215230752520, 115826941926, 30032357217, 226039513],
  ![2215230752520, 115826941926, 30032357217, 386189385],
  ![2215230752520, 115826941926, 30032357217, 663269893],
  ![2215230752520, 115826941926, 30032357217, 913907205],
  ![2215230752520, 152885164468, 30032357217, 1581930116],
  ![2215230752520, 152885164468, 30032357217, 1581930116],
  ![2215230752520, 197447344692, 34501351296, 1581930116],
  ![2215230752520, 197447344692, 34501351296, 1952847936],
  ![2215230752520, 282685187349, 34501351296, 2424561744],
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
private def p_28_4_4_0_0_chTab (i : ℕ) : Mass := p_28_4_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_4_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_4_4_0_0.chargedWeight i k = p_28_4_4_0_0_chTab i k :=
  running_eq_table 21 p_28_4_4_0_0.chargedWeight p_28_4_4_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_28_4_4_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 115826941926), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37058222542), (15560, 0), (15560, 44562180224), (12518, 0), (7939, 85237842657), (7939, 115868302263), (7939, 8661390838), (7939, 0), (7227, 71936420565), (7227, 0), (5118, 375100410425), (5118, 61689704730), (5118, 0), (5059, 687011768754), (5059, 44793913797), ((20335942 / 4205 : ℚ), 0)], [(825165, 30032357217), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 4468994079), (107335, 0), (80044, 0), (80044, 37110375616), (80044, 691712672), (80044, 0), (66077, 0), (66077, 0), (47921, 102458653472), (47921, 11122080160), (47921, 0), (46810, 200894088096), (46810, 17517458349), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_28_4_4_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_28_4_4_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (47174472047811970285 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨207400, (54230011521186743533 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨514382, 171035, (317622311148483736693 / 1188249132 : ℚ)⟩,
  ⟨582285, 171035, (380437611641543554165 / 1188249132 : ℚ)⟩,
  ⟨685857, 171035, (476249376993106687093 / 1188249132 : ℚ)⟩,
  ⟨690678, 171035, (480709158794750817397 / 1188249132 : ℚ)⟩,
  ⟨717830, 171747, (505168115616047395957 / 1188249132 : ℚ)⟩,
  ⟨745121, 171747, (530414310419754087541 / 1188249132 : ℚ)⟩,
  ⟨759088, 171747, (543334819115784696949 / 1188249132 : ℚ)⟩,
  ⟨777244, 171747, (560130462839213618293 / 1188249132 : ℚ)⟩,
  ⟨778355, 171747, (561158220064193213557 / 1188249132 : ℚ)⟩,
  ⟨(2908740615 / 3721 : ℚ), 171747, (2099616196125054500321437 / 4421475020172 : ℚ)⟩,
  ⟨825165, 173856, (602509953379956388981 / 1188249132 : ℚ)⟩
]
private theorem p_28_4_4_0_0_pointwise : p_28_4_4_0_0.Pointwise :=
  pointwise_of_checked p_28_4_4_0_0 p_28_4_4_0_0_chTab p_28_4_4_0_0_chRun p_28_4_4_0_0_frame p_28_4_4_0_0_v0 p_28_4_4_0_0_rest 120975390595953338
    (by decide +kernel) (by decide +kernel) (by rw [p_28_4_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_4_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_4_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_4_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_4_4_0_0.history (i.val + 1) k := by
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

theorem p_28_4_4_0_0_valid : p_28_4_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_4_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_4_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_28_4_4_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_28_4_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_4_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_4_4_0_0

section Prof_p_28_28_12_0_0
def p_28_28_12_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [275526213, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 68289076, 105462228, 116927654, 110420460, 156669822, 164084400, 168106066]
  heightRates := [1315414, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5879084, 3735223, 3349102, 3563117, 2455772, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1498812962382, 367713140400, 5498248256]
  lossCap := 173136665252168248
  prefixCap := 174964565134068119
  degCap := 302
  widCap := 4306

private def p_28_28_12_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 7830, 2208, 0],
  ![99147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_28_28_12_0_0_seedTab (i : ℕ) : Mass := p_28_28_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 0) i k = p_28_28_12_0_0_seedTab i k :=
  running_eq_table 21 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_28_28_12_0_0_seedLimit_eq : p_28_28_12_0_0.seedLimit = 613500084 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0.history p_28_28_12_0_0_seedTab p_28_28_12_0_0_seedRun]
  decide +kernel

private def p_28_28_12_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 10038],
  ![0, 0, 99147, 10038],
  ![0, 0, 391000, 10038]
]
private def p_28_28_12_0_0_pointTab (i : ℕ) : Mass := p_28_28_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 2) i k = p_28_28_12_0_0_pointTab i k :=
  running_eq_table 21 (p_28_28_12_0_0.cutWeight 2) p_28_28_12_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_28_28_12_0_0_pointLimit_eq : p_28_28_12_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_28_12_0_0.cutWeight 2) (fun _ => p_28_28_12_0_0.initialMass) p_28_28_12_0_0_pointTab p_28_28_12_0_0_pointRun]
  decide +kernel

private def p_28_28_12_0_0_chTabList : List Mass := [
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
  ![4726365815315, 483163796245, 64018286112, 4391675748],
  ![5470114841904, 744251376724, 155240399616, 5498248256],
  ![10248124234830, 895709462890, 174689915076, 5498248256],
  ![10248124234830, 895709462890, 174689915076, 5498248256],
  ![12189225491244, 1417788679404, 345926966976, 5498248256],
  ![16268476006800, 1498812962382, 367713140400, 5498248256],
  ![65729471806000, 1498812962382, 367713140400, 5498248256]
]
private def p_28_28_12_0_0_chTab (i : ℕ) : Mass := p_28_28_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_28_12_0_0.chargedWeight i k = p_28_28_12_0_0_chTab i k :=
  running_eq_table 21 p_28_28_12_0_0.chargedWeight p_28_28_12_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_28_28_12_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 115826941926), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37058222542), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4603, 261087580479), (4603, 151458086166), (4603, 0), (4603, 522079216514), (4603, 81024282978), ((72433303 / 16820 : ℚ), 0)], [(825165, 30032357217), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2085406559), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (44681, 91222113504), (44681, 19449515460), (44681, 0), (43991, 171237051900), (43991, 21786173424), ((20508367 / 512 : ℚ), 0)]⟩
private def p_28_28_12_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_28_28_12_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (47174472047811970285 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨207400, (54230011521186743533 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨514382, 172168, (316574202295286723701 / 1188249132 : ℚ)⟩,
  ⟨582285, 172168, (379389502788346541173 / 1188249132 : ℚ)⟩,
  ⟨685857, 172858, (474562967073090663541 / 1188249132 : ℚ)⟩,
  ⟨690678, 172858, (479022748874734793845 / 1188249132 : ℚ)⟩,
  ⟨717830, 172858, (504140358391067800693 / 1188249132 : ℚ)⟩,
  ⟨756398, 172858, (539818612804220843125 / 1188249132 : ℚ)⟩,
  ⟨768191, 172858, (550728010602766627957 / 1188249132 : ℚ)⟩,
  ⟨780484, 172858, (562099945406253724789 / 1188249132 : ℚ)⟩,
  ⟨781174, 172858, (562738246473072735349 / 1188249132 : ℚ)⟩,
  ⟨(401976113 / 512 : ℚ), 172858, (566378963771439404149 / 1188249132 : ℚ)⟩,
  ⟨825165, 174371, (602033540264866837621 / 1188249132 : ℚ)⟩
]
private theorem p_28_28_12_0_0_pointwise : p_28_28_12_0_0.Pointwise :=
  pointwise_of_checked p_28_28_12_0_0 p_28_28_12_0_0_chTab p_28_28_12_0_0_chRun p_28_28_12_0_0_frame p_28_28_12_0_0_v0 p_28_28_12_0_0_rest 117329195150493443
    (by decide +kernel) (by decide +kernel) (by rw [p_28_28_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_28_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_28_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_28_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_28_12_0_0.history (i.val + 1) k := by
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

theorem p_28_28_12_0_0_valid : p_28_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_28_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_28_28_12_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_28_28_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_28_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_28_12_0_0

section Prof_p_28_28_28_0_0
def p_28_28_28_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [275526213, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1315414, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 170763301611428862
  prefixCap := 172591201493328733
  degCap := 302
  widCap := 3970

private def p_28_28_28_0_0_seedTabList : List Mass := [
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
  ![87645, 5220, 1494, 0],
  ![87645, 5220, 1494, 0],
  ![87645, 7830, 2208, 0],
  ![87645, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def p_28_28_28_0_0_seedTab (i : ℕ) : Mass := p_28_28_28_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 0) i k = p_28_28_28_0_0_seedTab i k :=
  running_eq_table 21 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_28_28_28_0_0_seedLimit_eq : p_28_28_28_0_0.seedLimit = 608477202 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0.history p_28_28_28_0_0_seedTab p_28_28_28_0_0_seedRun]
  decide +kernel

private def p_28_28_28_0_0_pointTabList : List Mass := [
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
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 6692],
  ![0, 0, 87645, 10038],
  ![0, 0, 87645, 10038],
  ![0, 0, 391000, 10038]
]
private def p_28_28_28_0_0_pointTab (i : ℕ) : Mass := p_28_28_28_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 2) i k = p_28_28_28_0_0_pointTab i k :=
  running_eq_table 21 (p_28_28_28_0_0.cutWeight 2) p_28_28_28_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_28_28_28_0_0_pointLimit_eq : p_28_28_28_0_0.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_28_28_28_0_0.cutWeight 2) (fun _ => p_28_28_28_0_0.initialMass) p_28_28_28_0_0_pointTab p_28_28_28_0_0_pointRun]
  decide +kernel

private def p_28_28_28_0_0_chTabList : List Mass := [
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
  ![4726365815315, 483163796245, 64018286112, 4484441943],
  ![5185784009616, 727042900292, 147171166464, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![11668014021636, 1373999032032, 331135124544, 5821964608],
  ![13107592170792, 1398743705769, 343424339784, 5821964608],
  ![64608522899000, 1440704596305, 343424339784, 5821964608]
]
private def p_28_28_28_0_0_chTab (i : ℕ) : Mass := p_28_28_28_0_0_chTabList.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_28_28_28_0_0.chargedWeight i k = p_28_28_28_0_0_chTab i k :=
  running_eq_table 21 p_28_28_28_0_0.chargedWeight p_28_28_28_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_28_28_28_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 115826941926), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37058222542), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(825165, 30032357217), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2085406559), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_28_28_28_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_28_28_28_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (47174472047811970285 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨207400, (54230011521186743533 / 925074009882624 : ℚ), 115826941926⟩,
  ⟨514382, 172168, (316574202295286723701 / 1188249132 : ℚ)⟩,
  ⟨582285, 172168, (379389502788346541173 / 1188249132 : ℚ)⟩,
  ⟨685857, 172858, (474562967073090663541 / 1188249132 : ℚ)⟩,
  ⟨690678, 172858, (479022748874734793845 / 1188249132 : ℚ)⟩,
  ⟨717830, 172858, (504140358391067800693 / 1188249132 : ℚ)⟩,
  ⟨756398, 172858, (539818612804220843125 / 1188249132 : ℚ)⟩,
  ⟨768191, 172858, (550728010602766627957 / 1188249132 : ℚ)⟩,
  ⟨783052, 172858, (564475535463632303221 / 1188249132 : ℚ)⟩,
  ⟨(5479678215 / 6962 : ℚ), 172858, (1977922841022174619142893 / 4136295228492 : ℚ)⟩,
  ⟨825165, 174697, (601731966137645102197 / 1188249132 : ℚ)⟩
]
private theorem p_28_28_28_0_0_pointwise : p_28_28_28_0_0.Pointwise :=
  pointwise_of_checked p_28_28_28_0_0 p_28_28_28_0_0_chTab p_28_28_28_0_0_chRun p_28_28_28_0_0_frame p_28_28_28_0_0_v0 p_28_28_28_0_0_rest 115248316552427752
    (by decide +kernel) (by decide +kernel) (by rw [p_28_28_28_0_0_seedLimit_eq]; decide +kernel)

private theorem p_28_28_28_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_28_28_28_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_28_28_28_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_28_28_28_0_0.history (i.val + 1) k := by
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

theorem p_28_28_28_0_0_valid : p_28_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_28_28_28_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_28_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_28_28_28_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_28_28_28_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_28_28_28_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_28_28_28_0_0

end
end Koala6972.Band2283.WideProfiles
