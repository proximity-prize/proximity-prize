import ProximityPrize.SubmissionLower.Band2295_WideShrink

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6971.Band2295.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969
open Koala6971.Band2295.WideShrink
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open P1_7_4 (Mass)

section Prof_p9b_all5_a3s9
def p9b_all5_a3s9 : Profile where
  helperShape := ![⟨325, 453, 98, 4410⟩, ⟨384, 532, 120, 5200⟩, ⟨506, 701, 157, 6820⟩, ⟨1200, 1673, 368, 13580⟩, ⟨2387, 3322, 747, 29770⟩]
  historyTable := [
    ![13403, 158298, 737343, 3847837],
    ![8851, 99550, 576240, 2941225],
    ![4232, 48258, 484838, 2451800],
    ![3439, 38116, 303715, 1495096],
    ![2373, 26085, 227040, 1115136],
    ![1372, 15184, 132845, 652811],
    ![1372, 15184, 132845, 652811],
    ![1301, 15184, 131379, 652811],
    ![966, 11151, 107243, 555015],
    ![523, 10425, 106313, 555015],
    ![523, 6629, 67150, 276797],
    ![523, 6629, 67150, 276797],
    ![523, 6015, 55297, 229232],
    ![443, 6015, 55297, 229232],
    ![292, 6015, 55297, 229232],
    ![292, 4229, 41693, 165261],
    ![292, 4229, 41693, 165261],
    ![292, 4229, 41693, 165261],
    ![292, 4172, 39521, 165261],
    ![292, 4172, 39521, 165261],
    ![292, (16629083 / 4205 : ℚ), (528357456 / 14161 : ℚ), (135094129 / 961 : ℚ)]
  ]
  degreeRates := [223395536, 156188600, 131234158, 91872339, 66019380, 76947602, 76947602, 85830172, 67135759, 59830149, 82119641, 80928770, 77923899, 89213338, 65488324, 99308916, 101454372, 101454372, 143721288, 146873781, 201566009]
  heightRates := [1666446, 2463262, 2961260, 4319646, 6083489, 5195174, 5195174, 4634425, 5982350, 6736554, 4854690, 4925383, 5127768, 4453692, 6132454, 3982651, 3892128, 3892128, 2687563, 2618466, 1851081]
  retainedCredit := ![106995268897380, 1644533589976, 329144143221, 5934139104]
  lossCap := 145828384631853198
  prefixCap := 147469063225392445
  degCap := 292
  widCap := 3954

private def p9b_all5_a3s9_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5200, 412, 120, 0],
  ![5200, 412, 120, 0],
  ![6820, 544, 157, 0],
  ![6820, 544, 157, 0],
  ![6820, 544, 157, 0],
  ![13640, 1088, 314, 0],
  ![13640, 1088, 314, 0],
  ![13640, 1305, 368, 0],
  ![13640, 1305, 368, 0],
  ![13640, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![81480, 7830, 2208, 0],
  ![89310, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p9b_all5_a3s9_seedTab (i : ℕ) : Mass := p9b_all5_a3s9_seedTabList.getD i (fun _ => 0)
private theorem p9b_all5_a3s9_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p9b_all5_a3s9.cutWeight 0) i k = p9b_all5_a3s9_seedTab i k :=
  running_eq_table 21 (p9b_all5_a3s9.cutWeight 0) p9b_all5_a3s9_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p9b_all5_a3s9_seedLimit_eq : p9b_all5_a3s9.seedLimit = 582195731 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p9b_all5_a3s9.cutWeight 0) p9b_all5_a3s9.history p9b_all5_a3s9_seedTab p9b_all5_a3s9_seedRun]
  decide +kernel

private def p9b_all5_a3s9_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5200, 532],
  ![0, 0, 5200, 532],
  ![0, 0, 6820, 701],
  ![0, 0, 6820, 701],
  ![0, 0, 6820, 701],
  ![0, 0, 13640, 1402],
  ![0, 0, 13640, 1402],
  ![0, 0, 13640, 1673],
  ![0, 0, 13640, 1673],
  ![0, 0, 13640, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 81480, 10038],
  ![0, 0, 89310, 10038],
  ![0, 0, 530820, 10038]
]
private def p9b_all5_a3s9_pointTab (i : ℕ) : Mass := p9b_all5_a3s9_pointTabList.getD i (fun _ => 0)
private theorem p9b_all5_a3s9_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p9b_all5_a3s9.cutWeight 2) i k = p9b_all5_a3s9_pointTab i k :=
  running_eq_table 21 (p9b_all5_a3s9.cutWeight 2) p9b_all5_a3s9_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p9b_all5_a3s9_pointLimit_eq : p9b_all5_a3s9.pointLimit = 430020999066 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p9b_all5_a3s9.cutWeight 2) (fun _ => p9b_all5_a3s9.initialMass) p9b_all5_a3s9_pointTab p9b_all5_a3s9_pointRun]
  decide +kernel

private def p9b_all5_a3s9_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1161656787200, 100704480032, 26807464320, 199973520],
  ![1161656787200, 100704480032, 26807464320, 295591440],
  ![1161656787200, 100704480032, 26807464320, 464917820],
  ![1161656787200, 100704480032, 26807464320, 678184422],
  ![1161656787200, 100704480032, 26807464320, 955107773],
  ![1161656787200, 154581164336, 26807464320, 1631284636],
  ![1161656787200, 154581164336, 26807464320, 1631284636],
  ![1165573735760, 174943865960, 31585503296, 1705468400],
  ![1165573735760, 174943865960, 31585503296, 2201504800],
  ![1165573735760, 174943865960, 31585503296, 2479051872],
  ![2417355872117, 357239772540, 60440055776, 3573051840],
  ![2417355872117, 357239772540, 60440055776, 3625081888],
  ![3207269758941, 414435179502, 60440055776, 3774037248],
  ![6528453648164, 555636618526, 66642363486, 3774037248],
  ![6528453648164, 555636618526, 66642363486, 4580943138],
  ![6528453648164, 734730143840, 146182724352, 5862462272],
  ![6528453648164, 754227316920, 151572831768, 5862462272],
  ![6528453648164, 754227316920, 151572831768, 5862462272],
  ![11710410546240, 1344320318280, 317336603904, 5934139104],
  ![13117297381110, 1368455156685, 329144143221, 5934139104],
  ![106995268897380, 1644533589976, 329144143221, 5934139104]
]
private def p9b_all5_a3s9_chTab (i : ℕ) : Mass := p9b_all5_a3s9_chTabList.getD i (fun _ => 0)
private theorem p9b_all5_a3s9_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p9b_all5_a3s9.chargedWeight i k = p9b_all5_a3s9_chTab i k :=
  running_eq_table 21 p9b_all5_a3s9.chargedWeight p9b_all5_a3s9_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p9b_all5_a3s9_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 158298, 737343, [(158298, 100704480032), (99550, 0), (48258, 0), (38116, 0), (26085, 0), (15184, 53876684304), (15184, 0), (15184, 20362701624), (11151, 0), (10425, 0), (6629, 182295906580), (6629, 0), (6015, 57195406962), (6015, 141201439024), (6015, 0), (4229, 179093525314), (4229, 19497173080), (4229, 0), (4172, 590093001360), (4172, 24134838405), ((16629083 / 4205 : ℚ), 276078433291)], [(737343, 26807464320), (576240, 0), (484838, 0), (303715, 0), (227040, 0), (132845, 0), (132845, 0), (131379, 4778038976), (107243, 0), (106313, 0), (67150, 28854552480), (67150, 0), (55297, 0), (55297, 6202307710), (55297, 0), (41693, 79540360866), (41693, 5390107416), (41693, 0), (39521, 165763772136), (39521, 11807539317), ((528357456 / 14161 : ℚ), 0)]⟩
private def p9b_all5_a3s9_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p9b_all5_a3s9_rest : List Research6970.ExactRank.Vertex := [
  ⟨161103, (12845298284409989521 / 404918467559424 : ℚ), 100704480032⟩,
  ⟨252505, (49855656056276461969 / 404918467559424 : ℚ), 100704480032⟩,
  ⟨433628, 151669, (22834162222900248125 / 104044401 : ℚ)⟩,
  ⟨510303, 151669, (29043586922924015165 / 104044401 : ℚ)⟩,
  ⟨604498, 151669, (36671845933276003901 / 104044401 : ℚ)⟩,
  ⟨605964, 151669, (183952840139822135089 / 520222005 : ℚ)⟩,
  ⟨630100, 152283, (193477332333754906417 / 520222005 : ℚ)⟩,
  ⟨631030, 152283, (193853906508585170737 / 520222005 : ℚ)⟩,
  ⟨670193, 152283, (209711728453614892849 / 520222005 : ℚ)⟩,
  ⟨682046, 152283, (214511227049596745521 / 520222005 : ℚ)⟩,
  ⟨695650, 152283, (220019737882275149617 / 520222005 : ℚ)⟩,
  ⟨697822, 152283, (44179844158762843709 / 104044401 : ℚ)⟩,
  ⟨(9913156767 / 14161 : ℚ), 152283, (89737930881934122095627 / 210481823223 : ℚ)⟩,
  ⟨737343, 152283, (236902003550230214449 / 520222005 : ℚ)⟩
]
private theorem p9b_all5_a3s9_pointwise : p9b_all5_a3s9.Pointwise :=
  pointwise_of_checked p9b_all5_a3s9 p9b_all5_a3s9_chTab p9b_all5_a3s9_chRun p9b_all5_a3s9_frame p9b_all5_a3s9_v0 p9b_all5_a3s9_rest 94605529381961560
    (by decide +kernel) (by decide +kernel) (by rw [p9b_all5_a3s9_seedLimit_eq]; decide +kernel)

private theorem p9b_all5_a3s9_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p9b_all5_a3s9.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p9b_all5_a3s9.movingShape j) (WideData.reserve j) true k) ≤
      p9b_all5_a3s9.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 61 (by decide)).trans (by decide +kernel))

private theorem p9b_all5_a3s9_rate_spec (i : Fin 21) :
    Band.near.RateOK (p9b_all5_a3s9.degreeRate i.val) (p9b_all5_a3s9.heightRate i.val) ∧
    min p9b_all5_a3s9.seedLimit (P1_7_4.dotQ (p9b_all5_a3s9.cutWeight 0 i.val) (p9b_all5_a3s9.history i.val)) ≤ p9b_all5_a3s9.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p9b_all5_a3s9.degreeRate i.val : ℚ) ∧
      min p9b_all5_a3s9.seedLimit (P1_7_4.dotQ (p9b_all5_a3s9.cutWeight 0 i.val) (p9b_all5_a3s9.history i.val)) ≤ (p9b_all5_a3s9.degreeRate i.val : ℚ) := by
    rw [p9b_all5_a3s9_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 0) (p9b_all5_a3s9.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 1) (p9b_all5_a3s9.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 2) (p9b_all5_a3s9.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 3) (p9b_all5_a3s9.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 4) (p9b_all5_a3s9.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 5) (p9b_all5_a3s9.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 6) (p9b_all5_a3s9.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 7) (p9b_all5_a3s9.heightRate 7) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 8) (p9b_all5_a3s9.heightRate 8) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 9) (p9b_all5_a3s9.heightRate 9) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 10) (p9b_all5_a3s9.heightRate 10) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 11) (p9b_all5_a3s9.heightRate 11) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 12) (p9b_all5_a3s9.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 13) (p9b_all5_a3s9.heightRate 13) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 14) (p9b_all5_a3s9.heightRate 14) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 15) (p9b_all5_a3s9.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 16) (p9b_all5_a3s9.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 17) (p9b_all5_a3s9.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 18) (p9b_all5_a3s9.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 19) (p9b_all5_a3s9.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b_all5_a3s9.degreeRate 20) (p9b_all5_a3s9.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p9b_all5_a3s9_valid : p9b_all5_a3s9.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p9b_all5_a3s9_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p9b_all5_a3s9_seedLimit_eq]; decide +kernel
  rate_spec := p9b_all5_a3s9_rate_spec
  pointwise := p9b_all5_a3s9_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p9b_all5_a3s9_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p9b_all5_a3s9

section Prof_p9b2_all5_a3s12
def p9b2_all5_a3s12 : Profile where
  helperShape := ![⟨325, 453, 98, 4250⟩, ⟨384, 532, 120, 5000⟩, ⟨506, 701, 157, 6560⟩, ⟨1200, 1673, 368, 13090⟩, ⟨2387, 3322, 747, 28640⟩]
  historyTable := [
    ![13403, 157658, 733983, 3804317],
    ![8851, 97700, 576240, 2941225],
    ![4232, 47369, 475838, 2357500],
    ![3439, 37401, 297995, 1438098],
    ![2373, 25597, 227040, 1115136],
    ![1372, 14897, 130339, 636273],
    ![1372, 14897, 130339, 636273],
    ![1301, 14897, 129079, 636273],
    ![966, 10990, 107243, 534989],
    ![523, 10338, 105438, 534989],
    ![523, 6510, 65957, 266809],
    ![523, 6510, 65957, 266809],
    ![523, 5908, 54321, 223392],
    ![443, 5908, 54321, 223392],
    ![292, 5908, 54321, 223392],
    ![292, 4144, 40847, 162996],
    ![292, 4144, 40847, 162996],
    ![292, 4144, 40847, 162996],
    ![292, 4106, 38888, 162996],
    ![292, 4106, 38888, 162996],
    ![292, (32554741 / 8410 : ℚ), (154446424 / 4225 : ℚ), (1997296320 / 14641 : ℚ)]
  ]
  degreeRates := [220048056, 153656200, 128237222, 89691199, 65136928, 75135022, 75135022, 83971747, 66452314, 59138344, 80931003, 79227592, 76926293, 88208741, 64153767, 97047584, 99092778, 99092778, 140948364, 143955498, 200611490]
  heightRates := [1693960, 2505354, 3032352, 4429602, 6168461, 5320320, 5320320, 4744745, 6044267, 6816161, 4925251, 5037757, 5196645, 4504336, 6269203, 4078063, 3991770, 3991770, 2748341, 2682429, 1862588]
  retainedCredit := ![106488591121800, 1647507095320, 322604271018, 6068336928]
  lossCap := 143701259354959981
  prefixCap := 145334776554428508
  degCap := 292
  widCap := 3870

private def p9b2_all5_a3s12_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5000, 412, 120, 0],
  ![5000, 412, 120, 0],
  ![6560, 544, 157, 0],
  ![6560, 544, 157, 0],
  ![6560, 544, 157, 0],
  ![13120, 1088, 314, 0],
  ![13120, 1088, 314, 0],
  ![13120, 1305, 368, 0],
  ![13120, 1305, 368, 0],
  ![13120, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![78540, 7830, 2208, 0],
  ![85920, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p9b2_all5_a3s12_seedTab (i : ℕ) : Mass := p9b2_all5_a3s12_seedTabList.getD i (fun _ => 0)
private theorem p9b2_all5_a3s12_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p9b2_all5_a3s12.cutWeight 0) i k = p9b2_all5_a3s12_seedTab i k :=
  running_eq_table 21 (p9b2_all5_a3s12.cutWeight 0) p9b2_all5_a3s12_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p9b2_all5_a3s12_seedLimit_eq : p9b2_all5_a3s12.seedLimit = 575219196 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p9b2_all5_a3s12.cutWeight 0) p9b2_all5_a3s12.history p9b2_all5_a3s12_seedTab p9b2_all5_a3s12_seedRun]
  decide +kernel

private def p9b2_all5_a3s12_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5000, 532],
  ![0, 0, 5000, 532],
  ![0, 0, 6560, 701],
  ![0, 0, 6560, 701],
  ![0, 0, 6560, 701],
  ![0, 0, 13120, 1402],
  ![0, 0, 13120, 1402],
  ![0, 0, 13120, 1673],
  ![0, 0, 13120, 1673],
  ![0, 0, 13120, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 78540, 10038],
  ![0, 0, 85920, 10038],
  ![0, 0, 530820, 10038]
]
private def p9b2_all5_a3s12_pointTab (i : ℕ) : Mass := p9b2_all5_a3s12_pointTabList.getD i (fun _ => 0)
private theorem p9b2_all5_a3s12_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p9b2_all5_a3s12.cutWeight 2) i k = p9b2_all5_a3s12_pointTab i k :=
  running_eq_table 21 (p9b2_all5_a3s12.cutWeight 2) p9b2_all5_a3s12_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p9b2_all5_a3s12_pointLimit_eq : p9b2_all5_a3s12.pointLimit = 427800590106 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p9b2_all5_a3s12.cutWeight 2) (fun _ => p9b2_all5_a3s12.initialMass) p9b2_all5_a3s12_pointTab p9b2_all5_a3s12_pointRun]
  decide +kernel

private def p9b2_all5_a3s12_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1100240280000, 99129599072, 26405766720, 203275200],
  ![1100240280000, 99129599072, 26405766720, 300642480],
  ![1100240280000, 99129599072, 26405766720, 476079264],
  ![1100240280000, 99129599072, 26405766720, 695447514],
  ![1100240280000, 99129599072, 26405766720, 968448377],
  ![1100240280000, 151549502336, 26405766720, 1670580480],
  ![1100240280000, 151549502336, 26405766720, 1670580480],
  ![1100240280000, 171691841885, 30901602896, 1746066160],
  ![1100240280000, 171691841885, 30901602896, 2224290256],
  ![1100240280000, 171691841885, 30901602896, 2508347248],
  ![2382365935311, 356214531517, 59565218208, 3624984736],
  ![2382365935311, 356214531517, 59565218208, 3707789152],
  ![3166209293587, 414666336285, 59565218208, 3824730720],
  ![6454939248898, 556755807883, 65891929527, 3824730720],
  ![6454939248898, 556755807883, 65891929527, 4683094641],
  ![6454939248898, 720115767160, 142854043648, 6002908736],
  ![6454939248898, 738976392300, 148044610332, 6002908736],
  ![6454939248898, 738976392300, 148044610332, 6002908736],
  ![11070084508560, 1319480392260, 311213987712, 6068336928],
  ![12368656388160, 1342530521730, 322604271018, 6068336928],
  ![106488591121800, 1647507095320, 322604271018, 6068336928]
]
private def p9b2_all5_a3s12_chTab (i : ℕ) : Mass := p9b2_all5_a3s12_chTabList.getD i (fun _ => 0)
private theorem p9b2_all5_a3s12_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p9b2_all5_a3s12.chargedWeight i k = p9b2_all5_a3s12_chTab i k :=
  running_eq_table 21 p9b2_all5_a3s12.chargedWeight p9b2_all5_a3s12_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p9b2_all5_a3s12_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157658, 733983, [(157658, 99129599072), (97700, 0), (47369, 0), (37401, 0), (25597, 0), (14897, 52419903264), (14897, 0), (14897, 20142339549), (10990, 0), (10338, 0), (6510, 184522689632), (6510, 0), (5908, 58451804768), (5908, 142089471598), (5908, 0), (4144, 163359959277), (4144, 18860625140), (4144, 0), (4106, 580503999960), (4106, 23050129470), ((32554741 / 8410 : ℚ), 304976573590)], [(733983, 26405766720), (576240, 0), (475838, 0), (297995, 0), (227040, 0), (130339, 0), (130339, 0), (129079, 4495836176), (107243, 0), (105438, 0), (65957, 28663615312), (65957, 0), (54321, 0), (54321, 6326711319), (54321, 0), (40847, 76962114121), (40847, 5190566684), (40847, 0), (38888, 163169377380), (38888, 11390283306), ((154446424 / 4225 : ℚ), 0)]⟩
private def p9b2_all5_a3s12_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p9b2_all5_a3s12_rest : List Research6970.ExactRank.Vertex := [
  ⟨157743, (12304059964057849681 / 404918467559424 : ℚ), 99129599072⟩,
  ⟨258145, (52958683943959138129 / 404918467559424 : ℚ), 99129599072⟩,
  ⟨435988, 151148, (115337381219539941169 / 520222005 : ℚ)⟩,
  ⟨506943, 151148, (144068371085218871089 / 520222005 : ℚ)⟩,
  ⟨603644, 151148, (183224391816682731313 / 520222005 : ℚ)⟩,
  ⟨604904, 151148, (183734589085807605553 / 520222005 : ℚ)⟩,
  ⟨626740, 151750, (192332627825964414769 / 520222005 : ℚ)⟩,
  ⟨628545, 151750, (193063505659909175089 / 520222005 : ℚ)⟩,
  ⟨668026, 151750, (209050091677622794033 / 520222005 : ℚ)⟩,
  ⟨679662, 151750, (213761722966144251697 / 520222005 : ℚ)⟩,
  ⟨693136, 151750, (219217594398039930673 / 520222005 : ℚ)⟩,
  ⟨695095, 151750, (220010829675988842289 / 520222005 : ℚ)⟩,
  ⟨(2946631751 / 4225 : ℚ), 151750, (71810490702168829579573 / 169072151625 : ℚ)⟩,
  ⟨733983, 151750, (235757299042439722801 / 520222005 : ℚ)⟩
]
private theorem p9b2_all5_a3s12_pointwise : p9b2_all5_a3s12.Pointwise :=
  pointwise_of_checked p9b2_all5_a3s12 p9b2_all5_a3s12_chTab p9b2_all5_a3s12_chRun p9b2_all5_a3s12_frame p9b2_all5_a3s12_v0 p9b2_all5_a3s12_rest 93448026581111692
    (by decide +kernel) (by decide +kernel) (by rw [p9b2_all5_a3s12_seedLimit_eq]; decide +kernel)

private theorem p9b2_all5_a3s12_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p9b2_all5_a3s12.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p9b2_all5_a3s12.movingShape j) (WideData.reserve j) true k) ≤
      p9b2_all5_a3s12.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))

private theorem p9b2_all5_a3s12_rate_spec (i : Fin 21) :
    Band.near.RateOK (p9b2_all5_a3s12.degreeRate i.val) (p9b2_all5_a3s12.heightRate i.val) ∧
    min p9b2_all5_a3s12.seedLimit (P1_7_4.dotQ (p9b2_all5_a3s12.cutWeight 0 i.val) (p9b2_all5_a3s12.history i.val)) ≤ p9b2_all5_a3s12.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p9b2_all5_a3s12.degreeRate i.val : ℚ) ∧
      min p9b2_all5_a3s12.seedLimit (P1_7_4.dotQ (p9b2_all5_a3s12.cutWeight 0 i.val) (p9b2_all5_a3s12.history i.val)) ≤ (p9b2_all5_a3s12.degreeRate i.val : ℚ) := by
    rw [p9b2_all5_a3s12_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 0) (p9b2_all5_a3s12.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 1) (p9b2_all5_a3s12.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 2) (p9b2_all5_a3s12.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 3) (p9b2_all5_a3s12.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 4) (p9b2_all5_a3s12.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 5) (p9b2_all5_a3s12.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 6) (p9b2_all5_a3s12.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 7) (p9b2_all5_a3s12.heightRate 7) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 8) (p9b2_all5_a3s12.heightRate 8) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 9) (p9b2_all5_a3s12.heightRate 9) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 10) (p9b2_all5_a3s12.heightRate 10) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 11) (p9b2_all5_a3s12.heightRate 11) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 12) (p9b2_all5_a3s12.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 13) (p9b2_all5_a3s12.heightRate 13) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 14) (p9b2_all5_a3s12.heightRate 14) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 15) (p9b2_all5_a3s12.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 16) (p9b2_all5_a3s12.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 17) (p9b2_all5_a3s12.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 18) (p9b2_all5_a3s12.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 19) (p9b2_all5_a3s12.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9b2_all5_a3s12.degreeRate 20) (p9b2_all5_a3s12.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p9b2_all5_a3s12_valid : p9b2_all5_a3s12.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p9b2_all5_a3s12_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p9b2_all5_a3s12_seedLimit_eq]; decide +kernel
  rate_spec := p9b2_all5_a3s12_rate_spec
  pointwise := p9b2_all5_a3s12_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p9b2_all5_a3s12_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p9b2_all5_a3s12

section Prof_p9c_all5_a3s15
def p9c_all5_a3s15 : Profile where
  helperShape := ![⟨325, 453, 98, 4100⟩, ⟨384, 532, 120, 4800⟩, ⟨506, 701, 157, 6300⟩, ⟨1200, 1673, 368, 12620⟩, ⟨2387, 3322, 747, 27540⟩]
  historyTable := [
    ![13403, 157058, 730833, 3763517],
    ![8851, 95850, 576240, 2941225],
    ![4232, 46480, 466838, 2263200],
    ![3439, 36686, 292275, 1381100],
    ![2373, 25108, 227040, 1115136],
    ![1372, 14611, 128159, 636273],
    ![1372, 14611, 128159, 636273],
    ![1301, 14611, 126780, 636273],
    ![966, 10836, 107243, 515780],
    ![523, 10255, 105154, 515780],
    ![523, 6396, 64814, 257230],
    ![523, 6396, 64814, 257230],
    ![523, 5805, 53384, 223392],
    ![443, 5805, 53384, 223392],
    ![292, 5805, 53384, 223392],
    ![292, 4060, 40023, 160823],
    ![292, 4060, 40023, 160823],
    ![292, 4060, 40023, 160823],
    ![292, 4042, 38757, 160823],
    ![292, 4042, 38757, 160823],
    ![292, (31869991 / 8410 : ℚ), (126533319 / 3481 : ℚ), (5334957 / 40 : ℚ)]
  ]
  degreeRates := [216742256, 151123800, 125240286, 87510059, 64253932, 73425894, 73425894, 82141015, 65797324, 58679707, 79792215, 77597184, 75967831, 87243577, 62867403, 94847216, 96786722, 96786722, 139334556, 142203927, 200159008]
  heightRates := [1721131, 2547446, 3116104, 4539558, 6258940, 5452229, 5452229, 4853422, 6103606, 6868937, 4998774, 5150325, 5262820, 4552992, 6401015, 4170902, 4089069, 4089069, 2783713, 2720821, 1868043]
  retainedCredit := ![106248404626560, 1648916767532, 318679000407, 6146438304]
  lossCap := 141921324328365931
  prefixCap := 143548127720893158
  degCap := 292
  widCap := 3789

private def p9c_all5_a3s15_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![4800, 412, 120, 0],
  ![4800, 412, 120, 0],
  ![6300, 544, 157, 0],
  ![6300, 544, 157, 0],
  ![6300, 544, 157, 0],
  ![12600, 1088, 314, 0],
  ![12600, 1088, 314, 0],
  ![12620, 1305, 368, 0],
  ![12620, 1305, 368, 0],
  ![12620, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![75720, 7830, 2208, 0],
  ![82620, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p9c_all5_a3s15_seedTab (i : ℕ) : Mass := p9c_all5_a3s15_seedTabList.getD i (fun _ => 0)
private theorem p9c_all5_a3s15_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p9c_all5_a3s15.cutWeight 0) i k = p9c_all5_a3s15_seedTab i k :=
  running_eq_table 21 (p9c_all5_a3s15.cutWeight 0) p9c_all5_a3s15_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p9c_all5_a3s15_seedLimit_eq : p9c_all5_a3s15.seedLimit = 568776510 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p9c_all5_a3s15.cutWeight 0) p9c_all5_a3s15.history p9c_all5_a3s15_seedTab p9c_all5_a3s15_seedRun]
  decide +kernel

private def p9c_all5_a3s15_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 4800, 532],
  ![0, 0, 4800, 532],
  ![0, 0, 6300, 701],
  ![0, 0, 6300, 701],
  ![0, 0, 6300, 701],
  ![0, 0, 12600, 1402],
  ![0, 0, 12600, 1402],
  ![0, 0, 12620, 1673],
  ![0, 0, 12620, 1673],
  ![0, 0, 12620, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 75720, 10038],
  ![0, 0, 82620, 10038],
  ![0, 0, 530820, 10038]
]
private def p9c_all5_a3s15_pointTab (i : ℕ) : Mass := p9c_all5_a3s15_pointTabList.getD i (fun _ => 0)
private theorem p9c_all5_a3s15_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p9c_all5_a3s15.cutWeight 2) i k = p9c_all5_a3s15_pointTab i k :=
  running_eq_table 21 (p9c_all5_a3s15.cutWeight 2) p9c_all5_a3s15_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p9c_all5_a3s15_pointLimit_eq : p9c_all5_a3s15.pointLimit = 425718956706 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p9c_all5_a3s15.cutWeight 2) (fun _ => p9c_all5_a3s15.initialMass) p9c_all5_a3s15_pointTab p9c_all5_a3s15_pointRun]
  decide +kernel

private def p9c_all5_a3s15_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1040362828800, 97559238272, 26009070720, 206535720],
  ![1040362828800, 97559238272, 26009070720, 305693520],
  ![1040362828800, 97559238272, 26009070720, 489228328],
  ![1040362828800, 97559238272, 26009070720, 712710606],
  ![1040362828800, 97559238272, 26009070720, 982653580],
  ![1040362828800, 148585458072, 26009070720, 1711999906],
  ![1040362828800, 148585458072, 26009070720, 1711999906],
  ![1040362828800, 168444210215, 30227893520, 1786059296],
  ![1040362828800, 168444210215, 30227893520, 2246127008],
  ![1040362828800, 168444210215, 30227893520, 2527768816],
  ![2348843432955, 355406591388, 58727070240, 3679097664],
  ![2348843432955, 355406591388, 58727070240, 3790639200],
  ![3126759956129, 414888447290, 58727070240, 3873435520],
  ![6384310477706, 557831059351, 65170952019, 3873435520],
  ![6384310477706, 557831059351, 65170952019, 4781558205],
  ![6384310477706, 705649600480, 139615101952, 6139567744],
  ![6384310477706, 723677538820, 144599362668, 6139567744],
  ![6384310477706, 723677538820, 144599362668, 6139567744],
  ![10550412580320, 1301772321840, 307650699648, 6146438304],
  ![11748888448740, 1323319567095, 318679000407, 6146438304],
  ![106248404626560, 1648916767532, 318679000407, 6146438304]
]
private def p9c_all5_a3s15_chTab (i : ℕ) : Mass := p9c_all5_a3s15_chTabList.getD i (fun _ => 0)
private theorem p9c_all5_a3s15_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p9c_all5_a3s15.chargedWeight i k = p9c_all5_a3s15_chTab i k :=
  running_eq_table 21 p9c_all5_a3s15.chargedWeight p9c_all5_a3s15_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p9c_all5_a3s15_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157058, 730833, [(157058, 97559238272), (95850, 0), (46480, 0), (36686, 0), (25108, 0), (14611, 51026219800), (14611, 0), (14611, 19858752143), (10836, 0), (10255, 0), (6396, 186962381173), (6396, 0), (5805, 59481855902), (5805, 142942612061), (5805, 0), (4060, 147818541129), (4060, 18027938340), (4060, 0), (4042, 578094783020), (4042, 21547245255), ((31869991 / 8410 : ℚ), 325597200437)], [(730833, 26009070720), (576240, 0), (466838, 0), (292275, 0), (227040, 0), (128159, 0), (128159, 0), (126780, 4218822800), (107243, 0), (105154, 0), (64814, 28499176720), (64814, 0), (53384, 0), (53384, 6443881779), (53384, 0), (40023, 74444149933), (40023, 4984260716), (40023, 0), (38757, 163051336980), (38757, 11028300759), ((126533319 / 3481 : ℚ), 0)]⟩
private def p9c_all5_a3s15_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p9c_all5_a3s15_rest : List Research6970.ExactRank.Vertex := [
  ⟨154593, (11845503035195068081 / 404918467559424 : ℚ), 97559238272⟩,
  ⟨263995, (56144393223131172529 / 404918467559424 : ℚ), 97559238272⟩,
  ⟨438558, 150662, (116574812056401540913 / 520222005 : ℚ)⟩,
  ⟨503793, 150662, (142989668287640565553 / 520222005 : ℚ)⟩,
  ⟨602674, 150662, (183028411278383970097 / 520222005 : ℚ)⟩,
  ⟨604053, 150662, (183586793845148415793 / 520222005 : ℚ)⟩,
  ⟨623590, 151253, (191258379131529262897 / 520222005 : ℚ)⟩,
  ⟨625679, 151253, (192104253810260899633 / 520222005 : ℚ)⟩,
  ⟨666019, 151253, (208438664791608063793 / 520222005 : ℚ)⟩,
  ⟨677449, 151253, (213066882875812280113 / 520222005 : ℚ)⟩,
  ⟨690810, 151253, (218476998520873744177 / 520222005 : ℚ)⟩,
  ⟨692076, 151253, (218989625300803974961 / 520222005 : ℚ)⟩,
  ⟨(2417496354 / 3481 : ℚ), 151253, (765696020636716162955593 / 1810892799405 : ℚ)⟩,
  ⟨730833, 151253, (234683050348004570929 / 520222005 : ℚ)⟩
]
private theorem p9c_all5_a3s15_pointwise : p9c_all5_a3s15.Pointwise :=
  pointwise_of_checked p9c_all5_a3s15 p9c_all5_a3s15_chTab p9c_all5_a3s15_chRun p9c_all5_a3s15_frame p9c_all5_a3s15_v0 p9c_all5_a3s15_rest 92529288180803046
    (by decide +kernel) (by decide +kernel) (by rw [p9c_all5_a3s15_seedLimit_eq]; decide +kernel)

private theorem p9c_all5_a3s15_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p9c_all5_a3s15.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p9c_all5_a3s15.movingShape j) (WideData.reserve j) true k) ≤
      p9c_all5_a3s15.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))

private theorem p9c_all5_a3s15_rate_spec (i : Fin 21) :
    Band.near.RateOK (p9c_all5_a3s15.degreeRate i.val) (p9c_all5_a3s15.heightRate i.val) ∧
    min p9c_all5_a3s15.seedLimit (P1_7_4.dotQ (p9c_all5_a3s15.cutWeight 0 i.val) (p9c_all5_a3s15.history i.val)) ≤ p9c_all5_a3s15.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p9c_all5_a3s15.degreeRate i.val : ℚ) ∧
      min p9c_all5_a3s15.seedLimit (P1_7_4.dotQ (p9c_all5_a3s15.cutWeight 0 i.val) (p9c_all5_a3s15.history i.val)) ≤ (p9c_all5_a3s15.degreeRate i.val : ℚ) := by
    rw [p9c_all5_a3s15_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 0) (p9c_all5_a3s15.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 1) (p9c_all5_a3s15.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 2) (p9c_all5_a3s15.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 3) (p9c_all5_a3s15.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 4) (p9c_all5_a3s15.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 5) (p9c_all5_a3s15.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 6) (p9c_all5_a3s15.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 7) (p9c_all5_a3s15.heightRate 7) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 8) (p9c_all5_a3s15.heightRate 8) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 9) (p9c_all5_a3s15.heightRate 9) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 10) (p9c_all5_a3s15.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 11) (p9c_all5_a3s15.heightRate 11) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 12) (p9c_all5_a3s15.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 13) (p9c_all5_a3s15.heightRate 13) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 14) (p9c_all5_a3s15.heightRate 14) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 15) (p9c_all5_a3s15.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 16) (p9c_all5_a3s15.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 17) (p9c_all5_a3s15.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 18) (p9c_all5_a3s15.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 19) (p9c_all5_a3s15.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9c_all5_a3s15.degreeRate 20) (p9c_all5_a3s15.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p9c_all5_a3s15_valid : p9c_all5_a3s15.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p9c_all5_a3s15_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p9c_all5_a3s15_seedLimit_eq]; decide +kernel
  rate_spec := p9c_all5_a3s15_rate_spec
  pointwise := p9c_all5_a3s15_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p9c_all5_a3s15_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p9c_all5_a3s15

section Prof_pC_h0H
def pC_h0H : Profile where
  helperShape := ![⟨325, 453, 98, 4280⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![13403, 157778, 734613, 3812477],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 44713, 356493, 2021010],
    ![2373, 30596, 227040, 1216908],
    ![1372, 17828, 155971, 882443],
    ![1372, 17828, 155971, 882443],
    ![1301, 17828, 152595, 882443],
    ![966, 12438, 107243, 668143],
    ![523, 11117, 107243, 668143],
    ![523, 7578, 76670, 325715],
    ![523, 7578, 76670, 325715],
    ![523, 6871, 61159, 275255],
    ![443, 6871, 61159, 275255],
    ![292, 6871, 61159, 275255],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4742, 42830, 199347],
    ![292, 4742, 42830, 199347],
    ![292, (78743477 / 16820 : ℚ), (154446424 / 3721 : ℚ), (2760997158 / 16129 : ℚ)]
  ]
  degreeRates := [248238978, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 74939170, 113931768, 117283458, 117283458, 162344484, 167295696, 207729641]
  heightRates := [1462248, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5333842, 3440521, 3338464, 3338464, 2360942, 2278646, 1795210]
  retainedCredit := ![110267048035620, 1635117513244, 374909654736, 5212959936]
  lossCap := 157710229973163040
  prefixCap := 159345089934019827
  degCap := 292
  widCap := 4681

private def pC_h0H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![34984, 2610, 736, 0],
  ![34984, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![79182, 5220, 1494, 0],
  ![79182, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![118773, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h0H_seedTab (i : ℕ) : Mass := pC_h0H_seedTabList.getD i (fun _ => 0)
private theorem pC_h0H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0H.cutWeight 0) i k = pC_h0H_seedTab i k :=
  running_eq_table 21 (pC_h0H.cutWeight 0) pC_h0H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0H_seedLimit_eq : pC_h0H.seedLimit = 634850319 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h0H.cutWeight 0) pC_h0H.history pC_h0H_seedTab pC_h0H_seedRun]
  decide +kernel

private def pC_h0H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 34984, 3346],
  ![0, 0, 34984, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 118773, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h0H_pointTab (i : ℕ) : Mass := pC_h0H_pointTabList.getD i (fun _ => 0)
private theorem pC_h0H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0H.cutWeight 2) i k = pC_h0H_pointTab i k :=
  running_eq_table 21 (pC_h0H.cutWeight 2) pC_h0H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0H_pointLimit_eq : pC_h0H.pointLimit = 428216916786 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h0H.cutWeight 2) (fun _ => pC_h0H.initialMass) pC_h0H_pointTab pC_h0H_pointRun]
  decide +kernel

private def pC_h0H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1761007309932, 112647646248, 29788677360, 175469760],
  ![1761007309932, 112647646248, 29788677360, 253080480],
  ![1761007309932, 112647646248, 29788677360, 378489477],
  ![1761007309932, 112647646248, 29788677360, 550701207],
  ![1761007309932, 112647646248, 29788677360, 846765213],
  ![1761007309932, 179887463616, 29788677360, 1327933632],
  ![1761007309932, 179887463616, 29788677360, 1327933632],
  ![1787290439264, 200889092156, 37601353856, 1421073584],
  ![1787290439264, 200889092156, 37601353856, 2030735872],
  ![1787290439264, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3984379974],
  ![7971577943424, 835450202288, 167707562496, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![17038378284768, 1518942894504, 358456620672, 5212959936],
  ![19870211701008, 1563000872958, 374909654736, 5212959936],
  ![110267048035620, 1635117513244, 374909654736, 5212959936]
]
private def pC_h0H_chTab (i : ℕ) : Mass := pC_h0H_chTabList.getD i (fun _ => 0)
private theorem pC_h0H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h0H.chargedWeight i k = pC_h0H_chTab i k :=
  running_eq_table 21 pC_h0H.chargedWeight pC_h0H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h0H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157778, 734613, [(157778, 112647646248), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 67239817368), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4974, 286486923910), (4974, 32905862860), (4974, 0), (4742, 650586829356), (4742, 44057978454), ((78743477 / 16820 : ℚ), 72116640286)], [(734613, 29788677360), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 7812676496), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (45881, 96147612852), (45881, 7513923756), (45881, 0), (42830, 183235134420), (42830, 16453034064), ((154446424 / 3721 : ℚ), 0)]⟩
private def pC_h0H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h0H_rest : List Research6970.ExactRank.Vertex := [
  ⟨158373, (789538999005282703 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨164545, (1146561396401963407 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨378120, 139950, (96439836338541623089 / 520222005 : ℚ)⟩,
  ⟨507573, 150200, (144707332427027642161 / 520222005 : ℚ)⟩,
  ⟨578642, 150200, (173484482998008346417 / 520222005 : ℚ)⟩,
  ⟨582018, 150200, (174851487744488961841 / 520222005 : ℚ)⟩,
  ⟨627370, 150200, (193215350085243959089 / 520222005 : ℚ)⟩,
  ⟨657943, 150907, (205308645037373716273 / 520222005 : ℚ)⟩,
  ⟨673454, 150907, (211589335387687941937 / 520222005 : ℚ)⟩,
  ⟨688732, 150907, (217775679735060821809 / 520222005 : ℚ)⟩,
  ⟨691783, 150907, (219011085979584624433 / 520222005 : ℚ)⟩,
  ⟨(2579048549 / 3721 : ℚ), 150907, (816934071893807796647737 / 1935746080605 : ℚ)⟩,
  ⟨734613, 150907, (236353743945154754353 / 520222005 : ℚ)⟩
]
private theorem pC_h0H_pointwise : pC_h0H.Pointwise :=
  pointwise_of_checked pC_h0H pC_h0H_chTab pC_h0H_chRun pC_h0H_frame pC_h0H_v0 pC_h0H_rest 97620771241122391
    (by decide +kernel) (by decide +kernel) (by rw [pC_h0H_seedLimit_eq]; decide +kernel)

private theorem pC_h0H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h0H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h0H.movingShape j) (WideData.reserve j) true k) ≤
      pC_h0H.history (i.val + 1) k := by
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem pC_h0H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h0H.degreeRate i.val) (pC_h0H.heightRate i.val) ∧
    min pC_h0H.seedLimit (P1_7_4.dotQ (pC_h0H.cutWeight 0 i.val) (pC_h0H.history i.val)) ≤ pC_h0H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h0H.degreeRate i.val : ℚ) ∧
      min pC_h0H.seedLimit (P1_7_4.dotQ (pC_h0H.cutWeight 0 i.val) (pC_h0H.history i.val)) ≤ (pC_h0H.degreeRate i.val : ℚ) := by
    rw [pC_h0H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h0H.degreeRate 0) (pC_h0H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 1) (pC_h0H.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 2) (pC_h0H.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 3) (pC_h0H.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 4) (pC_h0H.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 5) (pC_h0H.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 6) (pC_h0H.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 7) (pC_h0H.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 8) (pC_h0H.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 9) (pC_h0H.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 10) (pC_h0H.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 11) (pC_h0H.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 12) (pC_h0H.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 13) (pC_h0H.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 14) (pC_h0H.heightRate 14) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 15) (pC_h0H.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 16) (pC_h0H.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 17) (pC_h0H.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 18) (pC_h0H.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 19) (pC_h0H.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H.degreeRate 20) (pC_h0H.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h0H_valid : pC_h0H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h0H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h0H_seedLimit_eq]; decide +kernel
  rate_spec := pC_h0H_rate_spec
  pointwise := pC_h0H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h0H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h0H

section Prof_pC_h1H
def pC_h1H : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 5040⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 98070, 576240, 2941225],
    ![4232, 47547, 477638, 2376360],
    ![3439, 44713, 356493, 2021010],
    ![2373, 30596, 227040, 1216908],
    ![1372, 17828, 155971, 882443],
    ![1372, 17828, 155971, 882443],
    ![1301, 17828, 152595, 882443],
    ![966, 12438, 107243, 668143],
    ![523, 11117, 107243, 668143],
    ![523, 7578, 76670, 325715],
    ![523, 7578, 76670, 325715],
    ![523, 6871, 61159, 275255],
    ![443, 6871, 61159, 275255],
    ![292, 6871, 61159, 275255],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4742, 42830, 199347],
    ![292, 4742, 42830, 199347],
    ![292, (78743477 / 16820 : ℚ), (154446424 / 3721 : ℚ), (2760997158 / 16129 : ℚ)]
  ]
  degreeRates := [227165448, 154162680, 139869542, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 74939170, 113931768, 117283458, 117283458, 162344484, 167295696, 207729641]
  heightRates := [1635459, 2496935, 2771987, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5333842, 3440521, 3338464, 3338464, 2360942, 2278646, 1795210]
  retainedCredit := ![110267048035620, 1635117513244, 374909654736, 5212959936]
  lossCap := 157321654079470666
  prefixCap := 159025845286674611
  degCap := 292
  widCap := 4681

private def pC_h1H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5040, 412, 120, 0],
  ![5040, 412, 120, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![34984, 2610, 736, 0],
  ![34984, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![79182, 5220, 1494, 0],
  ![79182, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![118773, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h1H_seedTab (i : ℕ) : Mass := pC_h1H_seedTabList.getD i (fun _ => 0)
private theorem pC_h1H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h1H.cutWeight 0) i k = pC_h1H_seedTab i k :=
  running_eq_table 21 (pC_h1H.cutWeight 0) pC_h1H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h1H_seedLimit_eq : pC_h1H.seedLimit = 617844379 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h1H.cutWeight 0) pC_h1H.history pC_h1H_seedTab pC_h1H_seedRun]
  decide +kernel

private def pC_h1H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5040, 532],
  ![0, 0, 5040, 532],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 34984, 3346],
  ![0, 0, 34984, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 118773, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h1H_pointTab (i : ℕ) : Mass := pC_h1H_pointTabList.getD i (fun _ => 0)
private theorem pC_h1H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h1H.cutWeight 2) i k = pC_h1H_pointTab i k :=
  running_eq_table 21 (pC_h1H.cutWeight 2) pC_h1H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h1H_pointLimit_eq : pC_h1H.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h1H.cutWeight 2) (fun _ => pC_h1H.initialMass) pC_h1H_pointTab pC_h1H_pointRun]
  decide +kernel

private def pC_h1H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1144913857920, 101834877936, 27259853760, 196255080],
  ![1144913857920, 101834877936, 27259853760, 299632200],
  ![1289457307698, 101834877936, 27259853760, 435201959],
  ![1289457307698, 101834877936, 27259853760, 550701207],
  ![1289457307698, 101834877936, 27259853760, 846765213],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1787290439264, 200889092156, 37601353856, 1421073584],
  ![1787290439264, 200889092156, 37601353856, 2030735872],
  ![1787290439264, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3984379974],
  ![7971577943424, 835450202288, 167707562496, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![17038378284768, 1518942894504, 358456620672, 5212959936],
  ![19870211701008, 1563000872958, 374909654736, 5212959936],
  ![110267048035620, 1635117513244, 374909654736, 5212959936]
]
private def pC_h1H_chTab (i : ℕ) : Mass := pC_h1H_chTabList.getD i (fun _ => 0)
private theorem pC_h1H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h1H.chargedWeight i k = pC_h1H_chTab i k :=
  running_eq_table 21 pC_h1H.chargedWeight pC_h1H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h1H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 101834877936), (98070, 0), (47547, 0), (44713, 0), (30596, 0), (17828, 78052585680), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4974, 286486923910), (4974, 32905862860), (4974, 0), (4742, 650586829356), (4742, 44057978454), ((78743477 / 16820 : ℚ), 72116640286)], [(767142, 27259853760), (576240, 0), (477638, 0), (356493, 0), (227040, 0), (155971, 2152116156), (155971, 0), (152595, 8189383940), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (45881, 96147612852), (45881, 7513923756), (45881, 0), (42830, 183235134420), (42830, 16453034064), ((154446424 / 3721 : ℚ), 0)]⟩
private def pC_h1H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h1H_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (24323405835146587777 / 404918467559424 : ℚ), 101834877936⟩,
  ⟨289504, 146146, (58048706592297514801 / 520222005 : ℚ)⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨721261, 157103, (228438397741303134001 / 520222005 : ℚ)⟩,
  ⟨724312, 157103, (45934760797165387325 / 104044401 : ℚ)⟩,
  ⟨(2700088958 / 3721 : ℚ), 157103, (856610045595035440314169 / 1935746080605 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem pC_h1H_pointwise : pC_h1H.Pointwise :=
  pointwise_of_checked pC_h1H pC_h1H_chTab pC_h1H_chRun pC_h1H_frame pC_h1H_v0 pC_h1H_rest 104177393923748610
    (by decide +kernel) (by decide +kernel) (by rw [pC_h1H_seedLimit_eq]; decide +kernel)

private theorem pC_h1H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h1H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h1H.movingShape j) (WideData.reserve j) true k) ≤
      pC_h1H.history (i.val + 1) k := by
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem pC_h1H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h1H.degreeRate i.val) (pC_h1H.heightRate i.val) ∧
    min pC_h1H.seedLimit (P1_7_4.dotQ (pC_h1H.cutWeight 0 i.val) (pC_h1H.history i.val)) ≤ pC_h1H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h1H.degreeRate i.val : ℚ) ∧
      min pC_h1H.seedLimit (P1_7_4.dotQ (pC_h1H.cutWeight 0 i.val) (pC_h1H.history i.val)) ≤ (pC_h1H.degreeRate i.val : ℚ) := by
    rw [pC_h1H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h1H.degreeRate 0) (pC_h1H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 1) (pC_h1H.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 2) (pC_h1H.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 3) (pC_h1H.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 4) (pC_h1H.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 5) (pC_h1H.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 6) (pC_h1H.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 7) (pC_h1H.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 8) (pC_h1H.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 9) (pC_h1H.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 10) (pC_h1H.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 11) (pC_h1H.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 12) (pC_h1H.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 13) (pC_h1H.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 14) (pC_h1H.heightRate 14) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 15) (pC_h1H.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 16) (pC_h1H.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 17) (pC_h1H.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 18) (pC_h1H.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 19) (pC_h1H.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h1H.degreeRate 20) (pC_h1H.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h1H_valid : pC_h1H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h1H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h1H_seedLimit_eq]; decide +kernel
  rate_spec := pC_h1H_rate_spec
  pointwise := pC_h1H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h1H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h1H

section Prof_pC_h4H
def pC_h4H : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 28840⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 44713, 356493, 2021010],
    ![2373, 30596, 227040, 1216908],
    ![1372, 17828, 155971, 882443],
    ![1372, 17828, 155971, 882443],
    ![1301, 17828, 152595, 882443],
    ![966, 12438, 107243, 668143],
    ![523, 11117, 107243, 668143],
    ![523, 7578, 76670, 325715],
    ![523, 7578, 76670, 325715],
    ![523, 6871, 61159, 275255],
    ![443, 6871, 61159, 275255],
    ![292, 6871, 61159, 275255],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4118, 39000, 162996],
    ![292, 4118, 39000, 162996],
    ![292, (32679241 / 8410 : ℚ), (519089076 / 14161 : ℚ), (2011243920 / 14641 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 71799878, 102486748, 99509434, 99509434, 149001924, 144474390, 200750896]
  heightRates := [1421676, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5581423, 3848569, 3974190, 3974190, 2582714, 2671056, 1860907]
  retainedCredit := ![106562590614720, 1647072596204, 328996248192, 5985836496]
  lossCap := 160325750763461552
  prefixCap := 162029941970665497
  degCap := 292
  widCap := 3885

private def pC_h4H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![34984, 2610, 736, 0],
  ![34984, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![104952, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h4H_seedTab (i : ℕ) : Mass := pC_h4H_seedTabList.getD i (fun _ => 0)
private theorem pC_h4H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h4H.cutWeight 0) i k = pC_h4H_seedTab i k :=
  running_eq_table 21 (pC_h4H.cutWeight 0) pC_h4H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h4H_seedLimit_eq : pC_h4H.seedLimit = 631040656 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h4H.cutWeight 0) pC_h4H.history pC_h4H_seedTab pC_h4H_seedRun]
  decide +kernel

private def pC_h4H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 34984, 3346],
  ![0, 0, 34984, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 104952, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h4H_pointTab (i : ℕ) : Mass := pC_h4H_pointTabList.getD i (fun _ => 0)
private theorem pC_h4H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h4H.cutWeight 2) i k = pC_h4H_pointTab i k :=
  running_eq_table 21 (pC_h4H.cutWeight 2) pC_h4H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h4H_pointLimit_eq : pC_h4H.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h4H.cutWeight 2) (fun _ => pC_h4H.initialMass) pC_h4H_pointTab pC_h4H_pointRun]
  decide +kernel

private def pC_h4H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![1806807819740, 115019796064, 30563425200, 378489477],
  ![1806807819740, 115019796064, 30563425200, 550701207],
  ![1806807819740, 115019796064, 30563425200, 846765213],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 200889092156, 37601353856, 1421073584],
  ![1806807819740, 200889092156, 37601353856, 2030735872],
  ![1806807819740, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 4169322981],
  ![7170792784064, 804257500352, 150860493056, 5665093568],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5985836496],
  ![106562590614720, 1647072596204, 328996248192, 5985836496]
]
private def pC_h4H_chTab (i : ℕ) : Mass := pC_h4H_chTabList.getD i (fun _ => 0)
private theorem pC_h4H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h4H.chargedWeight i k = pC_h4H_chTab i k :=
  running_eq_table 21 pC_h4H.chargedWeight pC_h4H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h4H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 64867667552), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4159, 255294221974), (4159, 0), (4159, 0), (4118, 633488564296), (4118, 0), ((32679241 / 8410 : ℚ), 209326531556)], [(767142, 30563425200), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 7037928656), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (40996, 79300543412), (40996, 0), (40996, 0), (39000, 178135755136), (39000, 0), ((519089076 / 14161 : ℚ), 0)]⟩
private def pC_h4H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h4H_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨726146, 157103, (230416424455330920241 / 520222005 : ℚ)⟩,
  ⟨728142, 157103, (46244928343315906109 / 104044401 : ℚ)⟩,
  ⟨(10344408786 / 14161 : ℚ), 157103, (469687337787568068584503 / 1052409116115 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem pC_h4H_pointwise : pC_h4H.Pointwise :=
  pointwise_of_checked pC_h4H pC_h4H_chTab pC_h4H_chRun pC_h4H_frame pC_h4H_v0 pC_h4H_rest 100578328438564711
    (by decide +kernel) (by decide +kernel) (by rw [pC_h4H_seedLimit_eq]; decide +kernel)

private theorem pC_h4H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h4H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h4H.movingShape j) (WideData.reserve j) true k) ≤
      pC_h4H.history (i.val + 1) k := by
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))

private theorem pC_h4H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h4H.degreeRate i.val) (pC_h4H.heightRate i.val) ∧
    min pC_h4H.seedLimit (P1_7_4.dotQ (pC_h4H.cutWeight 0 i.val) (pC_h4H.history i.val)) ≤ pC_h4H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h4H.degreeRate i.val : ℚ) ∧
      min pC_h4H.seedLimit (P1_7_4.dotQ (pC_h4H.cutWeight 0 i.val) (pC_h4H.history i.val)) ≤ (pC_h4H.degreeRate i.val : ℚ) := by
    rw [pC_h4H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h4H.degreeRate 0) (pC_h4H.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 1) (pC_h4H.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 2) (pC_h4H.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 3) (pC_h4H.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 4) (pC_h4H.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 5) (pC_h4H.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 6) (pC_h4H.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 7) (pC_h4H.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 8) (pC_h4H.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 9) (pC_h4H.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 10) (pC_h4H.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 11) (pC_h4H.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 12) (pC_h4H.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 13) (pC_h4H.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 14) (pC_h4H.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 15) (pC_h4H.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 16) (pC_h4H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 17) (pC_h4H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 18) (pC_h4H.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 19) (pC_h4H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h4H.degreeRate 20) (pC_h4H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h4H_valid : pC_h4H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h4H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h4H_seedLimit_eq]; decide +kernel
  rate_spec := pC_h4H_rate_spec
  pointwise := pC_h4H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h4H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h4H

section Prof_pC_h01H
def pC_h01H : Profile where
  helperShape := ![⟨325, 453, 98, 4280⟩, ⟨384, 532, 120, 5040⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![13403, 157778, 734613, 3812477],
    ![8851, 98070, 576240, 2941225],
    ![4232, 47547, 477638, 2376360],
    ![3439, 44713, 356493, 2021010],
    ![2373, 30596, 227040, 1216908],
    ![1372, 17828, 155971, 882443],
    ![1372, 17828, 155971, 882443],
    ![1301, 17828, 152595, 882443],
    ![966, 12438, 107243, 668143],
    ![523, 11117, 107243, 668143],
    ![523, 7578, 76670, 325715],
    ![523, 7578, 76670, 325715],
    ![523, 6871, 61159, 275255],
    ![443, 6871, 61159, 275255],
    ![292, 6871, 61159, 275255],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4742, 42830, 199347],
    ![292, 4742, 42830, 199347],
    ![292, (78743477 / 16820 : ℚ), (154446424 / 3721 : ℚ), (2760997158 / 16129 : ℚ)]
  ]
  degreeRates := [220709216, 154162680, 139869542, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 74939170, 113931768, 117283458, 117283458, 162344484, 167295696, 207729641]
  heightRates := [1688525, 2496935, 2771987, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5333842, 3440521, 3338464, 3338464, 2360942, 2278646, 1795210]
  retainedCredit := ![110267048035620, 1635117513244, 374909654736, 5212959936]
  lossCap := 150389472770570935
  prefixCap := 152024332731427722
  degCap := 292
  widCap := 4681

private def pC_h01H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5040, 412, 120, 0],
  ![5040, 412, 120, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![34984, 2610, 736, 0],
  ![34984, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![79182, 5220, 1494, 0],
  ![79182, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![118773, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h01H_seedTab (i : ℕ) : Mass := pC_h01H_seedTabList.getD i (fun _ => 0)
private theorem pC_h01H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h01H.cutWeight 0) i k = pC_h01H_seedTab i k :=
  running_eq_table 21 (pC_h01H.cutWeight 0) pC_h01H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h01H_seedLimit_eq : pC_h01H.seedLimit = 611388147 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h01H.cutWeight 0) pC_h01H.history pC_h01H_seedTab pC_h01H_seedRun]
  decide +kernel

private def pC_h01H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5040, 532],
  ![0, 0, 5040, 532],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 34984, 3346],
  ![0, 0, 34984, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 118773, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h01H_pointTab (i : ℕ) : Mass := pC_h01H_pointTabList.getD i (fun _ => 0)
private theorem pC_h01H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h01H.cutWeight 2) i k = pC_h01H_pointTab i k :=
  running_eq_table 21 (pC_h01H.cutWeight 2) pC_h01H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h01H_pointLimit_eq : pC_h01H.pointLimit = 428216916786 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h01H.cutWeight 2) (fun _ => pC_h01H.initialMass) pC_h01H_pointTab pC_h01H_pointRun]
  decide +kernel

private def pC_h01H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1112374448640, 99442362992, 26485105920, 202623000],
  ![1112374448640, 99442362992, 26485105920, 299632200],
  ![1289457307698, 101643979001, 26485105920, 435201959],
  ![1289457307698, 101643979001, 26485105920, 550701207],
  ![1289457307698, 101643979001, 26485105920, 846765213],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1787290439264, 200889092156, 37601353856, 1421073584],
  ![1787290439264, 200889092156, 37601353856, 2030735872],
  ![1787290439264, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3984379974],
  ![7971577943424, 835450202288, 167707562496, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![17038378284768, 1518942894504, 358456620672, 5212959936],
  ![19870211701008, 1563000872958, 374909654736, 5212959936],
  ![110267048035620, 1635117513244, 374909654736, 5212959936]
]
private def pC_h01H_chTab (i : ℕ) : Mass := pC_h01H_chTabList.getD i (fun _ => 0)
private theorem pC_h01H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h01H.chargedWeight i k = pC_h01H_chTab i k :=
  running_eq_table 21 pC_h01H.chargedWeight pC_h01H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h01H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157778, 734613, [(157778, 99442362992), (98070, 0), (47547, 2201616009), (44713, 0), (30596, 0), (17828, 78243484615), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4974, 286486923910), (4974, 32905862860), (4974, 0), (4742, 650586829356), (4742, 44057978454), ((78743477 / 16820 : ℚ), 72116640286)], [(734613, 26485105920), (576240, 0), (477638, 0), (356493, 0), (227040, 0), (155971, 2926863996), (155971, 0), (152595, 8189383940), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (45881, 96147612852), (45881, 7513923756), (45881, 0), (42830, 183235134420), (42830, 16453034064), ((154446424 / 3721 : ℚ), 0)]⟩
private def pC_h01H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h01H_rest : List Research6970.ExactRank.Vertex := [
  ⟨158373, (12396451925066227201 / 404918467559424 : ℚ), 99442362992⟩,
  ⟨256975, (12794223392229618601 / 101229616889856 : ℚ), 101643979001⟩,
  ⟨378120, 139950, (96439836338541623089 / 520222005 : ℚ)⟩,
  ⟨507573, 150200, (144707332427027642161 / 520222005 : ℚ)⟩,
  ⟨578642, 150200, (173484482998008346417 / 520222005 : ℚ)⟩,
  ⟨582018, 150200, (174851487744488961841 / 520222005 : ℚ)⟩,
  ⟨627370, 150200, (193215350085243959089 / 520222005 : ℚ)⟩,
  ⟨657943, 150907, (205308645037373716273 / 520222005 : ℚ)⟩,
  ⟨673454, 150907, (211589335387687941937 / 520222005 : ℚ)⟩,
  ⟨688732, 150907, (217775679735060821809 / 520222005 : ℚ)⟩,
  ⟨691783, 150907, (219011085979584624433 / 520222005 : ℚ)⟩,
  ⟨(2579048549 / 3721 : ℚ), 150907, (816934071893807796647737 / 1935746080605 : ℚ)⟩,
  ⟨734613, 150907, (236353743945154754353 / 520222005 : ℚ)⟩
]
private theorem pC_h01H_pointwise : pC_h01H.Pointwise :=
  pointwise_of_checked pC_h01H pC_h01H_chTab pC_h01H_chRun pC_h01H_frame pC_h01H_v0 pC_h01H_rest 97620771241122391
    (by decide +kernel) (by decide +kernel) (by rw [pC_h01H_seedLimit_eq]; decide +kernel)

private theorem pC_h01H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h01H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h01H.movingShape j) (WideData.reserve j) true k) ≤
      pC_h01H.history (i.val + 1) k := by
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem pC_h01H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h01H.degreeRate i.val) (pC_h01H.heightRate i.val) ∧
    min pC_h01H.seedLimit (P1_7_4.dotQ (pC_h01H.cutWeight 0 i.val) (pC_h01H.history i.val)) ≤ pC_h01H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h01H.degreeRate i.val : ℚ) ∧
      min pC_h01H.seedLimit (P1_7_4.dotQ (pC_h01H.cutWeight 0 i.val) (pC_h01H.history i.val)) ≤ (pC_h01H.degreeRate i.val : ℚ) := by
    rw [pC_h01H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h01H.degreeRate 0) (pC_h01H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 1) (pC_h01H.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 2) (pC_h01H.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 3) (pC_h01H.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 4) (pC_h01H.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 5) (pC_h01H.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 6) (pC_h01H.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 7) (pC_h01H.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 8) (pC_h01H.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 9) (pC_h01H.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 10) (pC_h01H.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 11) (pC_h01H.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 12) (pC_h01H.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 13) (pC_h01H.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 14) (pC_h01H.heightRate 14) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 15) (pC_h01H.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 16) (pC_h01H.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 17) (pC_h01H.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 18) (pC_h01H.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 19) (pC_h01H.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h01H.degreeRate 20) (pC_h01H.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h01H_valid : pC_h01H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h01H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h01H_seedLimit_eq]; decide +kernel
  rate_spec := pC_h01H_rate_spec
  pointwise := pC_h01H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h01H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h01H

section Prof_pC_h04H
def pC_h04H : Profile where
  helperShape := ![⟨325, 453, 98, 4280⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 28840⟩]
  historyTable := [
    ![13403, 157778, 734613, 3812477],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 44713, 356493, 2021010],
    ![2373, 30596, 227040, 1216908],
    ![1372, 17828, 155971, 882443],
    ![1372, 17828, 155971, 882443],
    ![1301, 17828, 152595, 882443],
    ![966, 12438, 107243, 668143],
    ![523, 11117, 107243, 668143],
    ![523, 7578, 76670, 325715],
    ![523, 7578, 76670, 325715],
    ![523, 6871, 61159, 275255],
    ![443, 6871, 61159, 275255],
    ![292, 6871, 61159, 275255],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4118, 39000, 162996],
    ![292, 4118, 39000, 162996],
    ![292, (32679241 / 8410 : ℚ), (519089076 / 14161 : ℚ), (2011243920 / 14641 : ℚ)]
  ]
  degreeRates := [248238978, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 71799878, 102486748, 99509434, 99509434, 149001924, 144474390, 200750896]
  heightRates := [1462248, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5581423, 3848569, 3974190, 3974190, 2582714, 2671056, 1860907]
  retainedCredit := ![106562590614720, 1647072596204, 328996248192, 5985836496]
  lossCap := 153107980896583650
  prefixCap := 154742840857440437
  degCap := 292
  widCap := 3885

private def pC_h04H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![34984, 2610, 736, 0],
  ![34984, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![104952, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h04H_seedTab (i : ℕ) : Mass := pC_h04H_seedTabList.getD i (fun _ => 0)
private theorem pC_h04H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h04H.cutWeight 0) i k = pC_h04H_seedTab i k :=
  running_eq_table 21 (pC_h04H.cutWeight 0) pC_h04H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h04H_seedLimit_eq : pC_h04H.seedLimit = 624584424 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h04H.cutWeight 0) pC_h04H.history pC_h04H_seedTab pC_h04H_seedRun]
  decide +kernel

private def pC_h04H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 34984, 3346],
  ![0, 0, 34984, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 104952, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h04H_pointTab (i : ℕ) : Mass := pC_h04H_pointTabList.getD i (fun _ => 0)
private theorem pC_h04H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h04H.cutWeight 2) i k = pC_h04H_pointTab i k :=
  running_eq_table 21 (pC_h04H.cutWeight 2) pC_h04H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h04H_pointLimit_eq : pC_h04H.pointLimit = 428216916786 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h04H.cutWeight 2) (fun _ => pC_h04H.initialMass) pC_h04H_pointTab pC_h04H_pointRun]
  decide +kernel

private def pC_h04H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1761007309932, 112647646248, 29788677360, 175469760],
  ![1761007309932, 112647646248, 29788677360, 253080480],
  ![1761007309932, 112647646248, 29788677360, 378489477],
  ![1761007309932, 112647646248, 29788677360, 550701207],
  ![1761007309932, 112647646248, 29788677360, 846765213],
  ![1761007309932, 179887463616, 29788677360, 1327933632],
  ![1761007309932, 179887463616, 29788677360, 1327933632],
  ![1787290439264, 200889092156, 37601353856, 1421073584],
  ![1787290439264, 200889092156, 37601353856, 2030735872],
  ![1787290439264, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 4169322981],
  ![7170792784064, 804257500352, 150860493056, 5665093568],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5985836496],
  ![106562590614720, 1647072596204, 328996248192, 5985836496]
]
private def pC_h04H_chTab (i : ℕ) : Mass := pC_h04H_chTabList.getD i (fun _ => 0)
private theorem pC_h04H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h04H.chargedWeight i k = pC_h04H_chTab i k :=
  running_eq_table 21 pC_h04H.chargedWeight pC_h04H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h04H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157778, 734613, [(157778, 112647646248), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 67239817368), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4159, 255294221974), (4159, 0), (4159, 0), (4118, 633488564296), (4118, 0), ((32679241 / 8410 : ℚ), 209326531556)], [(734613, 29788677360), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 7812676496), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (40996, 79300543412), (40996, 0), (40996, 0), (39000, 178135755136), (39000, 0), ((519089076 / 14161 : ℚ), 0)]⟩
private def pC_h04H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h04H_rest : List Research6970.ExactRank.Vertex := [
  ⟨158373, (789538999005282703 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨164545, (1146561396401963407 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨378120, 139950, (96439836338541623089 / 520222005 : ℚ)⟩,
  ⟨507573, 150200, (144707332427027642161 / 520222005 : ℚ)⟩,
  ⟨578642, 150200, (173484482998008346417 / 520222005 : ℚ)⟩,
  ⟨582018, 150200, (174851487744488961841 / 520222005 : ℚ)⟩,
  ⟨627370, 150200, (193215350085243959089 / 520222005 : ℚ)⟩,
  ⟨657943, 150907, (205308645037373716273 / 520222005 : ℚ)⟩,
  ⟨673454, 150907, (211589335387687941937 / 520222005 : ℚ)⟩,
  ⟨693617, 150907, (219753706449088608049 / 520222005 : ℚ)⟩,
  ⟨695613, 150907, (220561923710337218353 / 520222005 : ℚ)⟩,
  ⟨(9883765617 / 14161 : ℚ), 150907, (448116659260939871020087 / 1052409116115 : ℚ)⟩,
  ⟨734613, 150907, (236353743945154754353 / 520222005 : ℚ)⟩
]
private theorem pC_h04H_pointwise : pC_h04H.Pointwise :=
  pointwise_of_checked pC_h04H pC_h04H_chTab pC_h04H_chRun pC_h04H_frame pC_h04H_v0 pC_h04H_rest 93998146547113785
    (by decide +kernel) (by decide +kernel) (by rw [pC_h04H_seedLimit_eq]; decide +kernel)

private theorem pC_h04H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h04H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h04H.movingShape j) (WideData.reserve j) true k) ≤
      pC_h04H.history (i.val + 1) k := by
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))

private theorem pC_h04H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h04H.degreeRate i.val) (pC_h04H.heightRate i.val) ∧
    min pC_h04H.seedLimit (P1_7_4.dotQ (pC_h04H.cutWeight 0 i.val) (pC_h04H.history i.val)) ≤ pC_h04H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h04H.degreeRate i.val : ℚ) ∧
      min pC_h04H.seedLimit (P1_7_4.dotQ (pC_h04H.cutWeight 0 i.val) (pC_h04H.history i.val)) ≤ (pC_h04H.degreeRate i.val : ℚ) := by
    rw [pC_h04H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h04H.degreeRate 0) (pC_h04H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 1) (pC_h04H.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 2) (pC_h04H.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 3) (pC_h04H.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 4) (pC_h04H.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 5) (pC_h04H.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 6) (pC_h04H.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 7) (pC_h04H.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 8) (pC_h04H.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 9) (pC_h04H.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 10) (pC_h04H.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 11) (pC_h04H.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 12) (pC_h04H.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 13) (pC_h04H.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 14) (pC_h04H.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 15) (pC_h04H.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 16) (pC_h04H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 17) (pC_h04H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 18) (pC_h04H.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 19) (pC_h04H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h04H.degreeRate 20) (pC_h04H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h04H_valid : pC_h04H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h04H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h04H_seedLimit_eq]; decide +kernel
  rate_spec := pC_h04H_rate_spec
  pointwise := pC_h04H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h04H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h04H

section Prof_pC_h14H
def pC_h14H : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 5040⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 28840⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 98070, 576240, 2941225],
    ![4232, 47547, 477638, 2376360],
    ![3439, 44713, 356493, 2021010],
    ![2373, 30596, 227040, 1216908],
    ![1372, 17828, 155971, 882443],
    ![1372, 17828, 155971, 882443],
    ![1301, 17828, 152595, 882443],
    ![966, 12438, 107243, 668143],
    ![523, 11117, 107243, 668143],
    ![523, 7578, 76670, 325715],
    ![523, 7578, 76670, 325715],
    ![523, 6871, 61159, 275255],
    ![443, 6871, 61159, 275255],
    ![292, 6871, 61159, 275255],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4118, 39000, 162996],
    ![292, 4118, 39000, 162996],
    ![292, (32679241 / 8410 : ℚ), (519089076 / 14161 : ℚ), (2011243920 / 14641 : ℚ)]
  ]
  degreeRates := [227165448, 154162680, 139869542, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 71799878, 102486748, 99509434, 99509434, 149001924, 144474390, 200750896]
  heightRates := [1635459, 2496935, 2771987, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5581423, 3848569, 3974190, 3974190, 2582714, 2671056, 1860907]
  retainedCredit := ![106562590614720, 1647072596204, 328996248192, 5985836496]
  lossCap := 152742964211715983
  prefixCap := 154447155418919928
  degCap := 292
  widCap := 3885

private def pC_h14H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5040, 412, 120, 0],
  ![5040, 412, 120, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![34984, 2610, 736, 0],
  ![34984, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![104952, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h14H_seedTab (i : ℕ) : Mass := pC_h14H_seedTabList.getD i (fun _ => 0)
private theorem pC_h14H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h14H.cutWeight 0) i k = pC_h14H_seedTab i k :=
  running_eq_table 21 (pC_h14H.cutWeight 0) pC_h14H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h14H_seedLimit_eq : pC_h14H.seedLimit = 607578484 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h14H.cutWeight 0) pC_h14H.history pC_h14H_seedTab pC_h14H_seedRun]
  decide +kernel

private def pC_h14H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5040, 532],
  ![0, 0, 5040, 532],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 34984, 3346],
  ![0, 0, 34984, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 104952, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h14H_pointTab (i : ℕ) : Mass := pC_h14H_pointTabList.getD i (fun _ => 0)
private theorem pC_h14H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h14H.cutWeight 2) i k = pC_h14H_pointTab i k :=
  running_eq_table 21 (pC_h14H.cutWeight 2) pC_h14H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h14H_pointLimit_eq : pC_h14H.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h14H.cutWeight 2) (fun _ => pC_h14H.initialMass) pC_h14H_pointTab pC_h14H_pointRun]
  decide +kernel

private def pC_h14H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1144913857920, 101834877936, 27259853760, 196255080],
  ![1144913857920, 101834877936, 27259853760, 299632200],
  ![1289457307698, 101834877936, 27259853760, 435201959],
  ![1289457307698, 101834877936, 27259853760, 550701207],
  ![1289457307698, 101834877936, 27259853760, 846765213],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1787290439264, 200889092156, 37601353856, 1421073584],
  ![1787290439264, 200889092156, 37601353856, 2030735872],
  ![1787290439264, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 4169322981],
  ![7170792784064, 804257500352, 150860493056, 5665093568],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5985836496],
  ![106562590614720, 1647072596204, 328996248192, 5985836496]
]
private def pC_h14H_chTab (i : ℕ) : Mass := pC_h14H_chTabList.getD i (fun _ => 0)
private theorem pC_h14H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h14H.chargedWeight i k = pC_h14H_chTab i k :=
  running_eq_table 21 pC_h14H.chargedWeight pC_h14H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h14H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 101834877936), (98070, 0), (47547, 0), (44713, 0), (30596, 0), (17828, 78052585680), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4159, 255294221974), (4159, 0), (4159, 0), (4118, 633488564296), (4118, 0), ((32679241 / 8410 : ℚ), 209326531556)], [(767142, 27259853760), (576240, 0), (477638, 0), (356493, 0), (227040, 0), (155971, 2152116156), (155971, 0), (152595, 8189383940), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (40996, 79300543412), (40996, 0), (40996, 0), (39000, 178135755136), (39000, 0), ((519089076 / 14161 : ℚ), 0)]⟩
private def pC_h14H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h14H_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (24323405835146587777 / 404918467559424 : ℚ), 101834877936⟩,
  ⟨289504, 146146, (58048706592297514801 / 520222005 : ℚ)⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨726146, 157103, (230416424455330920241 / 520222005 : ℚ)⟩,
  ⟨728142, 157103, (46244928343315906109 / 104044401 : ℚ)⟩,
  ⟨(10344408786 / 14161 : ℚ), 157103, (469687337787568068584503 / 1052409116115 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem pC_h14H_pointwise : pC_h14H.Pointwise :=
  pointwise_of_checked pC_h14H pC_h14H_chTab pC_h14H_chRun pC_h14H_frame pC_h14H_v0 pC_h14H_rest 100578328438564711
    (by decide +kernel) (by decide +kernel) (by rw [pC_h14H_seedLimit_eq]; decide +kernel)

private theorem pC_h14H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h14H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h14H.movingShape j) (WideData.reserve j) true k) ≤
      pC_h14H.history (i.val + 1) k := by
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))

private theorem pC_h14H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h14H.degreeRate i.val) (pC_h14H.heightRate i.val) ∧
    min pC_h14H.seedLimit (P1_7_4.dotQ (pC_h14H.cutWeight 0 i.val) (pC_h14H.history i.val)) ≤ pC_h14H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h14H.degreeRate i.val : ℚ) ∧
      min pC_h14H.seedLimit (P1_7_4.dotQ (pC_h14H.cutWeight 0 i.val) (pC_h14H.history i.val)) ≤ (pC_h14H.degreeRate i.val : ℚ) := by
    rw [pC_h14H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h14H.degreeRate 0) (pC_h14H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 1) (pC_h14H.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 2) (pC_h14H.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 3) (pC_h14H.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 4) (pC_h14H.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 5) (pC_h14H.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 6) (pC_h14H.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 7) (pC_h14H.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 8) (pC_h14H.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 9) (pC_h14H.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 10) (pC_h14H.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 11) (pC_h14H.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 12) (pC_h14H.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 13) (pC_h14H.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 14) (pC_h14H.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 15) (pC_h14H.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 16) (pC_h14H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 17) (pC_h14H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 18) (pC_h14H.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 19) (pC_h14H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h14H.degreeRate 20) (pC_h14H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h14H_valid : pC_h14H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h14H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h14H_seedLimit_eq]; decide +kernel
  rate_spec := pC_h14H_rate_spec
  pointwise := pC_h14H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h14H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h14H

section Prof_pC_h0234H
def pC_h0234H : Profile where
  helperShape := ![⟨325, 453, 98, 4280⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 6600⟩, ⟨1200, 1673, 368, 13180⟩, ⟨2387, 3322, 747, 28840⟩]
  historyTable := [
    ![13403, 157778, 734613, 3812477],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 37511, 298875, 1446867],
    ![2373, 25672, 227040, 1115136],
    ![1372, 14941, 130724, 636273],
    ![1372, 14941, 130724, 636273],
    ![1301, 14941, 129433, 636273],
    ![966, 11020, 107243, 538667],
    ![523, 10354, 105599, 538667],
    ![523, 6532, 66176, 268644],
    ![523, 6532, 66176, 268644],
    ![523, 5927, 54500, 223392],
    ![443, 5927, 54500, 223392],
    ![292, 5927, 54500, 223392],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4118, 39000, 162996],
    ![292, 4118, 39000, 162996],
    ![292, (32679241 / 8410 : ℚ), (519089076 / 14161 : ℚ), (2011243920 / 14641 : ℚ)]
  ]
  degreeRates := [248238978, 180170634, 148263620, 90026759, 65272648, 75413544, 75413544, 84276529, 66578404, 59265542, 81149607, 79540336, 77107627, 88391379, 64394805, 97450332, 99509434, 99509434, 141447300, 144474390, 200750896]
  heightRates := [1462248, 2109004, 2594986, 4412686, 6154554, 5301090, 5301090, 4726653, 6032844, 6801524, 4912274, 5016164, 5184125, 4495129, 6244505, 4061070, 3974190, 3974190, 2737405, 2671056, 1860907]
  retainedCredit := ![106562590614720, 1647072596204, 323767107990, 6044190240]
  lossCap := 152445608796054142
  prefixCap := 154080468756910929
  degCap := 292
  widCap := 3885

private def pC_h0234H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![13200, 1088, 314, 0],
  ![13200, 1088, 314, 0],
  ![13200, 1305, 368, 0],
  ![13200, 1305, 368, 0],
  ![13200, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![79080, 7830, 2208, 0],
  ![86520, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h0234H_seedTab (i : ℕ) : Mass := pC_h0234H_seedTabList.getD i (fun _ => 0)
private theorem pC_h0234H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0234H.cutWeight 0) i k = pC_h0234H_seedTab i k :=
  running_eq_table 21 (pC_h0234H.cutWeight 0) pC_h0234H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0234H_seedLimit_eq : pC_h0234H.seedLimit = 601348257 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h0234H.cutWeight 0) pC_h0234H.history pC_h0234H_seedTab pC_h0234H_seedRun]
  decide +kernel

private def pC_h0234H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 13200, 1402],
  ![0, 0, 13200, 1402],
  ![0, 0, 13200, 1673],
  ![0, 0, 13200, 1673],
  ![0, 0, 13200, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 79080, 10038],
  ![0, 0, 86520, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h0234H_pointTab (i : ℕ) : Mass := pC_h0234H_pointTabList.getD i (fun _ => 0)
private theorem pC_h0234H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0234H.cutWeight 2) i k = pC_h0234H_pointTab i k :=
  running_eq_table 21 (pC_h0234H.cutWeight 2) pC_h0234H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0234H_pointLimit_eq : pC_h0234H.pointLimit = 428216916786 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h0234H.cutWeight 2) (fun _ => pC_h0234H.initialMass) pC_h0234H_pointTab pC_h0234H_pointRun]
  decide +kernel

private def pC_h0234H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1761007309932, 112647646248, 29788677360, 175469760],
  ![1761007309932, 112647646248, 29788677360, 253080480],
  ![1761007309932, 112647646248, 29788677360, 407412802],
  ![1761007309932, 112647646248, 29788677360, 692791702],
  ![1761007309932, 112647646248, 29788677360, 966264978],
  ![1761007309932, 152024323872, 29788677360, 1664542260],
  ![1761007309932, 152024323872, 29788677360, 1664542260],
  ![1761007309932, 172278156885, 31013762672, 1739408304],
  ![1761007309932, 172278156885, 31013762672, 2220086592],
  ![1761007309932, 172278156885, 31013762672, 2502960832],
  ![2388800981259, 356403084008, 59726110752, 3615433664],
  ![2388800981259, 356403084008, 59726110752, 3691896704],
  ![3173672819693, 414624307345, 59726110752, 3815516000],
  ![6468304332462, 556552350887, 66028360113, 3815516000],
  ![6468304332462, 556552350887, 66028360113, 4664645235],
  ![6468304332462, 722790343440, 143446888704, 5977895040],
  ![6468304332462, 741704864300, 148667094396, 5977895040],
  ![6468304332462, 741704864300, 148667094396, 5977895040],
  ![11185652484000, 1324006346400, 312315638400, 6044190240],
  ![12499924222800, 1347164427870, 323767107990, 6044190240],
  ![106562590614720, 1647072596204, 323767107990, 6044190240]
]
private def pC_h0234H_chTab (i : ℕ) : Mass := pC_h0234H_chTabList.getD i (fun _ => 0)
private theorem pC_h0234H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h0234H.chargedWeight i k = pC_h0234H_chTab i k :=
  running_eq_table 21 pC_h0234H.chargedWeight pC_h0234H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h0234H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157778, 734613, [(157778, 112647646248), (117070, 0), (56676, 0), (37511, 0), (25672, 0), (14941, 39376677624), (14941, 0), (14941, 20253833013), (11020, 0), (10354, 0), (6532, 184124927123), (6532, 0), (5927, 58221223337), (5927, 141928043542), (5927, 0), (4159, 166237992553), (4159, 18914520860), (4159, 0), (4118, 582301482100), (4118, 23158081470), ((32679241 / 8410 : ℚ), 299908168334)], [(734613, 29788677360), (576240, 0), (570068, 0), (298875, 0), (227040, 0), (130724, 0), (130724, 0), (129433, 1225085312), (107243, 0), (105599, 0), (66176, 28712348080), (66176, 0), (54500, 0), (54500, 6302249361), (54500, 0), (40996, 77418528591), (40996, 5220205692), (40996, 0), (39000, 163648544004), (39000, 11451469590), ((519089076 / 14161 : ℚ), 0)]⟩
private def pC_h0234H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h0234H_rest : List Research6970.ExactRank.Vertex := [
  ⟨158373, (789538999005282703 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨164545, (1146561396401963407 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨435738, 151246, (115196469592829261617 / 520222005 : ℚ)⟩,
  ⟨507573, 151246, (144283787709960484657 / 520222005 : ℚ)⟩,
  ⟨603889, 151246, (183283914831413966641 / 520222005 : ℚ)⟩,
  ⟨605180, 151246, (36761332914606636605 / 104044401 : ℚ)⟩,
  ⟨627370, 151851, (38509365939060670013 / 104044401 : ℚ)⟩,
  ⟨629014, 151851, (193212515655971043121 / 520222005 : ℚ)⟩,
  ⟨668437, 151851, (209175616402566215473 / 520222005 : ℚ)⟩,
  ⟨680113, 151851, (213903444429790050097 / 520222005 : ℚ)⟩,
  ⟨693617, 151851, (219371463415712511793 / 520222005 : ℚ)⟩,
  ⟨695613, 151851, (220179680676961122097 / 520222005 : ℚ)⟩,
  ⟨(9883765617 / 14161 : ℚ), 151851, (447343381604420028294199 / 1052409116115 : ℚ)⟩,
  ⟨734613, 151851, (235971500911778658097 / 520222005 : ℚ)⟩
]
private theorem pC_h0234H_pointwise : pC_h0234H.Pointwise :=
  pointwise_of_checked pC_h0234H pC_h0234H_chTab pC_h0234H_chRun pC_h0234H_frame pC_h0234H_v0 pC_h0234H_rest 93659847297140827
    (by decide +kernel) (by decide +kernel) (by rw [pC_h0234H_seedLimit_eq]; decide +kernel)

private theorem pC_h0234H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h0234H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h0234H.movingShape j) (WideData.reserve j) true k) ≤
      pC_h0234H.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))

private theorem pC_h0234H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h0234H.degreeRate i.val) (pC_h0234H.heightRate i.val) ∧
    min pC_h0234H.seedLimit (P1_7_4.dotQ (pC_h0234H.cutWeight 0 i.val) (pC_h0234H.history i.val)) ≤ pC_h0234H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h0234H.degreeRate i.val : ℚ) ∧
      min pC_h0234H.seedLimit (P1_7_4.dotQ (pC_h0234H.cutWeight 0 i.val) (pC_h0234H.history i.val)) ≤ (pC_h0234H.degreeRate i.val : ℚ) := by
    rw [pC_h0234H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h0234H.degreeRate 0) (pC_h0234H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 1) (pC_h0234H.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 2) (pC_h0234H.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 3) (pC_h0234H.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 4) (pC_h0234H.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 5) (pC_h0234H.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 6) (pC_h0234H.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 7) (pC_h0234H.heightRate 7) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 8) (pC_h0234H.heightRate 8) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 9) (pC_h0234H.heightRate 9) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 10) (pC_h0234H.heightRate 10) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 11) (pC_h0234H.heightRate 11) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 12) (pC_h0234H.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 13) (pC_h0234H.heightRate 13) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 14) (pC_h0234H.heightRate 14) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 15) (pC_h0234H.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 16) (pC_h0234H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 17) (pC_h0234H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 18) (pC_h0234H.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 19) (pC_h0234H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0234H.degreeRate 20) (pC_h0234H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h0234H_valid : pC_h0234H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h0234H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h0234H_seedLimit_eq]; decide +kernel
  rate_spec := pC_h0234H_rate_spec
  pointwise := pC_h0234H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h0234H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h0234H

section Prof_pC_h234D
def pC_h234D : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 5925⟩, ⟨1200, 1673, 368, 11780⟩, ⟨2387, 3322, 747, 25750⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 35654, 284025, 1298892],
    ![2373, 24403, 227040, 1115136],
    ![1372, 14197, 128159, 636273],
    ![1372, 14197, 128159, 636273],
    ![1301, 14197, 123464, 636273],
    ![966, 10559, 107014, 481449],
    ![523, 10107, 105154, 481449],
    ![523, 6192, 62769, 249376],
    ![523, 6192, 62769, 249376],
    ![523, 5621, 52734, 213850],
    ![443, 5621, 52734, 213850],
    ![292, 5621, 52734, 213850],
    ![292, 3925, 38682, 150370],
    ![292, 3925, 38682, 150370],
    ![292, 3925, 38682, 150370],
    ![292, 3925, 38230, 150370],
    ![292, 3925, 38230, 150370],
    ![292, (15377858 / 4205 : ℚ), (3510146 / 99 : ℚ), (540376516 / 4225 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 145407020, 84363776, 62980537, 71946462, 71946462, 79287617, 64540127, 58047247, 77754655, 74680984, 75009191, 86284227, 61385373, 91187444, 93814122, 93042658, 135783150, 138551055, 198919582]
  heightRates := [1421676, 2109004, 2650614, 4721474, 6389422, 5569776, 5569776, 5033613, 6229614, 6946092, 5139453, 5352507, 5329007, 4607472, 6557592, 4354173, 4221757, 4260648, 2861554, 2800886, 1882984]
  retainedCredit := ![105590492517240, 1652777474168, 310492914255, 6409342656]
  lossCap := 158444418044643768
  prefixCap := 160148609251847713
  degCap := 292
  widCap := 3657

private def pC_h234D_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![11850, 1088, 314, 0],
  ![11850, 1088, 314, 0],
  ![11850, 1305, 368, 0],
  ![11850, 1305, 368, 0],
  ![11850, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 7830, 2208, 0],
  ![77250, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h234D_seedTab (i : ℕ) : Mass := pC_h234D_seedTabList.getD i (fun _ => 0)
private theorem pC_h234D_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h234D.cutWeight 0) i k = pC_h234D_seedTab i k :=
  running_eq_table 21 (pC_h234D.cutWeight 0) pC_h234D_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h234D_seedLimit_eq : pC_h234D.seedLimit = 600232004 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h234D.cutWeight 0) pC_h234D.history pC_h234D_seedTab pC_h234D_seedRun]
  decide +kernel

private def pC_h234D_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 11850, 1402],
  ![0, 0, 11850, 1402],
  ![0, 0, 11850, 1673],
  ![0, 0, 11850, 1673],
  ![0, 0, 11850, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 10038],
  ![0, 0, 77250, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h234D_pointTab (i : ℕ) : Mass := pC_h234D_pointTabList.getD i (fun _ => 0)
private theorem pC_h234D_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h234D.cutWeight 2) i k = pC_h234D_pointTab i k :=
  running_eq_table 21 (pC_h234D.cutWeight 2) pC_h234D_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h234D_pointLimit_eq : pC_h234D.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h234D.cutWeight 2) (fun _ => pC_h234D.initialMass) pC_h234D_pointTab pC_h234D_pointRun]
  decide +kernel

private def pC_h234D_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![1806807819740, 115019796064, 30563425200, 416146398],
  ![1806807819740, 115019796064, 30563425200, 741271418],
  ![1806807819740, 115019796064, 30563425200, 1003139254],
  ![1806807819740, 144279596256, 30563425200, 1748909664],
  ![1806807819740, 144279596256, 30563425200, 1748909664],
  ![1806807819740, 162766301325, 30563425200, 1852369584],
  ![1806807819740, 162766301325, 30563425200, 2292497952],
  ![1806807819740, 162766301325, 30563425200, 2556161856],
  ![2288863779235, 354229727511, 57227426080, 3782637408],
  ![2288863779235, 354229727511, 57227426080, 3939445152],
  ![3087303292369, 415110587623, 57227426080, 3939445152],
  ![6314107163406, 559347470541, 64454317569, 3939445152],
  ![6314107163406, 559347470541, 64454317569, 4898521224],
  ![6314107163406, 681167089440, 134227917568, 6409342656],
  ![6314107163406, 711717095794, 140158298268, 6409342656],
  ![6314107163406, 711717095794, 140158298268, 6409342656],
  ![9597153042000, 1265436701220, 299809195200, 6409342656],
  ![10703068998750, 1286675343375, 310492914255, 6409342656],
  ![105590492517240, 1652777474168, 310492914255, 6409342656]
]
private def pC_h234D_chTab (i : ℕ) : Mass := pC_h234D_chTabList.getD i (fun _ => 0)
private theorem pC_h234D_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h234D.chargedWeight i k = pC_h234D_chTab i k :=
  running_eq_table 21 pC_h234D.chargedWeight pC_h234D_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h234D_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (35654, 0), (24403, 0), (14197, 29259800192), (14197, 0), (14197, 18486705069), (10559, 0), (10107, 0), (6192, 191463426186), (6192, 0), (5621, 60880860112), (5621, 144236882918), (5621, 0), (3925, 121819618899), (3925, 30550006354), (3925, 0), (3925, 553719605426), (3925, 21238642155), ((15377858 / 4205 : ℚ), 366102130793)], [(767142, 30563425200), (576240, 0), (570068, 0), (284025, 0), (227040, 0), (128159, 0), (128159, 0), (123464, 0), (107014, 0), (105154, 0), (62769, 26664000880), (62769, 0), (52734, 0), (52734, 7226891489), (52734, 0), (38682, 69773599999), (38682, 5930380700), (38682, 0), (38230, 159650896932), (38230, 10683719055), ((3510146 / 99 : ℚ), 0)]⟩
private def pC_h234D_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h234D_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨483117, 157782, (131734554563358816049 / 520222005 : ℚ)⟩,
  ⟨540102, 157782, (154808833437232592689 / 520222005 : ℚ)⟩,
  ⟨638983, 158353, (194616367982999566129 / 520222005 : ℚ)⟩,
  ⟨643678, 158353, (196517460188191061809 / 520222005 : ℚ)⟩,
  ⟨660128, 158353, (203178368979543586609 / 520222005 : ℚ)⟩,
  ⟨661988, 158353, (203931517329204115249 / 520222005 : ℚ)⟩,
  ⟨704373, 158353, (221093986576710301489 / 520222005 : ℚ)⟩,
  ⟨714408, 158353, (225157343398669121329 / 520222005 : ℚ)⟩,
  ⟨728460, 158353, (230847257704814147377 / 520222005 : ℚ)⟩,
  ⟨728912, 158353, (46206056170430201405 / 104044401 : ℚ)⟩,
  ⟨(72436912 / 99 : ℚ), 158353, (2553688681510887661339 / 5722442055 : ℚ)⟩,
  ⟨767142, 158353, (49302062773389557309 / 104044401 : ℚ)⟩
]
private theorem pC_h234D_pointwise : pC_h234D.Pointwise :=
  pointwise_of_checked pC_h234D pC_h234D_chTab pC_h234D_chRun pC_h234D_frame pC_h234D_v0 pC_h234D_rest 99300022368348234
    (by decide +kernel) (by decide +kernel) (by rw [pC_h234D_seedLimit_eq]; decide +kernel)

private theorem pC_h234D_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h234D.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h234D.movingShape j) (WideData.reserve j) true k) ≤
      pC_h234D.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))

private theorem pC_h234D_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h234D.degreeRate i.val) (pC_h234D.heightRate i.val) ∧
    min pC_h234D.seedLimit (P1_7_4.dotQ (pC_h234D.cutWeight 0 i.val) (pC_h234D.history i.val)) ≤ pC_h234D.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h234D.degreeRate i.val : ℚ) ∧
      min pC_h234D.seedLimit (P1_7_4.dotQ (pC_h234D.cutWeight 0 i.val) (pC_h234D.history i.val)) ≤ (pC_h234D.degreeRate i.val : ℚ) := by
    rw [pC_h234D_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h234D.degreeRate 0) (pC_h234D.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 1) (pC_h234D.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 2) (pC_h234D.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 3) (pC_h234D.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 4) (pC_h234D.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 5) (pC_h234D.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 6) (pC_h234D.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 7) (pC_h234D.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 8) (pC_h234D.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 9) (pC_h234D.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 10) (pC_h234D.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 11) (pC_h234D.heightRate 11) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 12) (pC_h234D.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 13) (pC_h234D.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 14) (pC_h234D.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 15) (pC_h234D.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 16) (pC_h234D.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 17) (pC_h234D.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 18) (pC_h234D.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 19) (pC_h234D.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234D.degreeRate 20) (pC_h234D.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h234D_valid : pC_h234D.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h234D_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h234D_seedLimit_eq]; decide +kernel
  rate_spec := pC_h234D_rate_spec
  pointwise := pC_h234D_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h234D_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h234D

end
end Koala6971.Band2295.WideProfiles
