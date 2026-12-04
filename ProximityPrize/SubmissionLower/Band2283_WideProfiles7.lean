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

section Prof_p_29_4_4_0_0
def p_29_4_4_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 17772⟩, ⟨2387, 3322, 747, 40206⟩]
  historyTable := [
    ![14579, 176554, 812460, 4356895],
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
  degreeRates := [273216928, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 93753672, 75348926, 61128803, 97298542, 98238369, 95876782, 93677579, 80111256, 118724248, 124420464, 122236098, 175171314, 180408621, 172885309]
  heightRates := [1327226, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4225681, 5306652, 6588483, 4068318, 4028656, 4128319, 4229518, 4977779, 3298885, 3139666, 3200722, 2169722, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4855958720]
  lossCap := 174286883751606713
  prefixCap := 176087706746931879
  degCap := 302
  widCap := 4836

private def p_29_4_4_0_0_seedTabList : List Mass := [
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
private def p_29_4_4_0_0_seedTab (i : ℕ) : Mass := p_29_4_4_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_4_4_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_4_4_0_0.cutWeight 0) i k = p_29_4_4_0_0_seedTab i k :=
  running_eq_table 21 (p_29_4_4_0_0.cutWeight 0) p_29_4_4_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_4_4_0_0_seedLimit_eq : p_29_4_4_0_0.seedLimit = 626956744 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_4_4_0_0.cutWeight 0) p_29_4_4_0_0.history p_29_4_4_0_0_seedTab p_29_4_4_0_0_seedRun]
  decide +kernel

private def p_29_4_4_0_0_pointTabList : List Mass := [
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
private def p_29_4_4_0_0_pointTab (i : ℕ) : Mass := p_29_4_4_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_4_4_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_4_4_0_0.cutWeight 2) i k = p_29_4_4_0_0_pointTab i k :=
  running_eq_table 21 (p_29_4_4_0_0.cutWeight 2) p_29_4_4_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_4_4_0_0_pointLimit_eq : p_29_4_4_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_4_4_0_0.cutWeight 2) (fun _ => p_29_4_4_0_0.initialMass) p_29_4_4_0_0_pointTab p_29_4_4_0_0_pointRun]
  decide +kernel

private def p_29_4_4_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2196664101120, 115039763536, 29780645152, 144667634],
  ![2196664101120, 115039763536, 29780645152, 226039513],
  ![2196664101120, 115039763536, 29780645152, 386189385],
  ![2196664101120, 115039763536, 29780645152, 663269893],
  ![2196664101120, 115039763536, 29780645152, 913907205],
  ![2196664101120, 152885164468, 29780645152, 1581930116],
  ![2196664101120, 152885164468, 29780645152, 1581930116],
  ![2196664101120, 197447344692, 34501351296, 1581930116],
  ![2196664101120, 197447344692, 34501351296, 1952847936],
  ![2196664101120, 282685187349, 34501351296, 2424561744],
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
private def p_29_4_4_0_0_chTab (i : ℕ) : Mass := p_29_4_4_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_4_4_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_4_4_0_0.chargedWeight i k = p_29_4_4_0_0_chTab i k :=
  running_eq_table 21 p_29_4_4_0_0.chargedWeight p_29_4_4_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_29_4_4_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 115039763536), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37845400932), (15560, 0), (15560, 44562180224), (12518, 0), (7939, 85237842657), (7939, 115868302263), (7939, 8661390838), (7939, 0), (7227, 71936420565), (7227, 0), (5118, 375100410425), (5118, 61689704730), (5118, 0), (5059, 687011768754), (5059, 44793913797), ((20335942 / 4205 : ℚ), 0)], [(812460, 29780645152), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 4720706144), (107335, 0), (80044, 0), (80044, 37110375616), (80044, 691712672), (80044, 0), (66077, 0), (66077, 0), (47921, 102458653472), (47921, 11122080160), (47921, 0), (46810, 200894088096), (46810, 17517458349), ((161698350 / 3721 : ℚ), 0)]⟩
private def p_29_4_4_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_29_4_4_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (36356770790899889845 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨194695, (43412310264274663093 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨501677, 168615, (308107924956840948853 / 1188249132 : ℚ)⟩,
  ⟨569580, 168615, (370923225449900766325 / 1188249132 : ℚ)⟩,
  ⟨673152, 168615, (466734990801463899253 / 1188249132 : ℚ)⟩,
  ⟨677973, 168615, (471194772603108029557 / 1188249132 : ℚ)⟩,
  ⟨705125, 169327, (495653729424404608117 / 1188249132 : ℚ)⟩,
  ⟨732416, 169327, (520899924228111299701 / 1188249132 : ℚ)⟩,
  ⟨746383, 169327, (533820432924141909109 / 1188249132 : ℚ)⟩,
  ⟨764539, 169327, (550616076647570830453 / 1188249132 : ℚ)⟩,
  ⟨765650, 169327, (551643833872550425717 / 1188249132 : ℚ)⟩,
  ⟨(2861465310 / 3721 : ℚ), 169327, (2064213165105951686768797 / 4421475020172 : ℚ)⟩,
  ⟨812460, 171436, (592995567188313601141 / 1188249132 : ℚ)⟩
]
private theorem p_29_4_4_0_0_pointwise : p_29_4_4_0_0.Pointwise :=
  pointwise_of_checked p_29_4_4_0_0 p_29_4_4_0_0_chTab p_29_4_4_0_0_chRun p_29_4_4_0_0_frame p_29_4_4_0_0_v0 p_29_4_4_0_0_rest 118157487558716481
    (by decide +kernel) (by decide +kernel) (by rw [p_29_4_4_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_4_4_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_4_4_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_4_4_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_4_4_0_0.history (i.val + 1) k := by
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

theorem p_29_4_4_0_0_valid : p_29_4_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_4_4_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_4_4_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_29_4_4_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_29_4_4_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_4_4_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_4_4_0_0

section Prof_p_29_28_12_0_0
def p_29_28_12_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [273216928, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 68289076, 105462228, 116927654, 110420460, 156669822, 164084400, 168106066]
  heightRates := [1327226, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5879084, 3735223, 3349102, 3563117, 2455772, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1498812962382, 367713140400, 5498248256]
  lossCap := 170024734560666130
  prefixCap := 171825557555991296
  degCap := 302
  widCap := 4306

private def p_29_28_12_0_0_seedTabList : List Mass := [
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
private def p_29_28_12_0_0_seedTab (i : ℕ) : Mass := p_29_28_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 0) i k = p_29_28_12_0_0_seedTab i k :=
  running_eq_table 21 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_28_12_0_0_seedLimit_eq : p_29_28_12_0_0.seedLimit = 611190799 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0.history p_29_28_12_0_0_seedTab p_29_28_12_0_0_seedRun]
  decide +kernel

private def p_29_28_12_0_0_pointTabList : List Mass := [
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
private def p_29_28_12_0_0_pointTab (i : ℕ) : Mass := p_29_28_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 2) i k = p_29_28_12_0_0_pointTab i k :=
  running_eq_table 21 (p_29_28_12_0_0.cutWeight 2) p_29_28_12_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_28_12_0_0_pointLimit_eq : p_29_28_12_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_28_12_0_0.cutWeight 2) (fun _ => p_29_28_12_0_0.initialMass) p_29_28_12_0_0_pointTab p_29_28_12_0_0_pointRun]
  decide +kernel

private def p_29_28_12_0_0_chTabList : List Mass := [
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
  ![4726365815315, 483163796245, 64018286112, 4391675748],
  ![5470114841904, 744251376724, 155240399616, 5498248256],
  ![10248124234830, 895709462890, 174689915076, 5498248256],
  ![10248124234830, 895709462890, 174689915076, 5498248256],
  ![12189225491244, 1417788679404, 345926966976, 5498248256],
  ![16268476006800, 1498812962382, 367713140400, 5498248256],
  ![65729471806000, 1498812962382, 367713140400, 5498248256]
]
private def p_29_28_12_0_0_chTab (i : ℕ) : Mass := p_29_28_12_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_28_12_0_0.chargedWeight i k = p_29_28_12_0_0_chTab i k :=
  running_eq_table 21 p_29_28_12_0_0.chargedWeight p_29_28_12_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_29_28_12_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 115039763536), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37845400932), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4603, 261087580479), (4603, 151458086166), (4603, 0), (4603, 522079216514), (4603, 81024282978), ((72433303 / 16820 : ℚ), 0)], [(812460, 29780645152), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2337118624), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (44681, 91222113504), (44681, 19449515460), (44681, 0), (43991, 171237051900), (43991, 21786173424), ((20508367 / 512 : ℚ), 0)]⟩
private def p_29_28_12_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_29_28_12_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (36356770790899889845 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨194695, (43412310264274663093 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨501677, 169748, (307059816103643935861 / 1188249132 : ℚ)⟩,
  ⟨569580, 169748, (369875116596703753333 / 1188249132 : ℚ)⟩,
  ⟨673152, 169748, (465686881948266886261 / 1188249132 : ℚ)⟩,
  ⟨677973, 169748, (470146663749911016565 / 1188249132 : ℚ)⟩,
  ⟨705125, 170438, (494625972199425012853 / 1188249132 : ℚ)⟩,
  ⟨743693, 170438, (530304226612578055285 / 1188249132 : ℚ)⟩,
  ⟨755486, 170438, (541213624411123840117 / 1188249132 : ℚ)⟩,
  ⟨767779, 170438, (552585559214610936949 / 1188249132 : ℚ)⟩,
  ⟨768469, 170438, (553223860281429947509 / 1188249132 : ℚ)⟩,
  ⟨(395471153 / 512 : ℚ), 170438, (556864577579796616309 / 1188249132 : ℚ)⟩,
  ⟨812460, 171951, (592519154073224049781 / 1188249132 : ℚ)⟩
]
private theorem p_29_28_12_0_0_pointwise : p_29_28_12_0_0.Pointwise :=
  pointwise_of_checked p_29_28_12_0_0 p_29_28_12_0_0_chTab p_29_28_12_0_0_chRun p_29_28_12_0_0_frame p_29_28_12_0_0_v0 p_29_28_12_0_0_rest 114496291975068180
    (by decide +kernel) (by decide +kernel) (by rw [p_29_28_12_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_28_12_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_28_12_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_28_12_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_28_12_0_0.history (i.val + 1) k := by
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

theorem p_29_28_12_0_0_valid : p_29_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_28_12_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_28_12_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_29_28_12_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_29_28_12_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_28_12_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_28_12_0_0

section Prof_p_29_28_28_0_0
def p_29_28_28_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [273216928, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1327226, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 167646532704336502
  prefixCap := 169447355699661668
  degCap := 302
  widCap := 3970

private def p_29_28_28_0_0_seedTabList : List Mass := [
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
private def p_29_28_28_0_0_seedTab (i : ℕ) : Mass := p_29_28_28_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_28_28_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_28_28_0_0.cutWeight 0) i k = p_29_28_28_0_0_seedTab i k :=
  running_eq_table 21 (p_29_28_28_0_0.cutWeight 0) p_29_28_28_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_28_28_0_0_seedLimit_eq : p_29_28_28_0_0.seedLimit = 606167917 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_28_28_0_0.cutWeight 0) p_29_28_28_0_0.history p_29_28_28_0_0_seedTab p_29_28_28_0_0_seedRun]
  decide +kernel

private def p_29_28_28_0_0_pointTabList : List Mass := [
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
private def p_29_28_28_0_0_pointTab (i : ℕ) : Mass := p_29_28_28_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_28_28_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_28_28_0_0.cutWeight 2) i k = p_29_28_28_0_0_pointTab i k :=
  running_eq_table 21 (p_29_28_28_0_0.cutWeight 2) p_29_28_28_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_28_28_0_0_pointLimit_eq : p_29_28_28_0_0.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_28_28_0_0.cutWeight 2) (fun _ => p_29_28_28_0_0.initialMass) p_29_28_28_0_0_pointTab p_29_28_28_0_0_pointRun]
  decide +kernel

private def p_29_28_28_0_0_chTabList : List Mass := [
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
  ![4726365815315, 483163796245, 64018286112, 4484441943],
  ![5185784009616, 727042900292, 147171166464, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![11668014021636, 1373999032032, 331135124544, 5821964608],
  ![13107592170792, 1398743705769, 343424339784, 5821964608],
  ![64608522899000, 1440704596305, 343424339784, 5821964608]
]
private def p_29_28_28_0_0_chTab (i : ℕ) : Mass := p_29_28_28_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_28_28_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_28_28_0_0.chargedWeight i k = p_29_28_28_0_0_chTab i k :=
  running_eq_table 21 p_29_28_28_0_0.chargedWeight p_29_28_28_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_29_28_28_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 115039763536), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 37845400932), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(812460, 29780645152), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2337118624), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_29_28_28_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_29_28_28_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (36356770790899889845 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨194695, (43412310264274663093 / 925074009882624 : ℚ), 115039763536⟩,
  ⟨501677, 169748, (307059816103643935861 / 1188249132 : ℚ)⟩,
  ⟨569580, 169748, (369875116596703753333 / 1188249132 : ℚ)⟩,
  ⟨673152, 169748, (465686881948266886261 / 1188249132 : ℚ)⟩,
  ⟨677973, 169748, (470146663749911016565 / 1188249132 : ℚ)⟩,
  ⟨705125, 170438, (494625972199425012853 / 1188249132 : ℚ)⟩,
  ⟨743693, 170438, (530304226612578055285 / 1188249132 : ℚ)⟩,
  ⟨755486, 170438, (541213624411123840117 / 1188249132 : ℚ)⟩,
  ⟨770347, 170438, (554961149271989515381 / 1188249132 : ℚ)⟩,
  ⟨(5391226005 / 6962 : ℚ), 170438, (1944803262689066074671853 / 4136295228492 : ℚ)⟩,
  ⟨812460, 172277, (592217579946002314357 / 1188249132 : ℚ)⟩
]
private theorem p_29_28_28_0_0_pointwise : p_29_28_28_0_0.Pointwise :=
  pointwise_of_checked p_29_28_28_0_0 p_29_28_28_0_0_chTab p_29_28_28_0_0_chRun p_29_28_28_0_0_frame p_29_28_28_0_0_v0 p_29_28_28_0_0_rest 112410575161412247
    (by decide +kernel) (by decide +kernel) (by rw [p_29_28_28_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_28_28_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_28_28_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_28_28_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_28_28_0_0.history (i.val + 1) k := by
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

theorem p_29_28_28_0_0_valid : p_29_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_28_28_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_28_28_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_29_28_28_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_29_28_28_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_28_28_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_28_28_0_0

section Prof_p_29_29_13_0_0
def p_29_29_13_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 33049⟩]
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
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 44681, 207481],
    ![302, 4603, 43991, 207481],
    ![302, 4603, 43991, 207481],
    ![302, (72433303 / 16820 : ℚ), (20508367 / 512 : ℚ), (609793636 / 3721 : ℚ)]
  ]
  degreeRates := [267586853, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 68289076, 105462228, 116927654, 110420460, 156669822, 164084400, 168106066]
  heightRates := [1356026, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 5879084, 3735223, 3349102, 3563117, 2455772, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1498812962382, 367713140400, 5498248256]
  lossCap := 162617932471417533
  prefixCap := 164352741569721724
  degCap := 302
  widCap := 4306

private def p_29_29_13_0_0_seedTabList : List Mass := [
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
private def p_29_29_13_0_0_seedTab (i : ℕ) : Mass := p_29_29_13_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 0) i k = p_29_29_13_0_0_seedTab i k :=
  running_eq_table 21 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_29_13_0_0_seedLimit_eq : p_29_29_13_0_0.seedLimit = 605560724 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0.history p_29_29_13_0_0_seedTab p_29_29_13_0_0_seedRun]
  decide +kernel

private def p_29_29_13_0_0_pointTabList : List Mass := [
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
private def p_29_29_13_0_0_pointTab (i : ℕ) : Mass := p_29_29_13_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 2) i k = p_29_29_13_0_0_pointTab i k :=
  running_eq_table 21 (p_29_29_13_0_0.cutWeight 2) p_29_29_13_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_29_13_0_0_pointLimit_eq : p_29_29_13_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_29_13_0_0.cutWeight 2) (fun _ => p_29_29_13_0_0.initialMass) p_29_29_13_0_0_pointTab p_29_29_13_0_0_pointRun]
  decide +kernel

private def p_29_29_13_0_0_chTabList : List Mass := [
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
  ![4726365815315, 483163796245, 64018286112, 4391675748],
  ![5470114841904, 744251376724, 155240399616, 5498248256],
  ![10248124234830, 895709462890, 174689915076, 5498248256],
  ![10248124234830, 895709462890, 174689915076, 5498248256],
  ![12189225491244, 1417788679404, 345926966976, 5498248256],
  ![16268476006800, 1498812962382, 367713140400, 5498248256],
  ![65729471806000, 1498812962382, 367713140400, 5498248256]
]
private def p_29_29_13_0_0_chTab (i : ℕ) : Mass := p_29_29_13_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_29_13_0_0.chargedWeight i k = p_29_29_13_0_0_chTab i k :=
  running_eq_table 21 p_29_29_13_0_0.chargedWeight p_29_29_13_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_29_29_13_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 113120626886), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 39764537582), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4603, 261087580479), (4603, 151458086166), (4603, 0), (4603, 522079216514), (4603, 81024282978), ((72433303 / 16820 : ℚ), 0)], [(781485, 29166966977), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2950796799), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (44681, 91222113504), (44681, 19449515460), (44681, 0), (43991, 171237051900), (43991, 21786173424), ((20508367 / 512 : ℚ), 0)]⟩
private def p_29_29_13_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_29_29_13_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (9983015793337499245 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨163720, (17038555266712272493 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨470702, 163848, (283863585305837139061 / 1188249132 : ℚ)⟩,
  ⟨538605, 163848, (346678885798896956533 / 1188249132 : ℚ)⟩,
  ⟨642177, 163848, (442490651150460089461 / 1188249132 : ℚ)⟩,
  ⟨646998, 163848, (446950432952104219765 / 1188249132 : ℚ)⟩,
  ⟨674150, 163848, (472068042468437226613 / 1188249132 : ℚ)⟩,
  ⟨712718, 164538, (507107995814771258485 / 1188249132 : ℚ)⟩,
  ⟨724511, 164538, (518017393613317043317 / 1188249132 : ℚ)⟩,
  ⟨736804, 164538, (529389328416804140149 / 1188249132 : ℚ)⟩,
  ⟨737494, 164538, (530027629483623150709 / 1188249132 : ℚ)⟩,
  ⟨(379611953 / 512 : ℚ), 164538, (533668346781989819509 / 1188249132 : ℚ)⟩,
  ⟨781485, 164538, (570722560252369663093 / 1188249132 : ℚ)⟩
]
private theorem p_29_29_13_0_0_pointwise : p_29_29_13_0_0.Pointwise :=
  pointwise_of_checked p_29_29_13_0_0 p_29_29_13_0_0_chTab p_29_29_13_0_0_chRun p_29_29_13_0_0_frame p_29_29_13_0_0_v0 p_29_29_13_0_0_rest 107771154178439608
    (by decide +kernel) (by decide +kernel) (by rw [p_29_29_13_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_29_13_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_29_13_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_29_13_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_29_13_0_0.history (i.val + 1) k := by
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

theorem p_29_29_13_0_0_valid : p_29_29_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_29_13_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_13_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_29_29_13_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_29_29_13_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_29_13_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_29_13_0_0

section Prof_p_29_29_29_0_0
def p_29_29_29_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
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
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, 4277, 42113, 189831],
    ![302, (66783493 / 16820 : ℚ), (265120515 / 6962 : ℚ), (152448409 / 1024 : ℚ)]
  ]
  degreeRates := [267586853, 183130190, 156427234, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1356026, 2073757, 2459805, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 160227934965508388
  prefixCap := 161962744063812579
  degCap := 302
  widCap := 3970

private def p_29_29_29_0_0_seedTabList : List Mass := [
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
private def p_29_29_29_0_0_seedTab (i : ℕ) : Mass := p_29_29_29_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 0) i k = p_29_29_29_0_0_seedTab i k :=
  running_eq_table 21 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_29_29_0_0_seedLimit_eq : p_29_29_29_0_0.seedLimit = 600537842 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0.history p_29_29_29_0_0_seedTab p_29_29_29_0_0_seedRun]
  decide +kernel

private def p_29_29_29_0_0_pointTabList : List Mass := [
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
private def p_29_29_29_0_0_pointTab (i : ℕ) : Mass := p_29_29_29_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 2) i k = p_29_29_29_0_0_pointTab i k :=
  running_eq_table 21 (p_29_29_29_0_0.cutWeight 2) p_29_29_29_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_29_29_29_0_0_pointLimit_eq : p_29_29_29_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_29_29_29_0_0.cutWeight 2) (fun _ => p_29_29_29_0_0.initialMass) p_29_29_29_0_0_pointTab p_29_29_29_0_0_pointRun]
  decide +kernel

private def p_29_29_29_0_0_chTabList : List Mass := [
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
  ![4726365815315, 483163796245, 64018286112, 4484441943],
  ![5185784009616, 727042900292, 147171166464, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![9764718938490, 883044932285, 166449770028, 5821964608],
  ![11668014021636, 1373999032032, 331135124544, 5821964608],
  ![13107592170792, 1398743705769, 343424339784, 5821964608],
  ![64608522899000, 1440704596305, 343424339784, 5821964608]
]
private def p_29_29_29_0_0_chTab (i : ℕ) : Mass := p_29_29_29_0_0_chTabList.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_29_29_29_0_0.chargedWeight i k = p_29_29_29_0_0_chTab i k :=
  running_eq_table 21 p_29_29_29_0_0.chargedWeight p_29_29_29_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_29_29_29_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 113120626886), (125921, 0), (60692, 0), (39189, 0), (26836, 0), (15560, 39764537582), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(781485, 29166966977), (625392, 0), (617765, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2950796799), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_29_29_29_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_29_29_29_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (9983015793337499245 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨163720, (17038555266712272493 / 925074009882624 : ℚ), 113120626886⟩,
  ⟨470702, 163848, (283863585305837139061 / 1188249132 : ℚ)⟩,
  ⟨538605, 163848, (346678885798896956533 / 1188249132 : ℚ)⟩,
  ⟨642177, 163848, (442490651150460089461 / 1188249132 : ℚ)⟩,
  ⟨646998, 163848, (446950432952104219765 / 1188249132 : ℚ)⟩,
  ⟨674150, 163848, (472068042468437226613 / 1188249132 : ℚ)⟩,
  ⟨712718, 164538, (507107995814771258485 / 1188249132 : ℚ)⟩,
  ⟨724511, 164538, (518017393613317043317 / 1188249132 : ℚ)⟩,
  ⟨739372, 164538, (531764918474182718581 / 1188249132 : ℚ)⟩,
  ⟨(5175578055 / 6962 : ℚ), 164538, (1864057183281900615011053 / 4136295228492 : ℚ)⟩,
  ⟨781485, 164538, (570722560252369663093 / 1188249132 : ℚ)⟩
]
private theorem p_29_29_29_0_0_pointwise : p_29_29_29_0_0.Pointwise :=
  pointwise_of_checked p_29_29_29_0_0 p_29_29_29_0_0_chTab p_29_29_29_0_0_chRun p_29_29_29_0_0_frame p_29_29_29_0_0_v0 p_29_29_29_0_0_rest 105673641715204158
    (by decide +kernel) (by decide +kernel) (by rw [p_29_29_29_0_0_seedLimit_eq]; decide +kernel)

private theorem p_29_29_29_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_29_29_29_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_29_29_29_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_29_29_29_0_0.history (i.val + 1) k := by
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

theorem p_29_29_29_0_0_valid : p_29_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_29_29_29_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_29_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_29_29_29_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_29_29_29_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_29_29_29_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_29_29_29_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14579, 170654, 781485, 4042720],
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
  degreeRates := [224330960, 147689184, 127413868, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1659101, 2605074, 3055995, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 146024440601682301
  prefixCap := 147759249699986492
  degCap := 302
  widCap := 3970

private def p_31_31_31_0_0_seedTabList : List Mass := [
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
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := p_31_31_31_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k :=
  running_eq_table 21 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = 556631650 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]
  decide +kernel

private def p_31_31_31_0_0_pointTabList : List Mass := [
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
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := p_31_31_31_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k :=
  running_eq_table 21 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]
  decide +kernel

private def p_31_31_31_0_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1138030960080, 94111046093, 24452074640, 180842009],
  ![1138030960080, 94111046093, 24452074640, 283953066],
  ![1138030960080, 94111046093, 24452074640, 479791215],
  ![1138030960080, 94111046093, 24452074640, 663269893],
  ![1138030960080, 94111046093, 24452074640, 913907205],
  ![1138030960080, 152885164468, 24881138316, 1581930116],
  ![1138030960080, 152885164468, 24881138316, 1581930116],
  ![1138030960080, 172925224185, 32117763776, 1675237200],
  ![1138030960080, 172925224185, 32117763776, 2182040176],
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
private def p_31_31_31_0_0_chTab (i : ℕ) : Mass := p_31_31_31_0_0_chTabList.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_31_31_31_0_0.chargedWeight i k = p_31_31_31_0_0_chTab i k :=
  running_eq_table 21 p_31_31_31_0_0.chargedWeight p_31_31_31_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_31_31_31_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 94111046093), (97734, 0), (47176, 0), (39189, 0), (26836, 0), (15560, 58774118375), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(781485, 24452074640), (625392, 0), (479799, 0), (310783, 0), (242880, 0), (139308, 429063676), (139308, 0), (134487, 7236625460), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def p_31_31_31_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_31_31_31_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (32571133670303620921 / 925074009882624 : ℚ), 94111046093⟩,
  ⟨301686, 155094, (135609374334028051573 / 1188249132 : ℚ)⟩,
  ⟨470702, 163848, (283863585305837139061 / 1188249132 : ℚ)⟩,
  ⟨538605, 163848, (346678885798896956533 / 1188249132 : ℚ)⟩,
  ⟨642177, 163848, (442490651150460089461 / 1188249132 : ℚ)⟩,
  ⟨646998, 163848, (446950432952104219765 / 1188249132 : ℚ)⟩,
  ⟨674150, 163848, (472068042468437226613 / 1188249132 : ℚ)⟩,
  ⟨712718, 164538, (507107995814771258485 / 1188249132 : ℚ)⟩,
  ⟨724511, 164538, (518017393613317043317 / 1188249132 : ℚ)⟩,
  ⟨739372, 164538, (531764918474182718581 / 1188249132 : ℚ)⟩,
  ⟨(5175578055 / 6962 : ℚ), 164538, (1864057183281900615011053 / 4136295228492 : ℚ)⟩,
  ⟨781485, 164538, (570722560252369663093 / 1188249132 : ℚ)⟩
]
private theorem p_31_31_31_0_0_pointwise : p_31_31_31_0_0.Pointwise :=
  pointwise_of_checked p_31_31_31_0_0 p_31_31_31_0_0_chTab p_31_31_31_0_0_chRun p_31_31_31_0_0_frame p_31_31_31_0_0_v0 p_31_31_31_0_0_rest 105673641715204158
    (by decide +kernel) (by decide +kernel) (by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel)

private theorem p_31_31_31_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_31_31_31_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_31_31_31_0_0.movingShape j) (WideData.reserve j) true k) ≤
      p_31_31_31_0_0.history (i.val + 1) k := by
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

theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := p_31_31_31_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [p_31_31_31_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := p_31_31_31_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_31_31_31_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_pk1_2_0_0_0
def pk1_2_0_0_0 : Profile where
  helperShape := ![⟨354, 491, 109, 7176⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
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
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [267865583, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1354600, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 180216750288755404
  prefixCap := 182085804911261319
  degCap := 302
  widCap := 5120

private def pk1_2_0_0_0_seedTabList : List Mass := [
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
private def pk1_2_0_0_0_seedTab (i : ℕ) : Mass := pk1_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 0) i k = pk1_2_0_0_0_seedTab i k :=
  running_eq_table 21 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_2_0_0_0_seedLimit_eq : pk1_2_0_0_0.seedLimit = 646167175 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0.history pk1_2_0_0_0_seedTab pk1_2_0_0_0_seedRun]
  decide +kernel

private def pk1_2_0_0_0_pointTabList : List Mass := [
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
private def pk1_2_0_0_0_pointTab (i : ℕ) : Mass := pk1_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 2) i k = pk1_2_0_0_0_pointTab i k :=
  running_eq_table 21 (pk1_2_0_0_0.cutWeight 2) pk1_2_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_2_0_0_0_pointLimit_eq : pk1_2_0_0_0.pointLimit = 376510548750 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_2_0_0_0.cutWeight 2) (fun _ => pk1_2_0_0_0.initialMass) pk1_2_0_0_0_pointTab pk1_2_0_0_0_pointRun]
  decide +kernel

private def pk1_2_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def pk1_2_0_0_0_chTab (i : ℕ) : Mass := pk1_2_0_0_0_chTabList.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_2_0_0_0.chargedWeight i k = pk1_2_0_0_0_chTab i k :=
  running_eq_table 21 pk1_2_0_0_0.chargedWeight pk1_2_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_2_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 182459, 844473, [(182459, 112045262306), (117713, 0), (56756, 1157058636), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(844473, 29197348547), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 3911315109), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def pk1_2_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_2_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨219081, (69529378556592764317 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨266884, (113750691451011839389 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨447203, (158416238997571082917 / 925074009882624 : ℚ), 214837572060⟩,
  ⟨601593, 174183, (395386807641246758005 / 1188249132 : ℚ)⟩,
  ⟨670417, 174183, (459054101297408472181 / 1188249132 : ℚ)⟩,
  ⟨675101, 174183, (463387147959698682997 / 1188249132 : ℚ)⟩,
  ⟨735558, 174902, (518649219162066875509 / 1188249132 : ℚ)⟩,
  ⟨761082, 174902, (542260808190310970485 / 1188249132 : ℚ)⟩,
  ⟨778396, 174902, (558277539597418722421 / 1188249132 : ℚ)⟩,
  ⟨795435, 177064, (572039865642442519669 / 1188249132 : ℚ)⟩,
  ⟨796763, 177064, (573268363927566644341 / 1188249132 : ℚ)⟩,
  ⟨(4030313093 / 5043 : ℚ), 177064, (322479194740741229329431 / 665815596964 : ℚ)⟩,
  ⟨844473, 177064, (617403644939066635381 / 1188249132 : ℚ)⟩
]
private theorem pk1_2_0_0_0_pointwise : pk1_2_0_0_0.Pointwise :=
  pointwise_of_checked pk1_2_0_0_0 pk1_2_0_0_0_chTab pk1_2_0_0_0_chRun pk1_2_0_0_0_frame pk1_2_0_0_0_v0 pk1_2_0_0_0_rest 126932658322339636
    (by decide +kernel) (by decide +kernel) (by rw [pk1_2_0_0_0_seedLimit_eq]; decide +kernel)

private theorem pk1_2_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_2_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_2_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_2_0_0_0.history (i.val + 1) k := by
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

theorem pk1_2_0_0_0_valid : pk1_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_2_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_2_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_2_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_2_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_2_0_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile where
  helperShape := ![⟨354, 491, 109, 6571⟩, ⟨354, 491, 109, 5906⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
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
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [246775538, 157639560, 150720620, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1474582, 2439651, 2554677, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 171378226886723777
  prefixCap := 173220204622654987
  degCap := 302
  widCap := 5120

private def pk1_2_2_0_0_seedTabList : List Mass := [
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
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := pk1_2_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k :=
  running_eq_table 21 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = 626376268 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]
  decide +kernel

private def pk1_2_2_0_0_pointTabList : List Mass := [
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
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := pk1_2_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k :=
  running_eq_table 21 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 370249346880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]
  decide +kernel

private def pk1_2_2_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def pk1_2_2_0_0_chTab (i : ℕ) : Mass := pk1_2_2_0_0_chTabList.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_2_2_0_0.chargedWeight i k = pk1_2_2_0_0_chTab i k :=
  running_eq_table 21 pk1_2_2_0_0.chargedWeight pk1_2_2_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_2_2_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 180039, 831768, [(180039, 102977136808), (105648, 0), (50970, 5619286750), (50105, 0), (34278, 0), (19822, 83936179086), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(831768, 26898533642), (625392, 0), (518534, 0), (397270, 0), (242880, 0), (174056, 6210130014), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def pk1_2_2_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_2_2_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨206376, (68551505512899594133 / 925074009882624 : ℚ), 102977136808⟩,
  ⟨313234, 160217, (141552974847523910773 / 1188249132 : ℚ)⟩,
  ⟨434498, 160217, (253731149581930427509 / 1188249132 : ℚ)⟩,
  ⟨588888, 171763, (385872421449603970165 / 1188249132 : ℚ)⟩,
  ⟨657712, 171763, (449539715105765684341 / 1188249132 : ℚ)⟩,
  ⟨662396, 171763, (453872761768055895157 / 1188249132 : ℚ)⟩,
  ⟨722853, 172482, (509134832970424087669 / 1188249132 : ℚ)⟩,
  ⟨748377, 172482, (532746421998668182645 / 1188249132 : ℚ)⟩,
  ⟨765691, 172482, (548763153405775934581 / 1188249132 : ℚ)⟩,
  ⟨782730, 172482, (564525489460165964917 / 1188249132 : ℚ)⟩,
  ⟨784058, 172482, (565753987745290089589 / 1188249132 : ℚ)⟩,
  ⟨(3966241778 / 5043 : ℚ), 172482, (318268639286605599816727 / 665815596964 : ℚ)⟩,
  ⟨831768, 174644, (607889258747423847541 / 1188249132 : ℚ)⟩
]
private theorem pk1_2_2_0_0_pointwise : pk1_2_2_0_0.Pointwise :=
  pointwise_of_checked pk1_2_2_0_0 pk1_2_2_0_0_chTab pk1_2_2_0_0_chRun pk1_2_2_0_0_frame pk1_2_2_0_0_v0 pk1_2_2_0_0_rest 124048028287469548
    (by decide +kernel) (by decide +kernel) (by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel)

private theorem pk1_2_2_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_2_2_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_2_2_0_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_2_2_0_0.history (i.val + 1) k := by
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

theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_2_2_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_2_2_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_2_2_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_2_2_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile where
  helperShape := ![⟨354, 491, 109, 6571⟩, ⟨354, 491, 109, 5073⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 44049⟩]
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
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5395, 49038, 251052],
    ![302, 5283, 47710, 251052],
    ![302, 5283, 47710, 251052],
    ![302, (86128303 / 16820 : ℚ), (228364246 / 5043 : ℚ), (1631619009 / 8192 : ℚ)]
  ]
  degreeRates := [234457134, 147689184, 142575289, 125275598, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 82121592, 123537020, 127652618, 127652618, 181496346, 187637679, 175453382]
  heightRates := [1575853, 2605074, 2713244, 3115763, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4855582, 3164359, 3049322, 3049322, 2093457, 2019407, 2166321]
  retainedCredit := ![68602272362000, 1716359647104, 420496038639, 4657936448]
  lossCap := 168246248452243014
  prefixCap := 170088226188174224
  degCap := 302
  widCap := 5120

private def pk1_2_2_2_0_seedTabList : List Mass := [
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
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := pk1_2_2_2_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k :=
  running_eq_table 21 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = 614910125 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]
  decide +kernel

private def pk1_2_2_2_0_pointTabList : List Mass := [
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
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := pk1_2_2_2_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k :=
  running_eq_table 21 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 370249346880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]
  decide +kernel

private def pk1_2_2_2_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3627119754],
  ![9486654839840, 887860700728, 181846493440, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![11245940340564, 926050152256, 190713011292, 4657936448],
  ![20906201103048, 1662257514096, 400743931968, 4657936448],
  ![24795756366813, 1716359647104, 420496038639, 4657936448],
  ![68602272362000, 1716359647104, 420496038639, 4657936448]
]
private def pk1_2_2_2_0_chTab (i : ℕ) : Mass := pk1_2_2_2_0_chTabList.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_2_2_2_0.chargedWeight i k = pk1_2_2_2_0_chTab i k :=
  running_eq_table 21 pk1_2_2_2_0.chargedWeight pk1_2_2_2_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_2_2_2_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 180039, 831768, [(180039, 97556927457), (97734, 0), (47176, 8259752775), (47176, 0), (34278, 0), (19822, 86715922412), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5395, 408931651448), (5395, 38189451528), (5395, 0), (5283, 736207361840), (5283, 54102133008), ((86128303 / 16820 : ℚ), 0)], [(831768, 25555827606), (625392, 0), (479799, 0), (397270, 0), (242880, 0), (174056, 7552836050), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (49038, 106731107712), (49038, 8866517852), (49038, 0), (47710, 210030920676), (47710, 19752106671), ((228364246 / 5043 : ℚ), 0)]⟩
private def pk1_2_2_2_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_2_2_2_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨206376, (74992064569483627465 / 925074009882624 : ℚ), 97556927457⟩,
  ⟨351969, 160217, (177385716620327351413 / 1188249132 : ℚ)⟩,
  ⟨434498, 160217, (253731149581930427509 / 1188249132 : ℚ)⟩,
  ⟨588888, 171763, (385872421449603970165 / 1188249132 : ℚ)⟩,
  ⟨657712, 171763, (449539715105765684341 / 1188249132 : ℚ)⟩,
  ⟨662396, 171763, (453872761768055895157 / 1188249132 : ℚ)⟩,
  ⟨722853, 172482, (509134832970424087669 / 1188249132 : ℚ)⟩,
  ⟨748377, 172482, (532746421998668182645 / 1188249132 : ℚ)⟩,
  ⟨765691, 172482, (548763153405775934581 / 1188249132 : ℚ)⟩,
  ⟨782730, 172482, (564525489460165964917 / 1188249132 : ℚ)⟩,
  ⟨784058, 172482, (565753987745290089589 / 1188249132 : ℚ)⟩,
  ⟨(3966241778 / 5043 : ℚ), 172482, (318268639286605599816727 / 665815596964 : ℚ)⟩,
  ⟨831768, 174644, (607889258747423847541 / 1188249132 : ℚ)⟩
]
private theorem pk1_2_2_2_0_pointwise : pk1_2_2_2_0.Pointwise :=
  pointwise_of_checked pk1_2_2_2_0 pk1_2_2_2_0_chTab pk1_2_2_2_0_chRun pk1_2_2_2_0_frame pk1_2_2_2_0_v0 pk1_2_2_2_0_rest 124048028287469548
    (by decide +kernel) (by decide +kernel) (by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel)

private theorem pk1_2_2_2_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_2_2_2_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_2_2_2_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_2_2_2_0.history (i.val + 1) k := by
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

theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_2_2_2_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_2_2_2_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_2_2_2_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_2_2_2_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_18_0_0_0
def pk1_18_0_0_0 : Profile where
  helperShape := ![⟨354, 491, 109, 7176⟩, ⟨354, 491, 109, 7176⟩, ⟨506, 701, 157, 10414⟩, ⟨1200, 1673, 368, 19198⟩, ⟨2387, 3322, 747, 40206⟩]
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
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5118, 47921, 239682],
    ![302, 5059, 46810, 239682],
    ![302, 5059, 46810, 239682],
    ![302, (20335942 / 4205 : ℚ), (161698350 / 3721 : ℚ), (82737247 / 441 : ℚ)]
  ]
  degreeRates := [267865583, 172809710, 163139839, 126868974, 82272864, 105441604, 105441604, 114075510, 78191679, 62800284, 102058948, 102058948, 100523108, 94527329, 80961006, 120446856, 124420464, 122236098, 177755226, 180408621, 172885309]
  heightRates := [1354600, 2198197, 2348209, 3071226, 4846600, 3735939, 3735939, 3436245, 5110340, 6409222, 3867421, 3867421, 3932236, 4186671, 4924491, 3250735, 3139666, 3200722, 2138566, 2106572, 2197285]
  retainedCredit := ![67598155819000, 1647747098721, 404295719661, 4785081920]
  lossCap := 178258603560123249
  prefixCap := 180127658182629164
  degCap := 302
  widCap := 4836

private def pk1_18_0_0_0_seedTabList : List Mass := [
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
private def pk1_18_0_0_0_seedTab (i : ℕ) : Mass := pk1_18_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 0) i k = pk1_18_0_0_0_seedTab i k :=
  running_eq_table 21 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_18_0_0_0_seedLimit_eq : pk1_18_0_0_0.seedLimit = 643352866 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0.history pk1_18_0_0_0_seedTab pk1_18_0_0_0_seedRun]
  decide +kernel

private def pk1_18_0_0_0_pointTabList : List Mass := [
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
private def pk1_18_0_0_0_pointTab (i : ℕ) : Mass := pk1_18_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 2) i k = pk1_18_0_0_0_pointTab i k :=
  running_eq_table 21 (pk1_18_0_0_0.cutWeight 2) pk1_18_0_0_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk1_18_0_0_0_pointLimit_eq : pk1_18_0_0_0.pointLimit = 376510548750 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk1_18_0_0_0.cutWeight 2) (fun _ => pk1_18_0_0_0.initialMass) pk1_18_0_0_0_pointTab pk1_18_0_0_0_pointRun]
  decide +kernel

private def pk1_18_0_0_0_chTabList : List Mass := [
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
  ![5317634892895, 478929049280, 75115385728, 3678594777],
  ![9249354965952, 878363030440, 177297772032, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![10904831567280, 915941416170, 185884173216, 4785081920],
  ![20475268972488, 1638160559988, 392483539008, 4785081920],
  ![21760527047778, 1647747098721, 404295719661, 4785081920],
  ![67598155819000, 1647747098721, 404295719661, 4785081920]
]
private def pk1_18_0_0_0_chTab (i : ℕ) : Mass := pk1_18_0_0_0_chTabList.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk1_18_0_0_0.chargedWeight i k = pk1_18_0_0_0_chTab i k :=
  running_eq_table 21 pk1_18_0_0_0.chargedWeight pk1_18_0_0_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk1_18_0_0_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 182459, 844473, [(182459, 112045262306), (117713, 0), (56756, 1157058636), (50105, 0), (34278, 0), (19822, 79330281702), (19822, 0), (19822, 22304969416), (13051, 0), (8276, 64508017716), (8276, 135521761220), (8276, 0), (8276, 0), (7557, 64061698284), (7557, 0), (5118, 399433981160), (5118, 37578385730), (5118, 0), (5059, 722219143818), (5059, 9586538733), ((20335942 / 4205 : ℚ), 0)], [(844473, 29197348547), (625392, 0), (577589, 0), (397270, 0), (242880, 0), (174056, 3911315109), (174056, 0), (169372, 8871124024), (108915, 0), (83391, 0), (83391, 33135598048), (83391, 0), (83391, 0), (66077, 0), (66077, 0), (47921, 102182386304), (47921, 8586401184), (47921, 0), (46810, 206599365792), (46810, 11812180653), ((161698350 / 3721 : ℚ), 0)]⟩
private def pk1_18_0_0_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk1_18_0_0_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨219081, (69529378556592764317 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨266884, (113750691451011839389 / 925074009882624 : ℚ), 112045262306⟩,
  ⟨447203, (158416238997571082917 / 925074009882624 : ℚ), 214837572060⟩,
  ⟨601593, 174183, (395386807641246758005 / 1188249132 : ℚ)⟩,
  ⟨670417, 174183, (459054101297408472181 / 1188249132 : ℚ)⟩,
  ⟨675101, 174183, (463387147959698682997 / 1188249132 : ℚ)⟩,
  ⟨735558, 174902, (518649219162066875509 / 1188249132 : ℚ)⟩,
  ⟨761082, 174902, (542260808190310970485 / 1188249132 : ℚ)⟩,
  ⟨778396, 174902, (558277539597418722421 / 1188249132 : ℚ)⟩,
  ⟨796552, 177341, (572816927810743923829 / 1188249132 : ℚ)⟩,
  ⟨797663, 177341, (573844685035723519093 / 1188249132 : ℚ)⟩,
  ⟨(2980585683 / 3721 : ℚ), 177341, (2146822532284118767220893 / 4421475020172 : ℚ)⟩,
  ⟨844473, 177341, (617147399438329148533 / 1188249132 : ℚ)⟩
]
private theorem pk1_18_0_0_0_pointwise : pk1_18_0_0_0.Pointwise :=
  pointwise_of_checked pk1_18_0_0_0 pk1_18_0_0_0_chTab pk1_18_0_0_0_chRun pk1_18_0_0_0_frame pk1_18_0_0_0_v0 pk1_18_0_0_0_rest 125255414020646072
    (by decide +kernel) (by decide +kernel) (by rw [pk1_18_0_0_0_seedLimit_eq]; decide +kernel)

private theorem pk1_18_0_0_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk1_18_0_0_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk1_18_0_0_0.movingShape j) (WideData.reserve j) true k) ≤
      pk1_18_0_0_0.history (i.val + 1) k := by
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

theorem pk1_18_0_0_0_valid : pk1_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk1_18_0_0_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_0_0_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk1_18_0_0_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk1_18_0_0_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk1_18_0_0_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk1_18_0_0_0

end
end Koala6972.Band2283.WideProfiles
