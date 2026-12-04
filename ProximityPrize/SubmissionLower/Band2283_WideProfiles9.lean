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

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨506, 701, 157, 8040⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14579, 170654, 781485, 4042720],
    ![11919, 147737, 664325, 3654180],
    ![5723, 71289, 664325, 3654180],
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
  degreeRates := [332744081, 280496713, 180949332, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1034465, 1289988, 2100053, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 167489607985227900
  prefixCap := 169224495175673281
  degCap := 302
  widCap := 3970

private def pk2_29_29_29_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8040, 544, 157, 0],
  ![8040, 544, 157, 0],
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
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := pk2_29_29_29_0_seedTabList.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k :=
  running_eq_table 21 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = 626210246 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]
  decide +kernel

private def pk2_29_29_29_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8040, 701],
  ![0, 0, 8040, 701],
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
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := pk2_29_29_29_0_pointTabList.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k :=
  running_eq_table 21 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]
  decide +kernel

private def pk2_29_29_29_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2675262411240, 189329878664, 52240820717, 162411005],
  ![2675262411240, 189329878664, 52240820717, 202528116],
  ![2675262411240, 189329878664, 52240820717, 329708321],
  ![2675262411240, 189329878664, 52240820717, 663269893],
  ![2675262411240, 189329878664, 52240820717, 913907205],
  ![2675262411240, 189329878664, 52240820717, 1581930116],
  ![2675262411240, 189329878664, 52240820717, 1581930116],
  ![2675262411240, 189329878664, 52240820717, 1675237200],
  ![2675262411240, 189329878664, 52240820717, 2182040176],
  ![2675262411240, 296472287628, 52240820717, 2677067888],
  ![2675262411240, 339345711980, 59811312320, 3611125120],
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
private def pk2_29_29_29_0_chTab (i : ℕ) : Mass := pk2_29_29_29_0_chTabList.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pk2_29_29_29_0.chargedWeight i k = pk2_29_29_29_0_chTab i k :=
  running_eq_table 21 pk2_29_29_29_0.chargedWeight pk2_29_29_29_0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pk2_29_29_29_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 189329878664), (147737, 0), (71289, 0), (39189, 0), (26836, 0), (15560, 0), (15560, 0), (15560, 0), (10725, 0), (6806, 107142408964), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(781485, 52240820717), (664325, 0), (664325, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 0), (107335, 0), (68767, 0), (68767, 7570491603), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def pk2_29_29_29_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def pk2_29_29_29_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨117160, 0, (108382596075162662005 / 1188249132 : ℚ)⟩,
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
private theorem pk2_29_29_29_0_pointwise : pk2_29_29_29_0.Pointwise :=
  pointwise_of_checked pk2_29_29_29_0 pk2_29_29_29_0_chTab pk2_29_29_29_0_chRun pk2_29_29_29_0_frame pk2_29_29_29_0_v0 pk2_29_29_29_0_rest 105673641715204158
    (by decide +kernel) (by decide +kernel) (by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel)

private theorem pk2_29_29_29_0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk2_29_29_29_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk2_29_29_29_0.movingShape j) (WideData.reserve j) true k) ≤
      pk2_29_29_29_0.history (i.val + 1) k := by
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

theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk2_29_29_29_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [pk2_29_29_29_0_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := pk2_29_29_29_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk2_29_29_29_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk2_29_29_29_0

section Prof_h1p_raw_hvy
def h1p_raw_hvy : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨400, 558, 120, 6500⟩, ⟨506, 701, 157, 7705⟩, ⟨1200, 1673, 368, 14760⟩, ⟨2387, 3322, 747, 33049⟩]
  historyTable := [
    ![14579, 178974, 825165, 4485760],
    ![9321, 116290, 625392, 3305124],
    ![4476, 56105, 579437, 3228875],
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
  degreeRates := [272173912, 186568560, 155980309, 103257233, 72753136, 86127332, 86127332, 94965429, 70574930, 57600861, 87248730, 91182485, 86067930, 87305522, 71577785, 107628172, 116927654, 110420460, 159918738, 164084400, 168106066]
  heightRates := [1332562, 2032298, 2467235, 3816852, 5506825, 4617743, 4617743, 4166779, 5679928, 7004863, 4553677, 4355327, 4621270, 4550814, 5600230, 3660040, 3349102, 3563117, 2401760, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1498812962382, 367713140400, 5387578880]
  lossCap := 166847531550674027
  prefixCap := 168675450399762340
  degCap := 302
  widCap := 4306

private def h1p_raw_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6500, 438, 120, 0],
  ![6500, 438, 120, 0],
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
  ![99147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def h1p_raw_hvy_seedTab (i : ℕ) : Mass := h1p_raw_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_raw_hvy.cutWeight 0) i k = h1p_raw_hvy_seedTab i k :=
  running_eq_table 21 (h1p_raw_hvy.cutWeight 0) h1p_raw_hvy_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_raw_hvy_seedLimit_eq : h1p_raw_hvy.seedLimit = 610315526 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_raw_hvy.cutWeight 0) h1p_raw_hvy.history h1p_raw_hvy_seedTab h1p_raw_hvy_seedRun]
  decide +kernel

private def h1p_raw_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6500, 558],
  ![0, 0, 6500, 558],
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
  ![0, 0, 99147, 10038],
  ![0, 0, 391000, 10038]
]
private def h1p_raw_hvy_pointTab (i : ℕ) : Mass := h1p_raw_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_raw_hvy.cutWeight 2) i k = h1p_raw_hvy_pointTab i k :=
  running_eq_table 21 (h1p_raw_hvy.cutWeight 2) h1p_raw_hvy_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_raw_hvy_pointLimit_eq : h1p_raw_hvy.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_raw_hvy.cutWeight 2) (fun _ => h1p_raw_hvy.initialMass) h1p_raw_hvy_pointTab h1p_raw_hvy_pointRun]
  decide +kernel

private def h1p_raw_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1769130428000, 127873826456, 32660869440, 159907440],
  ![1769130428000, 127873826456, 32660869440, 243875760],
  ![1769130428000, 127873826456, 32660869440, 387355895],
  ![1769130428000, 127873826456, 32660869440, 599245764],
  ![1769130428000, 127873826456, 32660869440, 864571525],
  ![1769130428000, 164865956846, 32660869440, 1449971302],
  ![1769130428000, 164865956846, 32660869440, 1449971302],
  ![1769130428000, 185431542885, 34947277872, 1533374672],
  ![1769130428000, 185431542885, 34947277872, 2090213504],
  ![1773991317078, 290904894279, 34947277872, 2577789584],
  ![2575582509600, 362143730340, 64215065280, 3351506272],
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
private def h1p_raw_hvy_chTab (i : ℕ) : Mass := h1p_raw_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_raw_hvy.chargedWeight i k = h1p_raw_hvy_chTab i k :=
  running_eq_table 21 h1p_raw_hvy.chargedWeight h1p_raw_hvy_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_raw_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 127873826456), (116290, 0), (56105, 0), (42317, 0), (28969, 0), (16781, 36992130390), (16781, 0), (16781, 20565586039), (11394, 0), (7229, 105473351394), (7229, 71238836061), (7229, 38884221755), (7229, 0), (6531, 79789808625), (6531, 0), (4603, 297090058720), (4603, 117801643450), (4603, 0), (4603, 569154121250), (4603, 33949378242), ((72433303 / 16820 : ℚ), 0)], [(825165, 32660869440), (625392, 0), (579437, 0), (335565, 0), (242880, 0), (147291, 0), (147291, 0), (144483, 2286408432), (107335, 0), (72975, 0), (72975, 29267787408), (72975, 2895243680), (72975, 0), (59946, 0), (59946, 0), (44681, 91318360224), (44681, 16261245892), (44681, 0), (43991, 178410658428), (43991, 14612566896), ((20508367 / 512 : ℚ), 0)]⟩
private def h1p_raw_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_raw_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (32859771961735242325 / 925074009882624 : ℚ), 127873826456⟩,
  ⟨245728, (75371548085891228245 / 925074009882624 : ℚ), 127873826456⟩,
  ⟨489600, 171745, (294040324488555885685 / 1188249132 : ℚ)⟩,
  ⟨582285, 171745, (379780809094526891125 / 1188249132 : ℚ)⟩,
  ⟨677874, 171745, (468207708625197036661 / 1188249132 : ℚ)⟩,
  ⟨680682, 171745, (470805316444947444853 / 1188249132 : ℚ)⟩,
  ⟨717830, 172443, (504524264105169089653 / 1188249132 : ℚ)⟩,
  ⟨752190, 172443, (536309807084736050293 / 1188249132 : ℚ)⟩,
  ⟨765219, 172443, (548362596359496758389 / 1188249132 : ℚ)⟩,
  ⟨780484, 172443, (562483851120355013749 / 1188249132 : ℚ)⟩,
  ⟨781174, 172443, (563122152187174024309 / 1188249132 : ℚ)⟩,
  ⟨(401976113 / 512 : ℚ), 172443, (566762869485540693109 / 1188249132 : ℚ)⟩,
  ⟨825165, 174371, (602033540264866837621 / 1188249132 : ℚ)⟩
]
private theorem h1p_raw_hvy_pointwise : h1p_raw_hvy.Pointwise :=
  pointwise_of_checked h1p_raw_hvy h1p_raw_hvy_chTab h1p_raw_hvy_chRun h1p_raw_hvy_frame h1p_raw_hvy_v0 h1p_raw_hvy_rest 117328802635557677
    (by decide +kernel) (by decide +kernel) (by rw [h1p_raw_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_raw_hvy_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_raw_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_raw_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_raw_hvy.history (i.val + 1) k := by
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

theorem h1p_raw_hvy_valid : h1p_raw_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_raw_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_raw_hvy_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_raw_hvy_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_raw_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_raw_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_raw_hvy

section Prof_h1p_raw_dp
def h1p_raw_dp : Profile where
  helperShape := ![⟨325, 453, 98, 6571⟩, ⟨400, 558, 120, 5653⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14579, 178974, 825165, 4485760],
    ![9321, 108244, 625392, 3305124],
    ![4476, 52246, 540051, 2808128],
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
  degreeRates := [259825499, 175149525, 142827523, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1395728, 2169984, 2707715, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 160230552575321049
  prefixCap := 162058471424409362
  degCap := 302
  widCap := 3970

private def h1p_raw_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5653, 438, 120, 0],
  ![5653, 438, 120, 0],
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
private def h1p_raw_dp_seedTab (i : ℕ) : Mass := h1p_raw_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_raw_dp.cutWeight 0) i k = h1p_raw_dp_seedTab i k :=
  running_eq_table 21 (h1p_raw_dp.cutWeight 0) h1p_raw_dp_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_raw_dp_seedLimit_eq : h1p_raw_dp.seedLimit = 585122960 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_raw_dp.cutWeight 0) h1p_raw_dp.history h1p_raw_dp_seedTab h1p_raw_dp_seedRun]
  decide +kernel

private def h1p_raw_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5653, 558],
  ![0, 0, 5653, 558],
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
private def h1p_raw_dp_pointTab (i : ℕ) : Mass := h1p_raw_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_raw_dp.cutWeight 2) i k = h1p_raw_dp_pointTab i k :=
  running_eq_table 21 (h1p_raw_dp.cutWeight 2) h1p_raw_dp_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_raw_dp_pointLimit_eq : h1p_raw_dp.pointLimit = 367667573880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_raw_dp.cutWeight 2) (fun _ => h1p_raw_dp.initialMass) h1p_raw_dp_pointTab h1p_raw_dp_pointRun]
  decide +kernel

private def h1p_raw_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1468793545847, 121693618946, 31179059880, 167487360],
  ![1468793545847, 121693618946, 31179059880, 260398080],
  ![1468793545847, 121693618946, 31179059880, 425111255],
  ![1468793545847, 121693618946, 31179059880, 663269893],
  ![1468793545847, 121693618946, 31179059880, 913907205],
  ![1468793545847, 152885164468, 31179059880, 1581930116],
  ![1468793545847, 152885164468, 31179059880, 1581930116],
  ![1468793545847, 172925224185, 32117763776, 1675237200],
  ![1468793545847, 172925224185, 32117763776, 2182040176],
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
private def h1p_raw_dp_chTab (i : ℕ) : Mass := h1p_raw_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_raw_dp.chargedWeight i k = h1p_raw_dp_chTab i k :=
  running_eq_table 21 h1p_raw_dp.chargedWeight h1p_raw_dp_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_raw_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 178974, 825165, [(178974, 121693618946), (108244, 0), (52246, 0), (39189, 0), (26836, 0), (15560, 31191545522), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(825165, 31179059880), (625392, 0), (540051, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 938703896), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def h1p_raw_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_raw_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨199773, (40203398171072623645 / 925074009882624 : ℚ), 121693618946⟩,
  ⟨285114, (119150139248465638429 / 925074009882624 : ℚ), 121693618946⟩,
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
private theorem h1p_raw_dp_pointwise : h1p_raw_dp.Pointwise :=
  pointwise_of_checked h1p_raw_dp h1p_raw_dp_chTab h1p_raw_dp_chRun h1p_raw_dp_frame h1p_raw_dp_v0 h1p_raw_dp_rest 115248316552427752
    (by decide +kernel) (by decide +kernel) (by rw [h1p_raw_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_raw_dp_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_raw_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_raw_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_raw_dp.history (i.val + 1) k := by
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

theorem h1p_raw_dp_valid : h1p_raw_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_raw_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_raw_dp_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_raw_dp_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_raw_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_raw_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_raw_dp

section Prof_h1p_na_hvy
def h1p_na_hvy : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨400, 558, 120, 6500⟩, ⟨506, 701, 157, 7705⟩, ⟨1200, 1673, 368, 14760⟩, ⟨2387, 3322, 747, 33049⟩]
  historyTable := [
    ![14579, 176554, 812460, 4356895],
    ![9321, 116290, 625392, 3305124],
    ![4476, 56105, 579437, 3228875],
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
  degreeRates := [269589352, 186568560, 155980309, 103257233, 72753136, 86127332, 86127332, 94965429, 70574930, 57600861, 87248730, 91182485, 86067930, 87305522, 71577785, 107628172, 116927654, 110420460, 159918738, 164084400, 168106066]
  heightRates := [1345783, 2032298, 2467235, 3816852, 5506825, 4617743, 4617743, 4166779, 5679928, 7004863, 4553677, 4355327, 4621270, 4550814, 5600230, 3660040, 3349102, 3563117, 2401760, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1498812962382, 367713140400, 5387578880]
  lossCap := 163765716886786336
  prefixCap := 165566558849299944
  degCap := 302
  widCap := 4306

private def h1p_na_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6500, 438, 120, 0],
  ![6500, 438, 120, 0],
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
  ![99147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def h1p_na_hvy_seedTab (i : ℕ) : Mass := h1p_na_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_na_hvy.cutWeight 0) i k = h1p_na_hvy_seedTab i k :=
  running_eq_table 21 (h1p_na_hvy.cutWeight 0) h1p_na_hvy_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_na_hvy_seedLimit_eq : h1p_na_hvy.seedLimit = 607730966 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_na_hvy.cutWeight 0) h1p_na_hvy.history h1p_na_hvy_seedTab h1p_na_hvy_seedRun]
  decide +kernel

private def h1p_na_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6500, 558],
  ![0, 0, 6500, 558],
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
  ![0, 0, 99147, 10038],
  ![0, 0, 391000, 10038]
]
private def h1p_na_hvy_pointTab (i : ℕ) : Mass := h1p_na_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_na_hvy.cutWeight 2) i k = h1p_na_hvy_pointTab i k :=
  running_eq_table 21 (h1p_na_hvy.cutWeight 2) h1p_na_hvy_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_na_hvy_pointLimit_eq : h1p_na_hvy.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_na_hvy.cutWeight 2) (fun _ => h1p_na_hvy.initialMass) h1p_na_hvy_pointTab h1p_na_hvy_pointRun]
  decide +kernel

private def h1p_na_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1752330788000, 126827725676, 32350722240, 161493960],
  ![1752330788000, 126827725676, 32350722240, 243875760],
  ![1752330788000, 126827725676, 32350722240, 387355895],
  ![1752330788000, 126827725676, 32350722240, 599245764],
  ![1752330788000, 126827725676, 32350722240, 864571525],
  ![1752330788000, 164865956846, 32350722240, 1449971302],
  ![1752330788000, 164865956846, 32350722240, 1449971302],
  ![1752330788000, 185431542885, 34947277872, 1533374672],
  ![1752330788000, 185431542885, 34947277872, 2090213504],
  ![1773991317078, 290904894279, 34947277872, 2577789584],
  ![2575582509600, 362143730340, 64215065280, 3351506272],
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
private def h1p_na_hvy_chTab (i : ℕ) : Mass := h1p_na_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_na_hvy.chargedWeight i k = h1p_na_hvy_chTab i k :=
  running_eq_table 21 h1p_na_hvy.chargedWeight h1p_na_hvy_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_na_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 126827725676), (116290, 0), (56105, 0), (42317, 0), (28969, 0), (16781, 38038231170), (16781, 0), (16781, 20565586039), (11394, 0), (7229, 105473351394), (7229, 71238836061), (7229, 38884221755), (7229, 0), (6531, 79789808625), (6531, 0), (4603, 297090058720), (4603, 117801643450), (4603, 0), (4603, 569154121250), (4603, 33949378242), ((72433303 / 16820 : ℚ), 0)], [(812460, 32350722240), (625392, 0), (579437, 0), (335565, 0), (242880, 0), (147291, 0), (147291, 0), (144483, 2596555632), (107335, 0), (72975, 0), (72975, 29267787408), (72975, 2895243680), (72975, 0), (59946, 0), (59946, 0), (44681, 91318360224), (44681, 16261245892), (44681, 0), (43991, 178410658428), (43991, 14612566896), ((20508367 / 512 : ℚ), 0)]⟩
private def h1p_na_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_na_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (22349735009996027365 / 925074009882624 : ℚ), 126827725676⟩,
  ⟨233023, (64861511134152013285 / 925074009882624 : ℚ), 126827725676⟩,
  ⟨476895, 169325, (284525938296913097845 / 1188249132 : ℚ)⟩,
  ⟨569580, 169325, (370266422902884103285 / 1188249132 : ℚ)⟩,
  ⟨665169, 169325, (458693322433554248821 / 1188249132 : ℚ)⟩,
  ⟨667977, 169325, (461290930253304657013 / 1188249132 : ℚ)⟩,
  ⟨705125, 170023, (495009877913526301813 / 1188249132 : ℚ)⟩,
  ⟨739485, 170023, (526795420893093262453 / 1188249132 : ℚ)⟩,
  ⟨752514, 170023, (538848210167853970549 / 1188249132 : ℚ)⟩,
  ⟨767779, 170023, (552969464928712225909 / 1188249132 : ℚ)⟩,
  ⟨768469, 170023, (553607765995531236469 / 1188249132 : ℚ)⟩,
  ⟨(395471153 / 512 : ℚ), 170023, (557248483293897905269 / 1188249132 : ℚ)⟩,
  ⟨812460, 171951, (592519154073224049781 / 1188249132 : ℚ)⟩
]
private theorem h1p_na_hvy_pointwise : h1p_na_hvy.Pointwise :=
  pointwise_of_checked h1p_na_hvy h1p_na_hvy_chTab h1p_na_hvy_chRun h1p_na_hvy_frame h1p_na_hvy_v0 h1p_na_hvy_rest 114499222391463226
    (by decide +kernel) (by decide +kernel) (by rw [h1p_na_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_na_hvy_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_na_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_na_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_na_hvy.history (i.val + 1) k := by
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

theorem h1p_na_hvy_valid : h1p_na_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_na_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_na_hvy_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_na_hvy_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_na_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_na_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_na_hvy

section Prof_h1p_na_dp
def h1p_na_dp : Profile where
  helperShape := ![⟨325, 453, 98, 5966⟩, ⟨400, 558, 120, 5653⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14579, 176554, 812460, 4356895],
    ![9321, 108244, 625392, 3305124],
    ![4476, 52246, 540051, 2808128],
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
  degreeRates := [257240939, 175149525, 142827523, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1408949, 2169984, 2707715, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 157170000319779344
  prefixCap := 158970842282292952
  degCap := 302
  widCap := 3970

private def h1p_na_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5653, 438, 120, 0],
  ![5653, 438, 120, 0],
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
private def h1p_na_dp_seedTab (i : ℕ) : Mass := h1p_na_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_na_dp.cutWeight 0) i k = h1p_na_dp_seedTab i k :=
  running_eq_table 21 (h1p_na_dp.cutWeight 0) h1p_na_dp_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_na_dp_seedLimit_eq : h1p_na_dp.seedLimit = 582538400 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_na_dp.cutWeight 0) h1p_na_dp.history h1p_na_dp_seedTab h1p_na_dp_seedRun]
  decide +kernel

private def h1p_na_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5653, 558],
  ![0, 0, 5653, 558],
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
private def h1p_na_dp_pointTab (i : ℕ) : Mass := h1p_na_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_na_dp.cutWeight 2) i k = h1p_na_dp_pointTab i k :=
  running_eq_table 21 (h1p_na_dp.cutWeight 2) h1p_na_dp_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_na_dp_pointLimit_eq : h1p_na_dp.pointLimit = 361406372010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_na_dp.cutWeight 2) (fun _ => h1p_na_dp.initialMass) h1p_na_dp_pointTab h1p_na_dp_pointRun]
  decide +kernel

private def h1p_na_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1454183028167, 120636319979, 30868912680, 169073880],
  ![1454183028167, 120636319979, 30868912680, 260398080],
  ![1454183028167, 120636319979, 30868912680, 425111255],
  ![1454183028167, 120636319979, 30868912680, 663269893],
  ![1454183028167, 120636319979, 30868912680, 913907205],
  ![1454183028167, 152885164468, 30868912680, 1581930116],
  ![1454183028167, 152885164468, 30868912680, 1581930116],
  ![1454183028167, 172925224185, 32117763776, 1675237200],
  ![1454183028167, 172925224185, 32117763776, 2182040176],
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
private def h1p_na_dp_chTab (i : ℕ) : Mass := h1p_na_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_na_dp.chargedWeight i k = h1p_na_dp_chTab i k :=
  running_eq_table 21 h1p_na_dp.chargedWeight h1p_na_dp_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_na_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 176554, 812460, [(176554, 120636319979), (108244, 0), (52246, 0), (39189, 0), (26836, 0), (15560, 32248844489), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(812460, 30868912680), (625392, 0), (540051, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 1248851096), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def h1p_na_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_na_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨187068, (29706667455316132369 / 925074009882624 : ℚ), 120636319979⟩,
  ⟨272409, (108653408532709147153 / 925074009882624 : ℚ), 120636319979⟩,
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
private theorem h1p_na_dp_pointwise : h1p_na_dp.Pointwise :=
  pointwise_of_checked h1p_na_dp h1p_na_dp_chTab h1p_na_dp_chRun h1p_na_dp_frame h1p_na_dp_v0 h1p_na_dp_rest 112410575161412247
    (by decide +kernel) (by decide +kernel) (by rw [h1p_na_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_na_dp_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_na_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_na_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_na_dp.history (i.val + 1) k := by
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

theorem h1p_na_dp_valid : h1p_na_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_na_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_na_dp_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_na_dp_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_na_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_na_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_na_dp

section Prof_h1p_hvy_hvy
def h1p_hvy_hvy : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨400, 558, 120, 6500⟩, ⟨506, 701, 157, 7705⟩, ⟨1200, 1673, 368, 14760⟩, ⟨2387, 3322, 747, 33049⟩]
  historyTable := [
    ![14579, 172554, 791460, 4143895],
    ![9321, 116290, 625392, 3305124],
    ![4476, 56105, 579437, 3228875],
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
  degreeRates := [265317352, 186568560, 155980309, 103257233, 72753136, 86127332, 86127332, 94965429, 70574930, 57600861, 87248730, 91182485, 86067930, 87305522, 71577785, 107628172, 116927654, 110420460, 159918738, 164084400, 168106066]
  heightRates := [1367635, 2032298, 2467235, 3816852, 5506825, 4617743, 4617743, 4166779, 5679928, 7004863, 4553677, 4355327, 4621270, 4550814, 5600230, 3660040, 3349102, 3563117, 2401760, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1498812962382, 367713140400, 5387578880]
  lossCap := 158765876175345590
  prefixCap := 160521962953438198
  degCap := 302
  widCap := 4306

private def h1p_hvy_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6500, 438, 120, 0],
  ![6500, 438, 120, 0],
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
  ![99147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def h1p_hvy_hvy_seedTab (i : ℕ) : Mass := h1p_hvy_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_hvy.cutWeight 0) i k = h1p_hvy_hvy_seedTab i k :=
  running_eq_table 21 (h1p_hvy_hvy.cutWeight 0) h1p_hvy_hvy_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_hvy_hvy_seedLimit_eq : h1p_hvy_hvy.seedLimit = 603458966 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_hvy_hvy.cutWeight 0) h1p_hvy_hvy.history h1p_hvy_hvy_seedTab h1p_hvy_hvy_seedRun]
  decide +kernel

private def h1p_hvy_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6500, 558],
  ![0, 0, 6500, 558],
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
  ![0, 0, 99147, 10038],
  ![0, 0, 391000, 10038]
]
private def h1p_hvy_hvy_pointTab (i : ℕ) : Mass := h1p_hvy_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_hvy.cutWeight 2) i k = h1p_hvy_hvy_pointTab i k :=
  running_eq_table 21 (h1p_hvy_hvy.cutWeight 2) h1p_hvy_hvy_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_hvy_hvy_pointLimit_eq : h1p_hvy_hvy.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_hvy_hvy.cutWeight 2) (fun _ => h1p_hvy_hvy.initialMass) h1p_hvy_hvy_pointTab h1p_hvy_hvy_pointRun]
  decide +kernel

private def h1p_hvy_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1724562788000, 125098627676, 31838082240, 164116200],
  ![1724562788000, 125098627676, 31838082240, 243875760],
  ![1724562788000, 125098627676, 31838082240, 387355895],
  ![1724562788000, 125098627676, 31838082240, 599245764],
  ![1724562788000, 125098627676, 31838082240, 864571525],
  ![1724562788000, 164865956846, 31838082240, 1449971302],
  ![1724562788000, 164865956846, 31838082240, 1449971302],
  ![1724562788000, 185431542885, 34947277872, 1533374672],
  ![1724562788000, 185431542885, 34947277872, 2090213504],
  ![1773991317078, 290904894279, 34947277872, 2577789584],
  ![2575582509600, 362143730340, 64215065280, 3351506272],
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
private def h1p_hvy_hvy_chTab (i : ℕ) : Mass := h1p_hvy_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_hvy_hvy.chargedWeight i k = h1p_hvy_hvy_chTab i k :=
  running_eq_table 21 h1p_hvy_hvy.chargedWeight h1p_hvy_hvy_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_hvy_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 125098627676), (116290, 0), (56105, 0), (42317, 0), (28969, 0), (16781, 39767329170), (16781, 0), (16781, 20565586039), (11394, 0), (7229, 105473351394), (7229, 71238836061), (7229, 38884221755), (7229, 0), (6531, 79789808625), (6531, 0), (4603, 297090058720), (4603, 117801643450), (4603, 0), (4603, 569154121250), (4603, 33949378242), ((72433303 / 16820 : ℚ), 0)], [(791460, 31838082240), (625392, 0), (579437, 0), (335565, 0), (242880, 0), (147291, 0), (147291, 0), (144483, 3109195632), (107335, 0), (72975, 0), (72975, 29267787408), (72975, 2895243680), (72975, 0), (59946, 0), (59946, 0), (44681, 91318360224), (44681, 16261245892), (44681, 0), (43991, 178410658428), (43991, 14612566896), ((20508367 / 512 : ℚ), 0)]⟩
private def h1p_hvy_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_hvy_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (4977780000103859365 / 925074009882624 : ℚ), 125098627676⟩,
  ⟨212023, (47489556124259845285 / 925074009882624 : ℚ), 125098627676⟩,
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
private theorem h1p_hvy_hvy_pointwise : h1p_hvy_hvy.Pointwise :=
  pointwise_of_checked h1p_hvy_hvy h1p_hvy_hvy_chTab h1p_hvy_hvy_chRun h1p_hvy_hvy_frame h1p_hvy_hvy_v0 h1p_hvy_hvy_rest 109917194654907440
    (by decide +kernel) (by decide +kernel) (by rw [h1p_hvy_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_hvy_hvy_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_hvy_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_hvy_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_hvy_hvy.history (i.val + 1) k := by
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

theorem h1p_hvy_hvy_valid : h1p_hvy_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_hvy_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_hvy_hvy_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_hvy_hvy_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_hvy_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_hvy_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_hvy_hvy

section Prof_h1p_hvy_dp
def h1p_hvy_dp : Profile where
  helperShape := ![⟨325, 453, 98, 4966⟩, ⟨400, 558, 120, 5653⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14579, 172554, 791460, 4143895],
    ![9321, 108244, 625392, 3305124],
    ![4476, 52246, 540051, 2808128],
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
  degreeRates := [252968939, 175149525, 142827523, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1430802, 2169984, 2707715, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 152205304185596055
  prefixCap := 153961390963688663
  degCap := 302
  widCap := 3970

private def h1p_hvy_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5653, 438, 120, 0],
  ![5653, 438, 120, 0],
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
private def h1p_hvy_dp_seedTab (i : ℕ) : Mass := h1p_hvy_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_dp.cutWeight 0) i k = h1p_hvy_dp_seedTab i k :=
  running_eq_table 21 (h1p_hvy_dp.cutWeight 0) h1p_hvy_dp_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_hvy_dp_seedLimit_eq : h1p_hvy_dp.seedLimit = 578266400 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_hvy_dp.cutWeight 0) h1p_hvy_dp.history h1p_hvy_dp_seedTab h1p_hvy_dp_seedRun]
  decide +kernel

private def h1p_hvy_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5653, 558],
  ![0, 0, 5653, 558],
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
private def h1p_hvy_dp_pointTab (i : ℕ) : Mass := h1p_hvy_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_dp.cutWeight 2) i k = h1p_hvy_dp_pointTab i k :=
  running_eq_table 21 (h1p_hvy_dp.cutWeight 2) h1p_hvy_dp_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_hvy_dp_pointLimit_eq : h1p_hvy_dp.pointLimit = 351057278010 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_hvy_dp.cutWeight 2) (fun _ => h1p_hvy_dp.initialMass) h1p_hvy_dp_pointTab h1p_hvy_dp_pointRun]
  decide +kernel

private def h1p_hvy_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1430033412167, 118888718988, 30356272680, 171696240],
  ![1430033412167, 118888718988, 30356272680, 260398080],
  ![1430033412167, 118888718988, 30356272680, 425111255],
  ![1430033412167, 118888718988, 30356272680, 663269893],
  ![1430033412167, 118888718988, 30356272680, 913907205],
  ![1430033412167, 152885164468, 30356272680, 1581930116],
  ![1430033412167, 152885164468, 30356272680, 1581930116],
  ![1430033412167, 172925224185, 32117763776, 1675237200],
  ![1430033412167, 172925224185, 32117763776, 2182040176],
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
private def h1p_hvy_dp_chTab (i : ℕ) : Mass := h1p_hvy_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_hvy_dp.chargedWeight i k = h1p_hvy_dp_chTab i k :=
  running_eq_table 21 h1p_hvy_dp.chargedWeight h1p_hvy_dp_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_hvy_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 172554, 791460, [(172554, 118888718988), (108244, 0), (52246, 0), (39189, 0), (26836, 0), (15560, 33996445480), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(791460, 30356272680), (625392, 0), (540051, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 1761491096), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def h1p_hvy_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_hvy_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨166068, (12356698608419118181 / 925074009882624 : ℚ), 118888718988⟩,
  ⟨251409, (91303439685812132965 / 925074009882624 : ℚ), 118888718988⟩,
  ⟨480677, 165748, (291333557935639327861 / 1188249132 : ℚ)⟩,
  ⟨548580, 165748, (354148858428699145333 / 1188249132 : ℚ)⟩,
  ⟨652152, 165748, (449960623780262278261 / 1188249132 : ℚ)⟩,
  ⟨656973, 165748, (454420405581906408565 / 1188249132 : ℚ)⟩,
  ⟨684125, 166438, (478899714031420404853 / 1188249132 : ℚ)⟩,
  ⟨722693, 166438, (514577968444573447285 / 1188249132 : ℚ)⟩,
  ⟨734486, 166438, (525487366243119232117 / 1188249132 : ℚ)⟩,
  ⟨749347, 166438, (539234891103984907381 / 1188249132 : ℚ)⟩,
  ⟨(5245024005 / 6962 : ℚ), 166438, (1890060158006242034223853 / 4136295228492 : ℚ)⟩,
  ⟨791460, 168277, (576491321777997706357 / 1188249132 : ℚ)⟩
]
private theorem h1p_hvy_dp_pointwise : h1p_hvy_dp.Pointwise :=
  pointwise_of_checked h1p_hvy_dp h1p_hvy_dp_chTab h1p_hvy_dp_chRun h1p_hvy_dp_frame h1p_hvy_dp_v0 h1p_hvy_dp_rest 107815057925813398
    (by decide +kernel) (by decide +kernel) (by rw [h1p_hvy_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_hvy_dp_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_hvy_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_hvy_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_hvy_dp.history (i.val + 1) k := by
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

theorem h1p_hvy_dp_valid : h1p_hvy_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_hvy_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_hvy_dp_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_hvy_dp_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_hvy_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_hvy_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_hvy_dp

section Prof_h1p_dp_hvy
def h1p_dp_hvy : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨400, 558, 120, 6500⟩, ⟨506, 701, 157, 7705⟩, ⟨1200, 1673, 368, 14760⟩, ⟨2387, 3322, 747, 33049⟩]
  historyTable := [
    ![14579, 170654, 781485, 4042720],
    ![9321, 116290, 625392, 3305124],
    ![4476, 56105, 579437, 3228875],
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
  degreeRates := [263288152, 186568560, 155980309, 103257233, 72753136, 86127332, 86127332, 94965429, 70574930, 57600861, 87248730, 91182485, 86067930, 87305522, 71577785, 107628172, 116927654, 110420460, 159918738, 164084400, 168106066]
  heightRates := [1378015, 2032298, 2467235, 3816852, 5506825, 4617743, 4617743, 4166779, 5679928, 7004863, 4553677, 4355327, 4621270, 4550814, 5600230, 3660040, 3349102, 3563117, 2401760, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1498812962382, 367713140400, 5387578880]
  lossCap := 156432015015195205
  prefixCap := 158166843080687838
  degCap := 302
  widCap := 4306

private def h1p_dp_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6500, 438, 120, 0],
  ![6500, 438, 120, 0],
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
  ![99147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def h1p_dp_hvy_seedTab (i : ℕ) : Mass := h1p_dp_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_dp_hvy.cutWeight 0) i k = h1p_dp_hvy_seedTab i k :=
  running_eq_table 21 (h1p_dp_hvy.cutWeight 0) h1p_dp_hvy_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_dp_hvy_seedLimit_eq : h1p_dp_hvy.seedLimit = 601429766 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_dp_hvy.cutWeight 0) h1p_dp_hvy.history h1p_dp_hvy_seedTab h1p_dp_hvy_seedRun]
  decide +kernel

private def h1p_dp_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6500, 558],
  ![0, 0, 6500, 558],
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
  ![0, 0, 99147, 10038],
  ![0, 0, 391000, 10038]
]
private def h1p_dp_hvy_pointTab (i : ℕ) : Mass := h1p_dp_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_dp_hvy.cutWeight 2) i k = h1p_dp_hvy_pointTab i k :=
  running_eq_table 21 (h1p_dp_hvy.cutWeight 2) h1p_dp_hvy_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_dp_hvy_pointLimit_eq : h1p_dp_hvy.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_dp_hvy.cutWeight 2) (fun _ => h1p_dp_hvy.initialMass) h1p_dp_hvy_pointTab h1p_dp_hvy_pointRun]
  decide +kernel

private def h1p_dp_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1711372988000, 124277308076, 31594578240, 165361800],
  ![1711372988000, 124277308076, 31594578240, 243875760],
  ![1711372988000, 124277308076, 31594578240, 387355895],
  ![1711372988000, 124277308076, 31594578240, 599245764],
  ![1711372988000, 124277308076, 31594578240, 864571525],
  ![1711372988000, 164865956846, 31594578240, 1449971302],
  ![1711372988000, 164865956846, 31594578240, 1449971302],
  ![1711372988000, 185431542885, 34947277872, 1533374672],
  ![1711372988000, 185431542885, 34947277872, 2090213504],
  ![1773991317078, 290904894279, 34947277872, 2577789584],
  ![2575582509600, 362143730340, 64215065280, 3351506272],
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
private def h1p_dp_hvy_chTab (i : ℕ) : Mass := h1p_dp_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_dp_hvy.chargedWeight i k = h1p_dp_hvy_chTab i k :=
  running_eq_table 21 h1p_dp_hvy.chargedWeight h1p_dp_hvy_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_dp_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 124277308076), (116290, 0), (56105, 0), (42317, 0), (28969, 0), (16781, 40588648770), (16781, 0), (16781, 20565586039), (11394, 0), (7229, 105473351394), (7229, 71238836061), (7229, 38884221755), (7229, 0), (6531, 79789808625), (6531, 0), (4603, 297090058720), (4603, 117801643450), (4603, 0), (4603, 569154121250), (4603, 33949378242), ((72433303 / 16820 : ℚ), 0)], [(781485, 31594578240), (625392, 0), (579437, 0), (335565, 0), (242880, 0), (147291, 0), (147291, 0), (144483, 3352699632), (107335, 0), (72975, 0), (72975, 29267787408), (72975, 2895243680), (72975, 0), (59946, 0), (59946, 0), (44681, 91318360224), (44681, 16261245892), (44681, 0), (43991, 178410658428), (43991, 14612566896), ((20508367 / 512 : ℚ), 0)]⟩
private def h1p_dp_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_dp_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, 0, (144398502501922862197 / 1188249132 : ℚ)⟩,
  ⟨202048, (39237875177475258085 / 925074009882624 : ℚ), 124277308076⟩,
  ⟨445920, 163425, (261329707499106301045 / 1188249132 : ℚ)⟩,
  ⟨538605, 163425, (347070192105077306485 / 1188249132 : ℚ)⟩,
  ⟨634194, 163425, (435497091635747452021 / 1188249132 : ℚ)⟩,
  ⟨637002, 163425, (438094699455497860213 / 1188249132 : ℚ)⟩,
  ⟨674150, 163425, (472459348774617576565 / 1188249132 : ℚ)⟩,
  ⟨708510, 164123, (503599190095286465653 / 1188249132 : ℚ)⟩,
  ⟨721539, 164123, (515651979370047173749 / 1188249132 : ℚ)⟩,
  ⟨736804, 164123, (529773234130905429109 / 1188249132 : ℚ)⟩,
  ⟨737494, 164123, (530411535197724439669 / 1188249132 : ℚ)⟩,
  ⟨(379611953 / 512 : ℚ), 164123, (534052252496091108469 / 1188249132 : ℚ)⟩,
  ⟨781485, 164123, (571106465966470952053 / 1188249132 : ℚ)⟩
]
private theorem h1p_dp_hvy_pointwise : h1p_dp_hvy.Pointwise :=
  pointwise_of_checked h1p_dp_hvy h1p_dp_hvy_chTab h1p_dp_hvy_chRun h1p_dp_hvy_frame h1p_dp_hvy_v0 h1p_dp_hvy_rest 107782185956343655
    (by decide +kernel) (by decide +kernel) (by rw [h1p_dp_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_dp_hvy_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_dp_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_dp_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_dp_hvy.history (i.val + 1) k := by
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

theorem h1p_dp_hvy_valid : h1p_dp_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_dp_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_dp_hvy_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_dp_hvy_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_dp_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_dp_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_dp_hvy

section Prof_h1p_dp_dp
def h1p_dp_dp : Profile where
  helperShape := ![⟨325, 453, 98, 4314⟩, ⟨400, 558, 120, 5653⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![14579, 170654, 781485, 4042720],
    ![9321, 108244, 625392, 3305124],
    ![4476, 52246, 540051, 2808128],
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
  degreeRates := [250939739, 175149525, 142827523, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1441182, 2169984, 2707715, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 149888136639692015
  prefixCap := 151622964705184648
  degCap := 302
  widCap := 3970

private def h1p_dp_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5653, 438, 120, 0],
  ![5653, 438, 120, 0],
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
private def h1p_dp_dp_seedTab (i : ℕ) : Mass := h1p_dp_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_dp_dp.cutWeight 0) i k = h1p_dp_dp_seedTab i k :=
  running_eq_table 21 (h1p_dp_dp.cutWeight 0) h1p_dp_dp_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_dp_dp_seedLimit_eq : h1p_dp_dp.seedLimit = 576237200 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_dp_dp.cutWeight 0) h1p_dp_dp.history h1p_dp_dp_seedTab h1p_dp_dp_seedRun]
  decide +kernel

private def h1p_dp_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5653, 558],
  ![0, 0, 5653, 558],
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
private def h1p_dp_dp_pointTab (i : ℕ) : Mass := h1p_dp_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_dp_dp.cutWeight 2) i k = h1p_dp_dp_pointTab i k :=
  running_eq_table 21 (h1p_dp_dp.cutWeight 2) h1p_dp_dp_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_dp_dp_pointLimit_eq : h1p_dp_dp.pointLimit = 346141458360 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_dp_dp.cutWeight 2) (fun _ => h1p_dp_dp.initialMass) h1p_dp_dp_pointTab h1p_dp_dp_pointRun]
  decide +kernel

private def h1p_dp_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1418562344567, 118058607528, 30112768680, 172941840],
  ![1418562344567, 118058607528, 30112768680, 260398080],
  ![1418562344567, 118058607528, 30112768680, 425111255],
  ![1418562344567, 118058607528, 30112768680, 663269893],
  ![1418562344567, 118058607528, 30112768680, 913907205],
  ![1418562344567, 152885164468, 30112768680, 1581930116],
  ![1418562344567, 152885164468, 30112768680, 1581930116],
  ![1418562344567, 172925224185, 32117763776, 1675237200],
  ![1418562344567, 172925224185, 32117763776, 2182040176],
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
private def h1p_dp_dp_chTab (i : ℕ) : Mass := h1p_dp_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_dp_dp.chargedWeight i k = h1p_dp_dp_chTab i k :=
  running_eq_table 21 h1p_dp_dp.chargedWeight h1p_dp_dp_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_dp_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 170654, 781485, [(170654, 118058607528), (108244, 0), (52246, 0), (39189, 0), (26836, 0), (15560, 34826556940), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(781485, 30112768680), (625392, 0), (540051, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 2004995096), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def h1p_dp_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_dp_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨156093, (4115464581648196501 / 925074009882624 : ℚ), 118058607528⟩,
  ⟨241434, (83062205659041211285 / 925074009882624 : ℚ), 118058607528⟩,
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
private theorem h1p_dp_dp_pointwise : h1p_dp_dp.Pointwise :=
  pointwise_of_checked h1p_dp_dp h1p_dp_dp_chTab h1p_dp_dp_chRun h1p_dp_dp_frame h1p_dp_dp_v0 h1p_dp_dp_rest 105673641715204158
    (by decide +kernel) (by decide +kernel) (by rw [h1p_dp_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_dp_dp_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_dp_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_dp_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_dp_dp.history (i.val + 1) k := by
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

theorem h1p_dp_dp_valid : h1p_dp_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_dp_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_dp_dp_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_dp_dp_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_dp_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_dp_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_dp_dp

section Prof_h1p_k0_hvy
def h1p_k0_hvy : Profile where
  helperShape := ![⟨400, 558, 120, 6571⟩, ⟨400, 558, 120, 6500⟩, ⟨506, 701, 157, 7705⟩, ⟨1200, 1673, 368, 14760⟩, ⟨2387, 3322, 747, 33049⟩]
  historyTable := [
    ![15243, 182382, 846039, 4485760],
    ![9321, 116290, 625392, 3305124],
    ![4476, 56105, 579437, 3228875],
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
  degreeRates := [280487496, 186568560, 155980309, 103257233, 72753136, 86127332, 86127332, 94965429, 70574930, 57600861, 87248730, 91182485, 86067930, 87305522, 71577785, 107628172, 116927654, 110420460, 159918738, 164084400, 168106066]
  heightRates := [1290035, 2032298, 2467235, 3816852, 5506825, 4617743, 4617743, 4166779, 5679928, 7004863, 4553677, 4355327, 4621270, 4550814, 5600230, 3660040, 3349102, 3563117, 2401760, 2332506, 2265646]
  retainedCredit := ![65729471806000, 1498812962382, 367713140400, 5387578880]
  lossCap := 173289022495945129
  prefixCap := 175161441574140071
  degCap := 302
  widCap := 4306

private def h1p_k0_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6500, 438, 120, 0],
  ![6500, 438, 120, 0],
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
  ![99147, 7830, 2241, 0],
  ![391000, 7830, 2241, 0]
]
private def h1p_k0_hvy_seedTab (i : ℕ) : Mass := h1p_k0_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_k0_hvy.cutWeight 0) i k = h1p_k0_hvy_seedTab i k :=
  running_eq_table 21 (h1p_k0_hvy.cutWeight 0) h1p_k0_hvy_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_k0_hvy_seedLimit_eq : h1p_k0_hvy.seedLimit = 618629110 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_k0_hvy.cutWeight 0) h1p_k0_hvy.history h1p_k0_hvy_seedTab h1p_k0_hvy_seedRun]
  decide +kernel

private def h1p_k0_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6500, 558],
  ![0, 0, 6500, 558],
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
  ![0, 0, 99147, 10038],
  ![0, 0, 391000, 10038]
]
private def h1p_k0_hvy_pointTab (i : ℕ) : Mass := h1p_k0_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_k0_hvy.cutWeight 2) i k = h1p_k0_hvy_pointTab i k :=
  running_eq_table 21 (h1p_k0_hvy.cutWeight 2) h1p_k0_hvy_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_k0_hvy_pointLimit_eq : h1p_k0_hvy.pointLimit = 375829307880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_k0_hvy.cutWeight 2) (fun _ => h1p_k0_hvy.initialMass) h1p_k0_hvy_pointTab h1p_k0_hvy_pointRun]
  decide +kernel

private def h1p_k0_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1823168724000, 131238750748, 33658499520, 154804200],
  ![1823168724000, 131238750748, 33658499520, 243875760],
  ![1823168724000, 131238750748, 33658499520, 387355895],
  ![1823168724000, 131238750748, 33658499520, 599245764],
  ![1823168724000, 131238750748, 33658499520, 864571525],
  ![1823168724000, 164865956846, 33658499520, 1449971302],
  ![1823168724000, 164865956846, 33658499520, 1449971302],
  ![1823168724000, 185431542885, 34947277872, 1533374672],
  ![1823168724000, 185431542885, 34947277872, 2090213504],
  ![1823168724000, 290904894279, 34947277872, 2577789584],
  ![2575582509600, 362143730340, 64215065280, 3351506272],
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
private def h1p_k0_hvy_chTab (i : ℕ) : Mass := h1p_k0_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_k0_hvy.chargedWeight i k = h1p_k0_hvy_chTab i k :=
  running_eq_table 21 h1p_k0_hvy.chargedWeight h1p_k0_hvy_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_k0_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 182382, 846039, [(182382, 131238750748), (116290, 0), (56105, 0), (42317, 0), (28969, 0), (16781, 33627206098), (16781, 0), (16781, 20565586039), (11394, 0), (7229, 105473351394), (7229, 71238836061), (7229, 38884221755), (7229, 0), (6531, 79789808625), (6531, 0), (4603, 297090058720), (4603, 117801643450), (4603, 0), (4603, 569154121250), (4603, 33949378242), ((72433303 / 16820 : ℚ), 0)], [(846039, 33658499520), (625392, 0), (579437, 0), (335565, 0), (242880, 0), (147291, 0), (147291, 0), (144483, 1288778352), (107335, 0), (72975, 0), (72975, 29267787408), (72975, 2895243680), (72975, 0), (59946, 0), (59946, 0), (44681, 91318360224), (44681, 16261245892), (44681, 0), (43991, 178410658428), (43991, 14612566896), ((20508367 / 512 : ℚ), 0)]⟩
private def h1p_k0_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_k0_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨220647, (48171398474810421157 / 925074009882624 : ℚ), 131238750748⟩,
  ⟨266602, (90683174598966407077 / 925074009882624 : ℚ), 131238750748⟩,
  ⟨510474, 175153, (310197667145165796469 / 1188249132 : ℚ)⟩,
  ⟨603159, 175153, (395938151751136801909 / 1188249132 : ℚ)⟩,
  ⟨698748, 175851, (483719349622908875893 / 1188249132 : ℚ)⟩,
  ⟨701556, 175851, (486316957442659284085 / 1188249132 : ℚ)⟩,
  ⟨738704, 175851, (520681606761779000437 / 1188249132 : ℚ)⟩,
  ⟨773064, 175851, (552467149741345961077 / 1188249132 : ℚ)⟩,
  ⟨786093, 175851, (564519939016106669173 / 1188249132 : ℚ)⟩,
  ⟨801358, 177779, (576857651085911225461 / 1188249132 : ℚ)⟩,
  ⟨802048, 177779, (577495952152730236021 / 1188249132 : ℚ)⟩,
  ⟨(412663601 / 512 : ℚ), 177779, (581136669451096904821 / 1188249132 : ℚ)⟩,
  ⟨846039, 177779, (618190882921476748405 / 1188249132 : ℚ)⟩
]
private theorem h1p_k0_hvy_pointwise : h1p_k0_hvy.Pointwise :=
  pointwise_of_checked h1p_k0_hvy h1p_k0_hvy_chTab h1p_k0_hvy_chRun h1p_k0_hvy_frame h1p_k0_hvy_v0 h1p_k0_hvy_rest 121805715197738045
    (by decide +kernel) (by decide +kernel) (by rw [h1p_k0_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_k0_hvy_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_k0_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_k0_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_k0_hvy.history (i.val + 1) k := by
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

theorem h1p_k0_hvy_valid : h1p_k0_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_k0_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_k0_hvy_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_k0_hvy_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_k0_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_k0_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_k0_hvy

section Prof_h1p_k0_dp
def h1p_k0_dp : Profile where
  helperShape := ![⟨400, 558, 120, 6571⟩, ⟨400, 558, 120, 5653⟩, ⟨506, 701, 157, 6617⟩, ⟨1200, 1673, 368, 12967⟩, ⟨2387, 3322, 747, 28511⟩]
  historyTable := [
    ![15243, 182382, 846039, 4485760],
    ![9321, 108244, 625392, 3305124],
    ![4476, 52246, 540051, 2808128],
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
  degreeRates := [267576675, 175149525, 142827523, 93774139, 68929360, 79239294, 79239294, 87276532, 67733171, 55500302, 81265370, 86981367, 80228010, 84016813, 66918600, 99980412, 111412162, 102164016, 149970618, 153246024, 165239189]
  heightRates := [1356078, 2169984, 2707715, 4224649, 5821065, 5037994, 5037994, 4552275, 5929457, 7274641, 4906420, 4567158, 4969717, 4743054, 6003269, 3955139, 3528693, 3862987, 2567146, 2512693, 2313308]
  retainedCredit := ![64608522899000, 1440704596305, 343424339784, 5821964608]
  lossCap := 166325521132168332
  prefixCap := 168197940210363274
  degCap := 302
  widCap := 3970

private def h1p_k0_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5653, 438, 120, 0],
  ![5653, 438, 120, 0],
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
private def h1p_k0_dp_seedTab (i : ℕ) : Mass := h1p_k0_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_k0_dp.cutWeight 0) i k = h1p_k0_dp_seedTab i k :=
  running_eq_table 21 (h1p_k0_dp.cutWeight 0) h1p_k0_dp_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_k0_dp_seedLimit_eq : h1p_k0_dp.seedLimit = 592874136 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (h1p_k0_dp.cutWeight 0) h1p_k0_dp.history h1p_k0_dp_seedTab h1p_k0_dp_seedRun]
  decide +kernel

private def h1p_k0_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5653, 558],
  ![0, 0, 5653, 558],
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
private def h1p_k0_dp_pointTab (i : ℕ) : Mass := h1p_k0_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (h1p_k0_dp.cutWeight 2) i k = h1p_k0_dp_pointTab i k :=
  running_eq_table 21 (h1p_k0_dp.cutWeight 2) h1p_k0_dp_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem h1p_k0_dp_pointLimit_eq : h1p_k0_dp.pointLimit = 375829307880 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (h1p_k0_dp.cutWeight 2) (fun _ => h1p_k0_dp.initialMass) h1p_k0_dp_pointTab h1p_k0_dp_pointRun]
  decide +kernel

private def h1p_k0_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1512610943775, 124864492584, 32109201000, 162729360],
  ![1512610943775, 124864492584, 32109201000, 260398080],
  ![1512610943775, 124864492584, 32109201000, 425111255],
  ![1512610943775, 124864492584, 32109201000, 663269893],
  ![1512610943775, 124864492584, 32109201000, 913907205],
  ![1512610943775, 152885164468, 32109201000, 1581930116],
  ![1512610943775, 152885164468, 32109201000, 1581930116],
  ![1512610943775, 172925224185, 32117763776, 1675237200],
  ![1512610943775, 172925224185, 32117763776, 2182040176],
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
private def h1p_k0_dp_chTab (i : ℕ) : Mass := h1p_k0_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running h1p_k0_dp.chargedWeight i k = h1p_k0_dp_chTab i k :=
  running_eq_table 21 h1p_k0_dp.chargedWeight h1p_k0_dp_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def h1p_k0_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 182382, 846039, [(182382, 124864492584), (108244, 0), (52246, 0), (39189, 0), (26836, 0), (15560, 28020671884), (15560, 0), (15560, 20040059717), (10725, 0), (6806, 123547063443), (6806, 42873424352), (6806, 58647215620), (6806, 0), (6116, 85170868645), (6116, 0), (4277, 243879104047), (4277, 156002031993), (4277, 0), (4277, 490954099747), (4277, 24744673737), ((66783493 / 16820 : ℚ), 41960890536)], [(846039, 32109201000), (625392, 0), (540051, 0), (310783, 0), (242880, 0), (139308, 0), (139308, 0), (134487, 8562776), (107335, 0), (68767, 0), (68767, 27693548544), (68767, 4206973792), (68767, 0), (56974, 0), (56974, 0), (42113, 83152880352), (42113, 19278603564), (42113, 0), (42113, 164685354516), (42113, 12289215240), ((265120515 / 6962 : ℚ), 0)]⟩
private def h1p_k0_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def h1p_k0_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨220647, (55745605205327334805 / 925074009882624 : ℚ), 124864492584⟩,
  ⟨305988, (134692346282720349589 / 925074009882624 : ℚ), 124864492584⟩,
  ⟨535256, 175576, (332731544951896634485 / 1188249132 : ℚ)⟩,
  ⟨603159, 175576, (395546845444956451957 / 1188249132 : ℚ)⟩,
  ⟨706731, 176266, (490720309729700574325 / 1188249132 : ℚ)⟩,
  ⟨711552, 176266, (495180091531344704629 / 1188249132 : ℚ)⟩,
  ⟨738704, 176266, (520297701047677711477 / 1188249132 : ℚ)⟩,
  ⟨777272, 176266, (555975955460830753909 / 1188249132 : ℚ)⟩,
  ⟨789065, 176266, (566885353259376538741 / 1188249132 : ℚ)⟩,
  ⟨803926, 178105, (578931667016068068469 / 1188249132 : ℚ)⟩,
  ⟨(5625003003 / 6962 : ℚ), 178105, (2028244634956203517971181 / 4136295228492 : ℚ)⟩,
  ⟨846039, 178105, (617889308794255012981 / 1188249132 : ℚ)⟩
]
private theorem h1p_k0_dp_pointwise : h1p_k0_dp.Pointwise :=
  pointwise_of_checked h1p_k0_dp h1p_k0_dp_chTab h1p_k0_dp_chRun h1p_k0_dp_frame h1p_k0_dp_v0 h1p_k0_dp_rest 119736036695919123
    (by decide +kernel) (by decide +kernel) (by rw [h1p_k0_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_k0_dp_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_k0_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_k0_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_k0_dp.history (i.val + 1) k := by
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

theorem h1p_k0_dp_valid : h1p_k0_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_k0_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_k0_dp_seedLimit_eq]; decide +kernel
  rate_spec i := by
    rw [h1p_k0_dp_seedLimit_eq]
    fin_cases i <;> exact ⟨⟨by decide +kernel, by decide +kernel, fun g hg1 hg80 => by interval_cases g <;> decide +kernel⟩, by decide +kernel⟩
  pointwise := h1p_k0_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_k0_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_k0_dp

end
end Koala6972.Band2283.WideProfiles
