import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill
import ProximityPrize.SubmissionLower.Band2327_MainPlans0
import ProximityPrize.SubmissionLower.Band2327_MainPlans1
import ProximityPrize.SubmissionLower.Band2327_MainPlans2

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Koala6971.Band2327.OrdExact.QuadraticSingletons0
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.QuadraticSingletons0 (plan price)

private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,166401,773437,
    [(166401,209574135369),
    (131651,0),
    (570941/9,0),
    (612377/16,0),
    (660103/25,0),
    (747417/49,0),
    (891171/100,0),
    (923690/121,3457329481),
    (923690/121,0),
    (444398/63,0),
    (444398/63,0),
    (69349/11,115475132426),
    (69349/11,0),
    (9232820/1681,178335736020),
    (2245636/441,109374634042),
    (2245636/441,195049215776),
    (2245636/441,371291602578),
    (2245636/441,0),
    (6743541/1369,422499221432)],
    [(773437,57168663690),
    (1190543/2,0),
    (1190543/2,0),
    (2772070/9,0),
    (409431/2,0),
    (3368527/25,0),
    (760463/8,0),
    (4160663/49,0),
    (673387/9,0),
    (549021/8,0),
    (549021/8,0),
    (2022489/32,0),
    (2022489/32,0),
    (2479011/49,32911380690),
    (6055952/135,30149575480),
    (6055952/135,9775063410),
    (6055952/135,46666027310),
    (6055952/135,0),
    (27891192/625,35358872820)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨35419402/49,270487261/1681,2677449402148293637184839/6121452332835⟩,
   ⟨98358043/135,270487261/1681,5795927224163777669718863/13117397856075⟩,
   ⟨455506933/625,270487261/1681,241596088455445480473001777/546558244003125⟩,
   ⟨773437,270487261/1681,416929166030216392550593/874493190405⟩]
private def limit : ℚ := 19765778054309179051407256536238161154688/199686498256661407165125
def lossCap : ℕ := 177708228113848810
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 179387070743413747 := by decide +kernel
end Koala6971.Band2327.OrdExact.QuadraticSingletons0

namespace Koala6971.Band2327.OrdExact.QuadraticSingletons1
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.QuadraticSingletons1 (plan price)

private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,166116,771822,
    [(166116,208383641208),
    (130796,0),
    (567236/9,0),
    (152073/4,0),
    (655638/25,0),
    (742382/49,0),
    (442783/50,0),
    (917040/121,5507803692),
    (917040/121,0),
    (3094256/441,235427760),
    (3094256/441,0),
    (756759/121,112180550548),
    (756759/121,0),
    (9166320/1681,180575933780),
    (6688268/1323,113403327358),
    (6688268/1323,269057607632),
    (6688268/1323,707865284890),
    (6688268/1323,8537534432)],
    [(771822,56850008040),
    (591424,0),
    (591424,0),
    (305960,0),
    (409431/2,0),
    (3346012/25,0),
    (760463/8,0),
    (4130928/49,0),
    (673387/9,0),
    (549021/8,0),
    (549021/8,0),
    (2022489/32,0),
    (2022489/32,0),
    (2479011/49,34960437780),
    (6012632/135,32024199310),
    (6012632/135,14465352020),
    (6012632/135,112615366780),
    (6012632/135,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨35340267/49,270074676/1681,2670923894043308308176199/6121452332835⟩,
   ⟨98183338/135,270074676/1681,5785220274213867391247183/13117397856075⟩,
   ⟨771822,270074676/1681,415996950586647059835073/874493190405⟩]
private def limit : ℚ := 2928905279508760782867657190880547442/29172607488190125225
def lossCap : ℕ := 178413085204047619
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 180083775531811787 := by decide +kernel
end Koala6971.Band2327.OrdExact.QuadraticSingletons1

namespace Koala6971.Band2327.OrdExact.RepricedHelperCases0
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.RepricedHelperCases0 (plan price)

private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,158863,733843,
    [(158863,187307738960),
    (225219/2,0),
    (491210/9,0),
    (264801/8,0),
    (564868/25,0),
    (100759/6,0),
    (86055/8,0),
    (798450/121,18450810476),
    (798450/121,0),
    (348142/63,0),
    (632994/121,34921341080),
    (632994/121,56837785435),
    (632994/121,0),
    (7896696/1681,137200047785),
    (5751308/1323,221433852533),
    (5751308/1323,0),
    (5766236/1369,528892568889),
    (5766236/1369,427197243450)],
    [(733843,51211640480),
    (522144,0),
    (522144,0),
    (799540/3,0),
    (204686,0),
    (1361115/8,0),
    (622482/5,0),
    (517140/7,0),
    (517140/7,0),
    (449295/8,0),
    (2741334/49,0),
    (2741334/49,0),
    (2741334/49,0),
    (2212752/49,27186694780),
    (21283800/529,30704301460),
    (21283800/529,0),
    (103604830/2601,57460801720),
    (103604830/2601,39473689360)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨33745555/49,259152007/1681,2546816378472404773903687/6121452332835⟩,
   ⟨366919147/529,259152007/1681,194239617123050586219427537/462606897724245⟩,
   ⟨1805120813/2601,259152007/1681,106194731131683368895840737/252728532027045⟩,
   ⟨733843,204424441/1323,4926194184481891436293/10924662105⟩]
private def limit : ℚ := 6616993881314446368604227700275006967020458/74124515648420521723726245
def lossCap : ℕ := 156326815613531665
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 157917121931530510 := by decide +kernel
end Koala6971.Band2327.OrdExact.RepricedHelperCases0

namespace Koala6971.Band2327.OrdExact.RepricedHelperCases1
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.RepricedHelperCases1 (plan price)

private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,160907,745839,
    [(160907,192937262792),
    (116661,0),
    (508730/9,0),
    (137109/4,0),
    (585454/25,0),
    (52241/3,0),
    (356265/32,0),
    (826920/121,20523681608),
    (826920/121,9632),
    (2452172/441,35723970144),
    (2452172/441,0),
    (2452172/441,59272409192),
    (2452172/441,0),
    (8176664/1681,143745681364),
    (853652/189,206380588176),
    (853652/189,0),
    (5994093/1369,525270283408),
    (5994093/1369,426412919220)],
    [(745839,52725342920),
    (529746,0),
    (529746,0),
    (827864/3,0),
    (204686,0),
    (352707/2,0),
    (3220596/25,0),
    (535536/7,0),
    (673387/9,0),
    (904475/16,0),
    (904475/16,0),
    (904475/16,0),
    (904475/16,0),
    (2295655/49,28567013860),
    (10083525/242,30509382010),
    (10083525/242,0),
    (6972798/169,57616363280),
    (6972798/169,38266396530)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨34250456/49,262308003/1681,2586966634678667650407751/6121452332835⟩,
   ⟨170409513/242,262308003/1681,45144412877209337487967033/105813676039005⟩,
   ⟨119073993/169,262308003/1681,970767816932733722467625/2273682295053⟩,
   ⟨745839,29557771/189,716037180049132545427/1560666015⟩]
private def limit : ℚ := 5286164772208653615742958628117525384778/57477914605275953137245
def lossCap : ℕ := 161716867549039560
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 163333168789896642 := by decide +kernel
end Koala6971.Band2327.OrdExact.RepricedHelperCases1
