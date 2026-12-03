import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill
import ProximityPrize.SubmissionLower.R6970Height2308SeedTwoPrimary

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed02

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2308.SeedTwoPrimary (plan price)

private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,177162,826288,
    [(177162,239460727688),
    (313935/2,0),
    (680648/9,0),
    (365621/8,0),
    (46629/2,0),
    (264266/25,0),
    (1273094/169,0),
    (1273094/169,0),
    (1228408/169,0),
    (1228408/169,0),
    (1228408/169,0),
    (1228408/169,0),
    (1228408/169,61204828468),
    (15556157/2738,27913376946),
    (15556157/2738,159233614056),
    (15556157/2738,95022424302),
    (7007394/1369,550458722051),
    (7007394/1369,0),
    (7007394/1369,0),
    (7007394/1369,0),
    (7007394/1369,0),
    (6726800/1369,502806446877)],
    [(826288,65164293240),
    (710531,0),
    (630208,0),
    (3313612/9,0),
    (478339/2,0),
    (4781568/49,0),
    (436734/5,0),
    (436734/5,0),
    (1943136/25,0),
    (1943136/25,0),
    (1943136/25,0),
    (1943136/25,0),
    (5352016/75,0),
    (8662359/169,0),
    (8662359/169,3052651410),
    (8662359/169,24241209330),
    (125825736/2809,93486922580),
    (125825736/2809,0),
    (125825736/2809,0),
    (125825736/2809,0),
    (125825736/2809,0),
    (68453019/1600,191728240)]⟩

private def first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def rest : List Vertex :=
  [
   ⟨130980313/169,469513399/2738,869879476710602222896817/1851678204597⟩,
   ⟨2195217256/2809,469513399/2738,949867742728846553865527233/2000524644889605⟩,
   ⟨1253607781/1600,469513399/2738,8481653299591435474849249/17804598121125⟩,
   ⟨826288,469513399/2738,362982252943946424247561/712183924845⟩]

private def limit : ℚ := 1126292048420808939447902001057323890981/10257412710587358278940

def lossCap : ℕ := 196586948986660347

private theorem checked' : ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 198376894293469599 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed02
