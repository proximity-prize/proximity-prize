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
  ⟨4996726784/25673,128717/46284,177162,826288,
    [(177162,239462534864),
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
    (1228408/169,61242021316),
    (15556157/2738,27924103410),
    (15556157/2738,159235002486),
    (15556157/2738,95024300448),
    (7007394/1369,550504175858),
    (7007394/1369,0),
    (7007394/1369,0),
    (7007394/1369,0),
    (7007394/1369,0),
    (6726800/1369,502906528686)],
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

private def first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def rest : List Vertex :=
  [
   ⟨130980313/169,469513399/2738,129175852441496369212391221/274914507428652⟩,
   ⟨2195217256/2809,469513399/2738,2170061461806205326243792709/4569436990337772⟩,
   ⟨1253607781/1600,469513399/2738,19377128130456989532376549/40667826542700⟩,
   ⟨826288,469513399/2738,829266815788804633118125/1626713061708⟩]

private def limit : ℚ := 6432652318799035657077261390958309178189/58572886348402331064040

def lossCap : ℕ := 196608028019079828

private theorem checked' : ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 198397978634568718 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed02
