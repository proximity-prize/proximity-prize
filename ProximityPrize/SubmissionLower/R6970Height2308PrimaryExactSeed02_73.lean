import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill_73
import ProximityPrize.SubmissionLower.R6970Height2308SeedTwoPrimary_73

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed02

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2308.SeedTwoPrimary (plan price)

private def prepared : Frame :=
  ⟨34982592512/179701,128696/46253,177162,826288,
    [(177162,239464390620),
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
    (1228408/169,61280214912),
    (15556157/2738,27935092206),
    (15556157/2738,159236417862),
    (15556157/2738,95026237092),
    (7007394/1369,550551071924),
    (7007394/1369,0),
    (7007394/1369,0),
    (7007394/1369,0),
    (7007394/1369,0),
    (6726800/1369,503009077332)],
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

private def first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def rest : List Vertex :=
  [
   ⟨130980313/169,469513399/2738,903767554258212520235773976/1923005618980433⟩,
   ⟨2195217256/2809,469513399/2738,15182645230189872241241463704/31962856708378913⟩,
   ⟨1253607781/1600,469513399/2738,135570382296818846938209944/284468286831425⟩,
   ⟨826288,469513399/2738,5801892751374528824346200/11378731473257⟩]

private def limit : ℚ := 270026653434603072774471821092743420971461/2458276733841239717973460

def lossCap : ℕ := 196629674527243074

private theorem checked' : ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 198419630594370532 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed02
