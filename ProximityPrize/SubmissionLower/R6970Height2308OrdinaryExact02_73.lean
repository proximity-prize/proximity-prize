import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill_73
import ProximityPrize.SubmissionLower.Bundle6970_6787940e8645d48e_73

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.OrdinaryExact.Seed02

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.QuadraticSingletons1 (plan price)

private def prepared : Frame :=
  ⟨34982592512/179701,128696/46253,166047,771431,
    [(166047,208098235476),
    (130589,0),
    (566339/9,0),
    (607303/16,0),
    (654557/25,0),
    (741163/49,0),
    (884209/100,0),
    (915430/121,5688604928),
    (915430/121,0),
    (3090254/441,235584856),
    (3090254/441,0),
    (755020/121,111812756628),
    (755020/121,0),
    (9140020/1681,180515290854),
    (2221984/441,113403382132),
    (2221984/441,251573121150),
    (2221984/441,623012052522),
    (2221984/441,111963267102)],
    [(771431,56772859830),
    (1180985/2,0),
    (1180985/2,0),
    (2749178/9,0),
    (409431/2,0),
    (3340561/25,0),
    (760463/8,0),
    (4123729/49,0),
    (673387/9,0),
    (549021/8,0),
    (549021/8,0),
    (505197/8,0),
    (505197/8,0),
    (4946427/98,35037585990),
    (29962856/675,32024199310),
    (29962856/675,12069038310),
    (29962856/675,93553962250),
    (29962856/675,0)]⟩

private def first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def rest : List Vertex :=
  [
   ⟨70653811/98,269984987/1681,42675229134218264987674920/97803895723751⟩,
   ⟨490753069/675,269984987/1681,4159793733963764434014915016/9431089944790275⟩,
   ⟨771431,269984987/1681,6645603899150899563852696/13971985103393⟩]

private def limit : ℚ := 52103368846521443832447010842442202696762/524359877172140358995625

def lossCap : ℕ := 177084427037313332

private theorem checked' : ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 178754293537450579 := by decide +kernel

end Research6970.Height2308.OrdinaryExact.Seed02
