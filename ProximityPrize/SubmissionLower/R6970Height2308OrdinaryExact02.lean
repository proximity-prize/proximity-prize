import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill
import ProximityPrize.SubmissionLower.Bundle6970_6787940e8645d48e

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.OrdinaryExact.Seed02

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.QuadraticSingletons1 (plan price)

private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,166047,771431,
    [(166047,208095266482),
    (130589,0),
    (566339/9,0),
    (607303/16,0),
    (654557/25,0),
    (741163/49,0),
    (884209/100,0),
    (915430/121,5676619496),
    (915430/121,0),
    (3090254/441,235612220),
    (3090254/441,0),
    (755020/121,111764007662),
    (755020/121,0),
    (9140020/1681,180502785506),
    (2221984/441,113403327404),
    (2221984/441,251485374734),
    (2221984/441,622889361098),
    (2221984/441,111898538206)],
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

private def first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def rest : List Vertex :=
  [
   ⟨70653811/98,269984987/1681,2669878861922749682031943/6121452332835⟩,
   ⟨490753069/675,269984987/1681,28916450507151008510832779/65586989280375⟩,
   ⟨771431,269984987/1681,83153425230598549368461/174898638081⟩]

private def limit : ℚ := 72442776025860431396595402791313628486/729315187204753130625

def lossCap : ℕ := 177047911935285959

private theorem checked' : ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 178717768929144783 := by decide +kernel

end Research6970.Height2308.OrdinaryExact.Seed02
