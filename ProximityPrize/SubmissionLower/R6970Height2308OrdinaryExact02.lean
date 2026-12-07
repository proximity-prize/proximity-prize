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
  ⟨4996726784/25673,128717/46284,166047,771431,
    [(166047,208096730456),
    (130589,0),
    (566339/9,0),
    (607303/16,0),
    (654557/25,0),
    (741163/49,0),
    (884209/100,0),
    (915430/121,5682530120),
    (915430/121,0),
    (3090254/441,235598538),
    (3090254/441,0),
    (755020/121,111788060618),
    (755020/121,0),
    (9140020/1681,180508969770),
    (2221984/441,113403320563),
    (2221984/441,251528695119),
    (2221984/441,622949870586),
    (2221984/441,111930695178)],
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

private def first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def rest : List Vertex :=
  [
   ⟨70653811/98,269984987/1681,871369615146139494102085/1997446790892⟩,
   ⟨490753069/675,269984987/1681,198186985519229093663568037/449425527950700⟩,
   ⟨771431,269984987/1681,949858782401126239286341/1997446790892⟩]

private def limit : ℚ := 88659307189407749770360021407173733817/892415844123055914375

def lossCap : ℕ := 177065927886257421

private theorem checked' : ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 178735789570106422 := by decide +kernel

end Research6970.Height2308.OrdinaryExact.Seed02
