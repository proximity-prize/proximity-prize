import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open B6407GradedShear
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000

open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
private theorem source_momentsPrefix4851 : affineMoments 1048575 4850 20400 4851 = ![11768526,38051567400,0,39899903260671300,145145873086507021575,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem source_momentsPrefix20401 : affineMoments 1048575 4850 20400 20401 = ![87193801,990333380800,0,1038438622859138800,14345857512461452749700,0,0,0] := by
  apply extendPairReceipt 1048575 4850 20400 4851 7775 0 4850 0 4851 0 0 (by decide) _ _ source_momentsPrefix4851
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem source_momentsPrefix25251 : affineMoments 1048575 4850 20400 25251 = ![98955051,1249282783875,19019903075,1309966455160464450,20340247330636932723150,455222039228436713450,434134047074325,46128024344325] := by
  apply extendPairReceipt 1048575 4850 20400 20401 2425 1 4849 2 4849 2 (-2) (by decide) _ _ source_momentsPrefix20401
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 4850 20400 25251 = ![98955051,1249282783875,19019903075,1309966455160464450,20340247330636932723150,455222039228436713450,434134047074325,46128024344325] := source_momentsPrefix25251

private theorem cofactor_momentsPrefix4850 : affineMoments 1048575 4849 20396 4850 = ![11763675,38028040050,0,39875233081408725,145026222717083532825,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactor_momentsPrefix20396 : affineMoments 1048575 4849 20396 20396 = ![87154002,989642446494,0,1037714126553423852,14332350869570739918744,0,0,0] := by
  apply extendPairReceipt 1048575 4849 20396 4850 7773 0 4849 0 4850 0 0 (by decide) _ _ cofactor_momentsPrefix4850
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_momentsPrefix20397 : affineMoments 1048575 4849 20396 20397 = ![87158851,989741346698,0,1037817830823079176,14334466021854629907048,0,0,0] := by
  rw [show 20397=20396+1 by decide, momentsNext, cofactor_momentsPrefix20396]
  decide +kernel

private theorem cofactor_momentsPrefix25245 : affineMoments 1048575 4849 20396 25245 = ![98915251,1248533018074,19008136976,1309180269631645976,20324025049538537937524,454850725744379577676,433779934549120,46089972786624] := by
  apply extendPairReceipt 1048575 4849 20396 20397 2424 1 4849 2 4847 2 (-2) (by decide) _ _ cofactor_momentsPrefix20397
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_momentsPrefix25246 : affineMoments 1048575 4849 20396 25246 = ![98915252,1248533043319,19008141825,1309180296102917002,20324025717805774988894,454850854103572782750,433780056962125,46089996299425] := by
  rw [show 25246=25245+1 by decide, momentsNext, cofactor_momentsPrefix25245]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 4849 20396 25246 = ![98915252,1248533043319,19008141825,1309180296102917002,20324025717805774988894,454850854103572782750,433780056962125,46089996299425] := cofactor_momentsPrefix25246


end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
