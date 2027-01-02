import ProximityPrize.SubmissionLower.LowClosure20
import ProximityPrize.SubmissionLower.MiddleAt20
import ProximityPrize.SubmissionLower.HighClosure19
import ProximityPrize.SubmissionLower.StreetFinal20
set_option linter.all false

set_option Elab.async false

/-
KoalaBear lower bound, 71.20. A radius of 191/597 requires 178276 agreements.
Write d for B.natDegree. The split in ieH.ku9 first handles d - a <= 890.
For d - a >= 891, the two middle arguments cover d <= a + 1096 and the
remaining range with d + a <= 1144. The upper proof starts at d + a = 1145.
The short identifiers correspond to the following cases.
  m8a           low range
  aaa.bo9.ncf   middle range
  uII           remaining middle range
  j87           upper range
-/
namespace ProximityPrize.Benchmark
open baw.avW.Mixed.dQE
open ahk.Certificate.a9e.a9c.aAy.bpE
theorem candidate : ProtocolClaim 7120 191 597 := by
  refine ieH.ku9 ieH.Protocol.tKw m8a ?_ ?_
  · intro r g t B V F a w c hn hm lo hi cut
    have hu : B.natDegree+a ≤ 1144 := by simpa using cut
    rcases le_or_gt B.natDegree (a+1096) with h|h
    · exact aaa.bo9.ncf c hn hm lo h
    exact uII c hn hm (by omega) hu
  intro r g t B V F a w c hn hm lo hi cut
  exact j87 c hn hm lo (by
    have hc : 1144 < B.natDegree+a := by simpa using cut
    omega) hi
end ProximityPrize.Benchmark
