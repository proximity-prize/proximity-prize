import ProximityPrize.SubmissionBinaryLower.Thin67
import ProximityPrize.SubmissionBinaryLower.NoSmall67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

theorem plus64 (a b:F[X]):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6

private theorem join67 {d f g t h y l:F[X]}
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 y+h^64=t+f^64*(l+t^64)+d^64*(l+t^64)^2:=by
 rw[low,plus64,plus64,mul_pow,mul_pow,CharTwo.add_sq]
 linear_combination (norm := (ring_nf;try simp [CharTwo.two_eq_zero])) -high

private theorem split21 (η:BF64 →+* F):
 linear η row21=linear η lowIndex4+(linear η highIndex4)^64:=by
 have j:row21=plus lowIndex4 (B6444Field.shift 6 highIndex4):=by decide +kernel
 unfold linear;rw[j,lplus,lshift];rfl

theorem compose67 (η:BF64 →+* F) {d f g t:F[X]} (lo:246≤t.natDegree) (hi:t.natDegree≤269)
 (dd:d.natDegree≤6) (df:f.natDegree≤6) (dg:g.natDegree≤6)
 (low:linear η rowH=d*t^2+f*t+g)
 (high:t=linear η rowY+(d^64*(linear η lowIndex4)^2+f^64*linear η lowIndex4+g^64)):False:=by
 obtain ⟨d0,f0⟩:=thin67 η lo hi dd df dg low high
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp d0
 obtain ⟨v,ve⟩:=natDegree_eq_zero.mp f0
 let l:=linear η lowIndex4
 let U:=l+t^64
 apply noSmall67 η U ((v^64)^64) ((u^64)^64)
 ·rw[split21,high67,join67 low high,←ue,←ve]
  change l+(t+(C v)^64*U+(C u)^64*U^2)^64=_
  rw[plus64,plus64,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow]
  change _=l+t^64+_+_
  ring
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have dl:l.natDegree=32:=(shape67 η).dl
 rw[natDegree_pow,dl];omega

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
