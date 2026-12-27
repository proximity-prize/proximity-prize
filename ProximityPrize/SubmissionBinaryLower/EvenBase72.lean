import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
def EvenSlot72 (active:Bool) (i b v k r e w a g c D:ℤ) : Prop :=
 AstraLog6430.EvenSite47 16 i b v k r e w a g c ∧
 0≤g ∧ c=g-16*((g/16)%2) ∧
 (if active then ∃ z u n:ℤ, T60.EFrame false 4 3 i b v k r e w g a z u n D else 16 ∣ k-r+w)
variable {i b v k r e w a g c D:ℤ}
theorem even_square72 (h:EvenSlot72 false i b v k r e w a g c D):
  6*v-5*i-1*b≤2*k+3*r-3*w-2*e+2*c:=by
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cases⟩,gn,hc,h16⟩:=h
  change 16 ∣ k-r+w at h16
  rcases cases with hw|⟨we,wu,wp,hg⟩
  ·by_cases large:k-r+w≥16
   ·omega
   by_cases small:k-r+w≤ -16
   ·omega
   have eq:k-r+w=0:=by omega
   by_cases hv:v=1 <;> omega
  rcases hg with hg|⟨ge,gr⟩
  ·subst g
   by_cases hv:v=1
   ·specialize av hv
    by_cases ha:k-r+w≤0
    ·omega
    by_cases big:32≤k-r+w
    ·omega
    have h:r≥14:=by omega
    have hr:r≥14+e:=by omega
    omega
   by_cases ha:k-r+w≤0
   ·omega
   by_cases ha2:k-r+w≤16
   ·have h:w-r≤6+i:=by omega
    omega
   by_cases ha3:k-r+w≤32 <;> omega
  omega
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
