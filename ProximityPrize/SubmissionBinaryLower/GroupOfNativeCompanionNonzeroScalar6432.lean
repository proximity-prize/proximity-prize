import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.AlphaRow680
import ProximityPrize.SubmissionBinaryLower.AlphaRow681
import ProximityPrize.SubmissionBinaryLower.AlphaRow682
import ProximityPrize.SubmissionBinaryLower.AlphaRow683
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem rowNonzero (p:Rows) (bs:0≤ b∧b≤ i) (g0:0≤ g) (G0:0≤ G)
  (at_node:e=1 → y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (par:l%2=j) (z0:0≤ Z) (boost:b=1 → a=0 → m+1≤ k+2*i)
  (P wp:ℤ) (wp0:0≤ wp) (cross:P=d+2*wp)
  (pay:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P) :
  0≤6*k-4*l-2*Z+a+11*d-4*o-a%2+28*i-6*b+3*P:=by
 have si:=p.site
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:=p.source
 have hj:=p.second_source
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hq:=p.second_wronskian
 have den:=p.denominator
 have pol:=p.polar
 have pl:=p.polar_lower
 have lead:=p.leading_odd
 have hp:=p.quartic
 have ft:=p.fourth
 have zz:=p.second_companion
 have cut:=p.uA99 par
 by_cases good:0<=k-l+d-j+6*i-2*b+P
 ·clear * - good cut ho; omega
 have ii:0<=i/\i<=1:=by clear * - si; omega
 have ev:(k-l+d-j+6*i-2*b+P = -1)/\i=1/\b=1/\a=0/\j=1/\k=m-1/\m%2=0:=by
  clear * - good ii hm hu kd hl ha hh hy hj ho hf hθ pol bs par boost cross wp0 pay
  have hPd : d <= P := by clear * - cross wp0; omega
  have hba : (b = 1 /\ a = 0 /\ m + 1 <= k + 2*i) \/ b = 0 \/ 1 <= a := by
   by_cases hb : b = 1
   · by_cases ha0 : a = 0
     · exact Or.inl ⟨hb, ha0, boost hb ha0⟩
     · exact Or.inr (Or.inr (by clear * - ha ha0; omega))
   · exact Or.inr (Or.inl (by clear * - bs ii hb; omega))
  have hd : 0 <= d \/ (d = -1 /\ i = 1 /\ y = 1 /\ j = 1 /\ a = 0 /\ h = -1 /\ o = -1) := by
   clear * - ii ha hh hy hj ho hf; omega
  clear boost
  by_cases lo:2*m<=θ
  · have hl0 : l <= 2*i := by clear * - hl lo; omega
    clear * - good ii hm ha hh hy hj ho hf kd hPd hl0 bs par hba hd
    rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
    · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
  have high:l<=2*m-θ+2*i:=by clear * - hl lo; omega
  clear hl lo
  by_cases light:m<=θ
  · by_cases htm : θ = m
    · have hpol0 : m = 0 \/ θ - m - i - a = 2*R := by
       by_cases hm0 : m = 0
       · exact Or.inl hm0
       · exact Or.inr (pol (by clear * - htm hm hm0; omega))
      clear * - good ii hm ha hh hy hj ho hf kd hPd high htm bs par hba hd hpol0
      rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
      · rcases hpol0 with hm0|hpol0 <;> rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
    · clear * - good ii hm ha hh hy hj ho hf kd hPd high light htm bs par hba hd
      rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
      · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
  have eq:=pol (by clear * - light hm; omega)
  clear pol hPd
  by_cases small:θ-(m+1)/2-h-i<=0
  · rw [max_eq_left small] at pay
    have hpay : g - i - R <= P := by clear * - pay; omega
    clear * - good ii hm hu ha hh hy hj ho hf hθ kd high bs par hba hd eq cross wp0 hpay small
    rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
    · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
  · rw [max_eq_right (by clear * - small; omega : 0 <= θ - (m+1)/2 - h - i)] at pay
    obtain ⟨q, hm_eq, hm2_eq⟩ | ⟨q, hm_eq, hm2_eq⟩ : (∃ q, m = 2*q /\ (m+1)/2 = q) \/ (∃ q, m = 2*q + 1 /\ (m+1)/2 = q + 1) := by
     rcases (show m%2=0 \/ m%2=1 by omega) with hm0|hm1
     · exact Or.inl ⟨m/2, by omega, by omega⟩
     · exact Or.inr ⟨m/2, by omega, by omega⟩
    · rw [hm2_eq] at kd pay small; subst hm_eq
      clear * - good ii hm hu ha hh hy hj ho hf hθ kd high bs par hba hd eq cross wp0 pay small
      rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
      · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
    · rw [hm2_eq] at kd pay small; subst hm_eq
      clear * - good ii hm hu ha hh hy hj ho hf hθ kd high bs par hba hd eq cross wp0 pay small
      rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
      · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
 obtain ⟨bad,rfl,rfl,rfl,rfl,rfl,even⟩:=ev
 have hi:e=1:=by clear * - si;omega
 have upper:Z<=m+1:=by
  clear * - zz hp ft den hm hh hi
  by_cases z:0<Z
  ·have u:=(zz z).2;omega
  ·omega
 have tight:l+2*Z<=3*m+3:=by
  by_cases big:m+1<l
  ·have high:l<=2*m-θ+2/\θ<=m/\0<m:=by clear * - hl big even hm par hu;omega
   have eq:=pol (by omega)
   have gt:1+m+1-2*((max 0 (θ-(m+1)/2-0)+1)/2)<=4*G:=by
    clear * - eq lead hθ hq ho;omega
   have zbound:Z<= -R\/Z<=m+1-G\/Z<=0:=by
    clear * - zz hp ft den hm hh hi
    by_cases z:0<Z
    ·have u:=(zz z).1;omega
    ·omega
   clear * - zbound eq gt high hu even;omega
  ·clear * - big upper;omega
 clear * - tight bad ho;omega
