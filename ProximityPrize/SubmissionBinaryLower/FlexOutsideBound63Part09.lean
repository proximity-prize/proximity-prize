import ProximityPrize.SubmissionBinaryLower.FlexOutsideBound63Part08

set_option linter.all false
set_option Elab.async false

section UnitFlexLowBound60
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
section
def lowBase60 (e:ℕ):ℝ:=if e=13 then 1008/25 else 70
def lowCorePrice62 (e:ℕ):ℝ:=if e=13 then 983/25 else 69
theorem lowPositive60 {e g:ℕ} {S D R T H U:ℝ}
 (hg:0<g) (he:13≤e) (hi:e≤15) (rn:0≤R) (hn:0≤H) (hr:H≤R) (tn:0≤T)
 (ut:U≤T) (dn:0≤D) (vol:3*R+2*(g:ℝ)*T≤e)
 {W ρ F:ℝ} (hw:H≤W) (hu:U≤ρ) (fn:0≤F)
 (kind:(W=1∧ρ=1)∨(W=2∧ρ=5/6)∨(W=3∧ρ=1/2) ∨
  (W=4∧ρ=1/2∧89/10≤F)∨(W=4∧ρ=1/2∧3≤D))
 (bd:∀l:ℝ,S≤3*(etaFlex60 e)^2*ρ+6*etaFlex60 e*H+recovery60 e*g-
     (2*(g:ℝ)+D)*R+6*l*(R-zFlex60 e+etaFlex60 e*U)+3*l^2*T):
 S≤lowCorePrice62 e+F:=by
 have gn:0≤(g:ℝ):=by positivity
 have dr:=mul_nonneg dn rn
 have ut':=mul_le_mul_of_nonneg_left ut gn
 have gu:=mul_le_mul_of_nonneg_left hu gn
 have gr:=mul_le_mul_of_nonneg_left hr gn
 have gv:=mul_le_mul_of_nonneg_left vol gn
 have gl:(1:ℝ)≤g:=by exact_mod_cast hg
 by_cases large:6≤g
 ·have gg:(6:ℝ)≤g:=by exact_mod_cast large
  have ru:ρ≤1:=by rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩<;>norm_num
  have r:=bd (2/3*g)
  have rr:=mul_nonneg gn rn
  interval_cases e
  all_goals norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r vol gv ⊢;linarith only[gg,r,ru,rr,rn,ut',vol,hr,dr,gv,fn]
 have gh:(g:ℝ)≤5:=by exact_mod_cast (by omega:g≤5)
 have box:=mul_nonneg (sub_nonneg.mpr gh) (sub_nonneg.mpr hw)
 have floor:=mul_nonneg (sub_nonneg.mpr gl) hn
 rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,hf⟩|⟨rfl,rfl,hd⟩
 ·interval_cases e
  ·have r:=bd (887/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (847/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (97/125*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (223/200*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (1049/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (233/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (43/25*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (427/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (1423/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (39/20*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,hf]
  ·have r:=bd (97/50*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,hf]
  ·have r:=bd (1937/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,hf]
 ·have dr':=mul_le_mul_of_nonneg_right hd rn
  interval_cases e
  ·have r:=bd (189/100*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,dr']
  ·have r:=bd (236/125*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,dr']
  ·have r:=bd (473/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,dr']
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end UnitFlexLowBound60
