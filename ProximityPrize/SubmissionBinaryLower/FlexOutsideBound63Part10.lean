import ProximityPrize.SubmissionBinaryLower.FlexOutsideBound63Part09

set_option linter.all false
set_option Elab.async false

section UnitFlexLowZero60
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
variable {h H B f:L[X][X]} {e g d w:ℕ} {P Q:I→ L[X]} {a p:I→ℕ} {x:L}
def lowScope60 (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ):ℝ:=
 let z:ℝ:=zFlex60 e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*etaFlex60 e*∑i,(p i:ℝ)+recovery60 e*g-
 ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (capW a p g 0) i j)
theorem lowBill60 (e:ℕ) (u:13≤e) (v:e≤15):
 6*zFlex60 e-(e:ℝ)-(if e=13 then (31/5:ℝ) else 123/10)≤(if e=13 then (267/10:ℝ) else 27):=by
 interval_cases e<;>norm_num[zFlex60]
private theorem highVertical63 {S R T A U ρ F:ℝ} (he:13≤e) (hi:e≤15) (hd:0<d) (rn:0≤R)
 (nn:0≤F) (ar:A≤R) (aw:A≤w) (ut:U≤T) (uo:U≤ρ)
 (kind:(w=1∧ρ=1)∨(w=4∧ρ=1/2)) (atZero:g=0→A≤2)
 (vol:3*R+(2*(g:ℝ)+3*d)*T≤(if g=0 then (15:ℝ) else e))
 (bd:∀l:ℝ,S≤3*(etaFlex60 e)^2*ρ+6*etaFlex60 e*A+recovery60 e*g-
     (2*(g:ℝ)+3*d)*R+6*l*(R-zFlex60 e+etaFlex60 e*U)+3*l^2*T):
 S+(if e=13 then (31/5:ℝ) else 123/10)*d≤lowCorePrice62 e+F:=by
 have ev:(if g=0 then (15:ℝ) else e)≤15:=by split<;>norm_cast<;>omega
 have vn:0≤2*(g:ℝ)+3*d:=by positivity
 have box:=vol.trans ev
 have bx:=mul_le_mul_of_nonneg_left box vn
 have vu:=mul_le_mul_of_nonneg_left ut vn
 have vp:=mul_le_mul_of_nonneg_left uo vn
 have gd:(1:ℝ)≤d:=by exact_mod_cast hd
 have gn:0≤(g:ℝ):=by positivity
 have ru:ρ≤1:=by rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩<;>norm_num
 have b:=bd ((2*(g:ℝ)+3*d)/3)
 by_cases large:4≤g
 ·have h:(4:ℝ)≤g:=by exact_mod_cast large
  interval_cases e<;>norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at b ⊢<;>
    linarith only[b,ar,bx,box,vu,ru,nn,h,gd]
 have gh:(g:ℝ)≤3:=by exact_mod_cast (by omega:g≤3)
 rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·interval_cases e<;>norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at b vp aw ⊢<;>
    linarith only[b,aw,bx,vp,nn,gh,gd,gn]
 by_cases zero:g=0
 ·have eq:(g:ℝ)=0:=by rw[zero,Nat.cast_zero]
  have marked:=atZero zero
  have r:=bd (7/10*(2*(g:ℝ)+3*d))
  have floor:=mul_le_mul_of_nonneg_right (show 3≤2*(g:ℝ)+3*d by linarith only[gn,gd]) rn
  interval_cases e<;>norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r vp aw ⊢<;>
    linarith only[r,ar,marked,bx,vp,nn,eq,gd,floor]
 have go:(1:ℝ)≤g:=by exact_mod_cast (by omega:1≤g)
 have r:=bd (3/4*(2*(g:ℝ)+3*d))
 have floor:=mul_le_mul_of_nonneg_right (show 5≤2*(g:ℝ)+3*d by linarith only[go,gd]) rn
 interval_cases e<;>norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r vp aw ⊢<;>
   linarith only[r,ar,aw,bx,vp,nn,go,gd,gh,floor]
theorem Bench.lowCore60 (v:Bench h B e P Q a p x g)
  (he:e≤15) (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (tr:Trial H 4 P Q p w) (pos:0<d∨0<g)
  {ρ F:ℝ} (nn:0≤F)
  (kind:(w=1∧ρ=1)∨(w=2∧ρ=5/6∧d=0∧fan54 P Q p 5) ∨
   (w=3∧ρ=1/2∧d=0∧shared53 P Q p) ∨
   (w=4∧ρ=1/2∧(89/10≤F∨0<d)∧shared53 P Q p))
  (fd:f.natDegree≤5)
  (fp:0<d→f.map (evalRingHom 0)≠0)
  (fa:0<d→∀i,X^(a i)∣form f 5 (P i) (Q i))
  (via:0<d→w=4→Trial f 5 P Q p 2):
  lowScope60 h B e P Q a p g≤lowCorePrice62 e+F+(if e=13 then (267/10:ℝ) else 27)*d:=by
 obtain ⟨u,eq,rc⟩:=v.toWall.reduce fac
 let M:=capW a p g 0
 let V:=2*g+3*d
 have pm (i:I):2*p i≤M i:=by unfold M capW capV;omega
 have mp (i:I):0<M i:=by unfold M capW capV;have:=eq i;omega
 have raw (i:I):X^(3*shade a d i+V)∣form B e (P i) (Q i):=by
  apply dvd_trans _ (v.raw i)
  apply pow_dvd_pow
  unfold V
  have:=eq i
  omega
 have data:Inputs H B 4 e P Q (shade a d) (fun i=>shade a d i+V) M:=by
  refine ⟨u.hd.le,u.hn,u.bd,u.rn,.inl pr,u.qn,u.pq,u.fn,u.eq,?_,?_⟩
  ·intro i
   unfold M capW capV V
   have:=eq i
   omega
  intro i
  refine ⟨B,v.bd,by simp,fun _=>rfl,?_⟩
  intro j _
  rw[show 2*shade a d j+(shade a d j+V)=3*shade a d j+V by omega]
  exact raw j
 have cov:lowCover60 p ρ (kernel P Q M):=by
  intro η
  rcases kind with ⟨_,rfl⟩|⟨_,rfl,_,fan⟩|⟨_,rfl,_,sh⟩|⟨_,rfl,_,sh⟩
  ·simpa using tr.covered v.pq (fun i=>show p i≤M i by have:=pm i;omega) η
  ·have r:=cover54 tr v.pq pm fan (.inr (.inl rfl)) η
   norm_num at r ⊢;exact r
  all_goals
   have r:=cover54 tr v.pq pm sh.fan (.inl rfl) η
   norm_num at r ⊢;exact r
 let z:ℝ:=zFlex60 e/Fintype.card I
 let S:=6*z*∑i,(shade a d i:ℝ)+6*z*etaFlex60 e*∑i,(p i:ℝ)-
   ((resultant H B 4 e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j+recovery60 e*g
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have zn:z*Fintype.card I=zFlex60 e:=div_mul_cancel₀ _ n
 have transfer (r:S+(if e=13 then (31/5:ℝ) else 123/10)*d≤lowCorePrice62 e+F):lowScope60 h B e P Q a p g≤
    lowCorePrice62 e+F+(if e=13 then (267/10:ℝ) else 27)*d:=by
  have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
   apply Finset.sum_congr rfl
   intro i _
   exact_mod_cast eq i
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
  unfold lowScope60
  simp only[ss,rc,Nat.cast_add,Nat.cast_mul]
  dsimp only[S,z,M] at r
  unfold z at zn
  linarith only[r,congrArg (fun t:ℝ=>t*d) zn,mul_le_mul_of_nonneg_right
    (lowBill60 e v.room he) (Nat.cast_nonneg (α:=ℝ) d)]
 apply transfer
 have ks (i:I):shade a d i+V=shade a d i+V:=rfl
 have en:(0:ℝ)≤6*etaFlex60 e:=by unfold etaFlex60;split<;>norm_num
 by_cases gg:0<g
 ·obtain ⟨R,T,A,U,rn,tn,an,_,ar,aw,ut,uo,vol,bd⟩:=data.lowDual60 mp tr ks (.inr rfl)
   (le_refl V) v.bd (v.prim gg) raw (etaFlex60 e) ρ en cov
  unfold V at vol bd
  push_cast at vol bd
  have vo:3*R+2*(g:ℝ)*T≤e:=by linarith only[vol,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) tn]
  by_cases wide:0<d
  ·refine highVertical63 (g:=g) v.room he wide rn nn ar aw ut uo ?_ (by intro;omega) (by rw[if_neg (by omega)];exact vol) ?_
   ·rcases kind with h|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨u,r,_⟩
    ·exact .inl h
    ·omega
    ·omega
    exact .inr ⟨u,r⟩
   intro l
   have b:=bd z l
   rw[zn] at b
   unfold S
   linarith only[b]
  have flat:(if e=13 then (31/5:ℝ) else 123/10)*d=0:=by
   rw[show d=0 by omega]
   simp
  rw[flat,add_zero]
  refine lowPositive60 gg v.room he rn an ar tn ut (D:=3*d) (by positivity) vo aw uo nn ?_ ?_
  ·rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,hf|hd,_⟩
   ·exact .inl ⟨by norm_num,rfl⟩
   ·exact .inr (.inl ⟨by norm_num,rfl⟩)
   ·exact .inr (.inr (.inl ⟨by norm_num,rfl⟩))
   ·exact .inr (.inr (.inr (.inl ⟨by norm_num,rfl,hf⟩)))
   exact .inr (.inr (.inr (.inr ⟨by norm_num,rfl,by
    linarith only[show (1:ℝ)≤d by exact_mod_cast hd]⟩)))
  intro l
  have b:=bd z l
  rw[zn] at b
  unfold S
  linarith only[b]
 have hd:0<d:=by omega
 have pay(i:I):X^(1*shade a d i+d)∣form f 5 (P i) (Q i):=by
  apply dvd_trans _ (fa hd i)
  exact pow_dvd_pow _ (by have:=eq i;omega)
 obtain ⟨R,T,A,U,rn,tn,an,_,ar,aw,via2,ut,uo,vol,bd⟩:=data.lowProjectedPair67 mp tr ks (.inl rfl)
   (show d≤V by unfold V;omega) fd (fp hd) pay (etaFlex60 e) ρ en cov
 have g0:g=0:=by omega
 have he':=v.room
 refine highVertical63 (g:=g) he' he hd rn nn ar aw ut uo ?_ ?_ ?_ ?_
 ·rcases kind with h|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨u,r,_⟩
  ·exact .inl h
  ·omega
  ·omega
  exact .inr ⟨u,r⟩
 ·intro _
  rcases kind with ⟨hw,_⟩|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨u,_⟩
  ·rw[hw] at aw
   norm_num at aw
   linarith only[aw]
  ·omega
  ·omega
  refine via2 ⟨f,fd,?_,via hd u⟩
  intro i
  exact dvd_trans (pow_dvd_pow _ (by have:=eq i;omega:shade a d i≤a i)) (fa hd i)
 ·rw[g0]
  norm_num at vol ⊢
  linarith only[vol]
 intro l
 have b:=bd z l
 rw[zn] at b
 unfold V at b
 unfold S
 push_cast at b
 linarith only[b]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end UnitFlexLowZero60
