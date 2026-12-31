import ProximityPrize.SubmissionBinaryLower.FlexLowBound60
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
variable {h H B f:L[X][X]}{e g d w:ℕ}{P Q:I->L[X]}{a p:I→ℕ}{x:L}
def uqx(h B:L[X][X])(e:ℕ)(P Q:I->L[X])(a p:I→ℕ)(g:ℕ):ℝ:=
 let z:ℝ:=ueJ e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*ue3 e*∑i,(p i:ℝ)+uhc e*g-
 ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (capW a p g 0) i j)
theorem uCV4(e:ℕ)(u:13<=e)(v:e<=15):
 6*ueJ e-(e:ℝ)-(if e=13 then (12:ℝ) else if e=14 then 234/10 else 123/10)<=(if e=13 then (14:ℝ) else if e=14 then 16 else 27):=by
 interval_cases e<;>norm_num[ueJ]
private theorem uAzs{S R T A U ρ F:ℝ}(he:13<=e)(hi:e<=15)(hd:0<d)(rn:0<=R)
 (nn:0<=F)(ar:A<=R)(aw:A<=w)(ut:U<=T)(uo:U<=ρ)
 (kind:(w=1/\ρ=1)\/(w=4/\ρ=1/2))(atZero:g=0->A<=2)
 (vol:3*R+(2*(g:ℝ)+3*d)*T<=(if g=0 then (15:ℝ) else e))
 (bd:∀l:ℝ,S<=3*(ue3 e)^2*ρ+6*ue3 e*A+uhc e*g-
     (2*(g:ℝ)+3*d)*R+6*l*(R-ueJ e+ue3 e*U)+3*l^2*T):
 S+(if e=13 then (12:ℝ) else if e=14 then 234/10 else 123/10)*d<=unT e+F:=by
 have ev:(if g=0 then (15:ℝ) else e)<=15:=by split<;>norm_cast<;>omega
 have vn:0<=2*(g:ℝ)+3*d:=by positivity
 have box:=vol.trans ev
 have bx:=mul_le_mul_of_nonneg_left box vn
 have vu:=mul_le_mul_of_nonneg_left ut vn
 have vp:=mul_le_mul_of_nonneg_left uo vn
 have gd:(1:ℝ)<=d:=by exact_mod_cast hd
 have gn:0<=(g:ℝ):=by positivity
 have ru:ρ<=1:=by rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩<;>norm_num
 have b:=bd ((2*(g:ℝ)+3*d)/3)
 by_cases large:4<=g
 ·have h:(4:ℝ)<=g:=by exact_mod_cast large
  rw[if_neg (by omega:¬g=0)] at vol
  have bx:=mul_le_mul_of_nonneg_left vol vn
  have box:=vol
  by_cases bad14:e=14
  ·subst e
   norm_num[unT,uhc,ueJ,ue3] at b bx box ⊢
   rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·by_cases edge:g=4/\d=1
    ·obtain⟨rfl,rfl⟩:=edge
     have ex:=bd (117/25)
     norm_num[unT,uhc,ueJ,ue3] at ex aw vol uo ⊢
     linarith only[ex,vol,ar,aw,ut,uo,nn]
    have gap:5<=(g:ℝ)+d-1:=by
     have hh:6<=g+d:=by omega
     have hr:(6:ℝ)<=(g:ℝ)+d:=by exact_mod_cast hh
     linarith only[hr]
    linarith only[b,ar,bx,box,vu,nn,h,gd,gap]
   linarith only[b,ar,bx,box,vu,nn,h,gd]
  interval_cases e<;>try contradiction
  all_goals norm_num[unT,uhc,ueJ,ue3] at b bx box ⊢<;>
    linarith only[b,ar,bx,box,vu,ru,nn,h,gd]
 have gh:(g:ℝ)<=3:=by exact_mod_cast (by omega:g<=3)
 rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·by_cases edge:e=14/\g≠0
  ·obtain⟨rfl,gp⟩:=edge
   rw[if_neg gp] at vol
   have c:=mul_le_mul_of_nonneg_left vol vn
   norm_num[unT,uhc,ueJ,ue3] at c b vp aw vol ⊢
   by_cases sm:2*g+3*d<=10
   ·have cut:2*(g:ℝ)+3*d<=10:=by exact_mod_cast sm
    linarith only[b,aw,c,vp,nn,gh,gd,gn,vu,vol,ar,cut]
   have cut:11<=2*(g:ℝ)+3*d:=by exact_mod_cast (by omega:11<=2*g+3*d)
   have disc:12<=2*(g:ℝ)+3*d\/(g:ℝ)<=2:=by exact_mod_cast (by omega:12<=2*g+3*d\/g<=2)
   rcases disc with dc|dc<;>
    linarith only[b,aw,c,vp,nn,gh,gd,gn,vu,vol,ar,cut,dc]
  have gg:e=14->(g:ℝ)=0:=by intro h;rw[show g=0 by omega,Nat.cast_zero]
  by_cases he14:e=14
  ·subst e
   norm_num[unT,uhc,ueJ,ue3] at b vp aw ⊢
   have gz:g=0:=by omega
   by_cases edge:d=4
   ·subst d g
    have ex:=bd (117/25)
    norm_num[unT,uhc,ueJ,ue3] at ex aw vol uo ⊢
    linarith only[ex,vol,ar,aw,ut,uo,nn]
   have sub:(d:ℝ)<=3\/5<=(d:ℝ):=by exact_mod_cast (by omega:d<=3\/5<=d)
   rcases sub with dd|dd<;>linarith only[b,aw,bx,vp,nn,gg rfl,gd,gn,vu,box,ar,dd]
  interval_cases e<;>try contradiction
  all_goals norm_num[unT,uhc,ueJ,ue3] at b vp aw ⊢<;>
    linarith only[b,aw,bx,vp,nn,gh,gd,gn,vu,box,ar]
 by_cases zero:g=0
 ·have eq:(g:ℝ)=0:=by rw[zero,Nat.cast_zero]
  have marked:=atZero zero
  have r:=bd ((if e=13 then (11/20:ℝ) else 7/10)*(2*(g:ℝ)+3*d))
  have floor:=mul_le_mul_of_nonneg_right (show 3<=2*(g:ℝ)+3*d by linarith only[gn,gd]) rn
  interval_cases e<;>norm_num[unT,uhc,ueJ,ue3] at r vp aw ⊢<;>
    linarith only[r,ar,marked,bx,vp,nn,eq,gd,floor]
 have go:(1:ℝ)<=g:=by exact_mod_cast (by omega:1<=g)
 rw[if_neg zero] at vol
 have bx:=mul_le_mul_of_nonneg_left vol vn
 have r:=bd ((if e=13 then (13:ℝ)/20 else 3/4)*(2*(g:ℝ)+3*d))
 have floor:=mul_le_mul_of_nonneg_right (show 5<=2*(g:ℝ)+3*d by linarith only[go,gd]) rn
 interval_cases e<;>norm_num[unT,uhc,ueJ,ue3] at r bx vp aw ⊢<;>
   linarith only[r,ar,aw,bx,vp,nn,go,gd,gh,floor]
theorem Bench.uAGP(v:Bench h B e P Q a p x g)
  (he:e<=15)(fac:h=C (X^d)*H)(pr:H.map (evalRingHom 0)≠0)
  (tr:Trial H 4 P Q p w)(pos:0<d\/0<g)
  {ρ F:ℝ}(nn:0<=F)
  (kind:(w=1/\ρ=1)\/(w=2/\ρ=3/4/\d=0/\fan54 P Q p 3) \/
   (w=4/\ρ=1/2/\uwB P Q p))
  (fd:f.natDegree<=5)
  (fp:0<d->f.map (evalRingHom 0)≠0)
  (fa:0<d\/w=4->∀i,X^(a i)∣form f 5 (P i) (Q i))
  (via:w=4->Trial f 5 P Q p 2):
  uqx h B e P Q a p g<=unT e+F+(if e=13 then (14:ℝ) else if e=14 then 16 else 27)*d:=by
 obtain⟨u,eq,rc⟩:=v.toWall.reduce fac
 let M:=capW a p g 0
 let V:=2*g+3*d
 have pm (i:I):2*p i<=M i:=by unfold M capW capV;omega
 have mp (i:I):0<M i:=by unfold M capW capV;have:=eq i;omega
 have raw (i:I):X^(3*shade a d i+V)∣form B e (P i) (Q i):=by
  apply dvd_trans _ (v.raw i)
  apply pow_dvd_pow
  unfold V
  have:=eq i
  omega
 have data:Inputs H B 4 e P Q (shade a d) (fun i=>shade a d i+V) M:=by
  refine⟨u.hd.le,u.hn,u.bd,u.rn,.inl pr,u.qn,u.pq,u.fn,u.eq,?_,?_⟩
  ·intro i
   unfold M capW capV V
   have:=eq i
   omega
  intro i
  refine⟨B,v.bd,by simp,fun _=>rfl,?_⟩
  intro j _
  rw[show 2*shade a d j+(shade a d j+V)=3*shade a d j+V by omega]
  exact raw j
 have cov:uAGQ p ρ (kernel P Q M):=by
  intro η
  rcases kind with ⟨_,rfl⟩|⟨_,rfl,_,fan⟩|⟨_,rfl,sh⟩
  ·simpa using tr.covered v.pq (fun i=>show p i<=M i by have:=pm i;omega) η
  ·have r:=ux5 tr v.pq pm fan (.inr (.inr (.inl rfl))) η
   norm_num at r ⊢;exact r
  all_goals
   have r:=ux5 tr v.pq pm sh.fan (.inl rfl) η
   norm_num at r ⊢;exact r
 let z:ℝ:=ueJ e/Fintype.card I
 let S:=6*z*∑i,(shade a d i:ℝ)+6*z*ue3 e*∑i,(p i:ℝ)-
   ((resultant H B 4 e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j+uhc e*g
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have zn:z*Fintype.card I=ueJ e:=div_mul_cancel₀ _ n
 have transfer (r:S+(if e=13 then (12:ℝ) else if e=14 then 234/10 else 123/10)*d<=unT e+F):uqx h B e P Q a p g<=
    unT e+F+(if e=13 then (14:ℝ) else if e=14 then 16 else 27)*d:=by
  have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
   apply Finset.sum_congr rfl
   intro i _
   exact_mod_cast eq i
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
  unfold uqx
  simp only[ss,rc,Nat.cast_add,Nat.cast_mul]
  dsimp only[S,z,M] at r
  unfold z at zn
  linarith only[r,congrArg (fun t:ℝ=>t*d) zn,mul_le_mul_of_nonneg_right
    (uCV4 e v.room he) (Nat.cast_nonneg (α:=ℝ) d)]
 apply transfer
 have ks (i:I):shade a d i+V=shade a d i+V:=rfl
 have en:(0:ℝ)<=6*ue3 e:=by unfold ue3;split_ifs<;>norm_num
 by_cases gg:0<g
 ·obtain⟨R,T,A,U,rn,tn,an,_,ar,aw,via2,ut,uo,vol,bd⟩:=data.uAiK mp tr ks (.inr rfl)
   (le_refl V) v.bd (v.prim gg) raw (ue3 e) ρ en cov
  unfold V at vol bd
  push_cast at vol bd
  have vo:3*R+2*(g:ℝ)*T<=e:=by linarith only[vol,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) tn]
  by_cases wide:0<d
  ·refine uAzs (g:=g) v.room he wide rn nn ar aw ut uo ?_ (by intro;omega) (by rw[if_neg (by omega)];exact vol) ?_
   ·rcases kind with h|⟨_,_,h,_⟩|⟨u,r,_⟩
    ·exact .inl h
    ·omega
    exact .inr ⟨u,r⟩
   intro l
   have b:=bd z l
   rw[zn] at b
   unfold S
   linarith only[b]
  have flat:(if e=13 then (12:ℝ) else if e=14 then 234/10 else 123/10)*d=0:=by
   rw[show d=0 by omega]
   simp
  rw[flat,add_zero]
  have lim:∃W ρ':ℝ,A<=W/\ρ<=ρ'/\((W=1/\ρ'=1)\/(W=2/\ρ'=3/4)):=by
   rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩|⟨u,rfl,_⟩
   ·exact⟨1,1,by simpa using aw,le_rfl,.inl ⟨rfl,rfl⟩⟩
   ·exact⟨2,3/4,by simpa using aw,le_rfl,.inr ⟨rfl,rfl⟩⟩
   refine⟨2,3/4,via2 ⟨f,fd,?_,via u⟩,by norm_num,.inr ⟨rfl,rfl⟩⟩
   intro i
   exact dvd_trans (pow_dvd_pow _ (by have:=eq i;omega:shade a d i<=a i)) (fa (.inr u) i)
  obtain⟨W,ρ',aw',wide',case'⟩:=lim
  refine uCV9 gg v.room he rn an ar tn ut (D:=3*d) (by positivity) vo aw' (uo.trans wide') nn case' ?_
  intro l
  have b:=bd z l
  rw[zn] at b
  unfold S
  linarith only[b,mul_le_mul_of_nonneg_left wide' (show 0<=3*(ue3 e)^2 by positivity)]
 have hd:0<d:=by omega
 have pay(i:I):X^(1*shade a d i+d)∣form f 5 (P i) (Q i):=by
  apply dvd_trans _ (fa (.inl hd) i)
  exact pow_dvd_pow _ (by have:=eq i;omega)
 obtain⟨R,T,A,U,rn,tn,an,_,ar,aw,via2,ut,uo,vol,bd⟩:=data.uAiK mp tr ks (.inl rfl)
   (show d<=V by unfold V;omega) fd (fp hd) pay (ue3 e) ρ en cov
 have g0:g=0:=by omega
 have he':=v.room
 refine uAzs (g:=g) he' he hd rn nn ar aw ut uo ?_ ?_ ?_ ?_
 ·rcases kind with h|⟨_,_,h,_⟩|⟨u,r,_⟩
  ·exact .inl h
  ·omega
  exact .inr ⟨u,r⟩
 ·intro _
  rcases kind with ⟨hw,_⟩|⟨_,_,h,_⟩|⟨u,_⟩
  ·rw[hw] at aw
   norm_num at aw
   linarith only[aw]
  ·omega
  refine via2 ⟨f,fd,?_,via u⟩
  intro i
  exact dvd_trans (pow_dvd_pow _ (by have:=eq i;omega:shade a d i<=a i)) (fa (.inl hd) i)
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
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])}(N:Native (F:=L) d)
variable {I:Type} [Fintype I]{h H f B:L[X][X]}{e d₀ g w c:ℕ}{P Q:I->L[X]}
 {a p:I→ℕ}{x:L}{z:ℝ}
theorem uDa7{A B D:L[X]}(src:h=C A*X^4+C B*X^2+C D)
  (thin:¬(X∣B/\X∣h.eval (C x))):
  ∃T:L[X],T.eval 0=x/\¬X^3∣h.eval T:=by
 by_cases bad:X^3∣h.eval (C x)
 case neg=>exact⟨C x,eval_C,bad⟩
 refine⟨C x+X,by simp,fun dv=>thin ⟨?_,dvd_trans (dvd_pow_self _ (by decide)) bad⟩⟩
 rw[walk51 src] at dv
 have q:(X:L[X])^3∣B*X^2:=
  (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3<=4)) A)).mp ((dvd_add_right bad).mp dv)
 rw[show (3:ℕ)=1+2 by decide,pow_add,pow_one] at q
 exact(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
variable [Nonempty I] [Infinite L]
theorem uCV8(r:Repair h B e P Q a p 1 0 0 0):
 uqx h B e P Q a p 0<=unT e:=by
 have cap (i:I):3*a i+0+0*p i<=capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):p i<=capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.tariff cap pm (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 unfold uqx unT
 by_cases he:e=13
 ·simp only[if_pos he,ue3,ueJ] at q ⊢;norm_num at q ⊢;linarith only[q]
 ·unfold ue3 ueJ at q ⊢;split_ifs at q ⊢<;>norm_num at q ⊢<;>linarith only[q]
theorem uCWG{k:ℕ}{W F:ℝ}{u:ℕ}
 (r:Repair h B e P Q a p w 0 c u)(hc:c<=2)
 (fan:fan54 P Q p k)(nk:k=1\/k=5\/k=3\/k=2)
 (route:u3j h 4 P Q p w W)
 (fee:3*(ue3 e)^2*((k:ℝ)/(k+1))+(6*ue3 e-(c:ℝ))*W+4*u<=F):
 uqx h B e P Q a p 0<=F:=by
 have cap (i:I):3*a i+0+c*p i<=capW a p 0 0 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) hc
  omega
 have pm (i:I):2*p i<=capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.uBO5 cap pm fan nk route (ue3 e) (ueJ e/Fintype.card I)
  (by unfold ue3;split_ifs<;>linarith only[show (c:ℝ)<=2 by exact_mod_cast hc])
 norm_num[uqx] at q ⊢
 linarith only[q,fee]
theorem uCWC(r:Repair h B e P Q a p 2 0 0 0)
 (fan:fan54 P Q p 3)(bd:∀i,p i=1->a i<=2):
 uqx h B e P Q a p 0<=unT e:=by
 have cap (i:I):3*a i+0+0*p i<=capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):2*p i<=capW a p 0 0 i:=by unfold capW capV;omega
 have v:Inputs h B 4 e P Q a a (capW a p 0 0):=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 have q:=v.uCCy pm fan bd r.trial (c:=0) (V:=0) (fun i=>by simp) (by omega)
  (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 have k:3*(ue3 e)^2*(3/4)+6*ue3 e*(3/4*2)<=unT e:=by
  unfold ue3 unT;split_ifs<;>norm_num
 norm_num[uqx] at q ⊢
 linarith only[q,k]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
