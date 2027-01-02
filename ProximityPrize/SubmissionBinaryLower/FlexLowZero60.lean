import ProximityPrize.SubmissionBinaryLower.FlexLowBound60
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
variable {h H B f:L[X][X]}{e g d w:ℕ}{P Q:I->L[X]}{a p:I->ℕ}{x:L}
def uqx(h B:L[X][X])(e:ℕ)(P Q:I->L[X])(a p:I->ℕ)(g:ℕ):ℝ:=
 let z:ℝ:=UT e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*ue3 e*∑i,(p i:ℝ)+uhc e*g-
 ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (ad6 a p g 0) i j)
lemma l1B(e:ℕ)(u:13<=e)(v:e<=15):
 6*UT e-(e:ℝ)-(if e=13 then (123/10:ℝ) else if e=14 then 244/10 else 123/10)<=(if e=13 then (25/2:ℝ) else if e=14 then 15 else 27):=by
 interval_cases e<;>norm_num[UT]
private lemma hNQ{S R T A U ρ F:ℝ}(he:13<=e)(hi:e<=15)(i:0<d)(P:0<=R)
 (v:0<=F)(s:A<=R)(m:A<=w)(Q:U<=T)(D:U<=ρ)
 (k:w=1->d<=2) (p:(w=1/\ρ=1)\/(w=4/\ρ=1/2))(t:g=0->A<=2)
 (a:3*R+(2*(g:ℝ)+3*d)*T<=(if g=0 then (15:ℝ) else e))
 (bd:∀l:ℝ,S<=3*(ue3 e)^2*ρ+6*ue3 e*A+uhc e*g-
     (2*(g:ℝ)+3*d)*R+6*l*(R-UT e+ue3 e*U)+3*l^2*T):
 S+(if e=13 then (123/10:ℝ) else if e=14 then 244/10 else 123/10)*d<=unT e+F:=by
 have W:(if g=0 then (15:ℝ) else e)<=15:=by split<;>norm_cast<;>omega
 have C:0<=2*(g:ℝ)+3*d:=by positivity
 have f:=a.trans W
 have n:=mul_le_mul_of_nonneg_left f C
 have G:=mul_le_mul_of_nonneg_left Q C
 have z:=mul_le_mul_of_nonneg_left D C
 have x:(1:ℝ)<=d:=by exact_mod_cast i
 have L:0<=(g:ℝ):=by positivity
 have ru:ρ<=1:=by rcases p with ⟨_,rfl⟩|⟨_,rfl⟩<;>norm_num
 have b:=bd ((2*(g:ℝ)+3*d)/3)
 by_cases B:4<=g
 ·have h:(4:ℝ)<=g:=by exact_mod_cast B
  rw[if_neg (by omega:¬g=0)] at a
  have n:=mul_le_mul_of_nonneg_left a C
  have f:=a
  by_cases H:e=14
  ·subst e
   norm_num[unT,uhc,UT,ue3] at b n f ⊢
   rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·by_cases o:g=4/\d=1
    ·obtain⟨rfl,rfl⟩:=o
     have J:=bd (117/25)
     norm_num[unT,uhc,UT,ue3] at J m a D ⊢
     linarith only[J,a,s,m,Q,D,v]
    have I:5<=(g:ℝ)+d-1:=by
     have O:6<=g+d:=by omega
     have hr:(6:ℝ)<=(g:ℝ)+d:=by exact_mod_cast O
     linarith only[hr]
    linarith only[b,s,n,f,G,v,h,x,I]
   linarith only[b,s,n,f,G,v,h,x]
  interval_cases e<;>try contradiction
  all_goals norm_num[unT,uhc,UT,ue3] at b n f ⊢<;>
    linarith only[b,s,n,f,G,ru,v,h,x]
 have K:(g:ℝ)<=3:=by exact_mod_cast (by omega:g<=3)
 rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·by_cases o:e=14/\g≠0
  ·obtain⟨rfl,gp⟩:=o
   rw[if_neg gp] at a
   have c:=mul_le_mul_of_nonneg_left a C
   norm_num[unT,uhc,UT,ue3] at c b z m a ⊢
   have O:=k rfl
   have q:=bd ((2*(g:ℝ)+3*d)*117/275)
   have g3:g<=3:=by omega
   interval_cases d <;> interval_cases g <;> try contradiction
   all_goals
    norm_num[unT,uhc,UT,ue3] at q a ⊢
    linarith only[q,m,D,a,v,s]
  have gg:e=14->(g:ℝ)=0:=by intro h;rw[show g=0 by omega,Nat.cast_zero]
  by_cases N:e=14
  ·subst e
   norm_num[unT,uhc,UT,ue3] at b z m ⊢
   have gz:g=0:=by omega
   have h:=k rfl
   have q:=bd ((3*(d:ℝ))*117/300)
   subst g
   interval_cases d <;> norm_num[unT,uhc,UT,ue3] at q a ⊢ <;> linarith only[q,m,D,a,v,s]
  interval_cases e<;>try contradiction
  all_goals norm_num[unT,uhc,UT,ue3] at b z m ⊢<;>
    linarith only[b,m,n,z,v,K,x,L,G,f,s]
 by_cases zero:g=0
 ·have V:(g:ℝ)=0:=by rw[zero,Nat.cast_zero]
  have u:=t zero
  have r:=bd ((if e=13 then (11/20:ℝ) else 7/10)*(2*(g:ℝ)+3*d))
  have j:=mul_le_mul_of_nonneg_right (show 3<=2*(g:ℝ)+3*d by linarith only[L,x]) P
  interval_cases e<;>norm_num[unT,uhc,UT,ue3] at r z m ⊢<;>
    linarith only[r,s,u,n,z,v,V,x,j]
 have M:(1:ℝ)<=g:=by exact_mod_cast (by omega:1<=g)
 rw[if_neg zero] at a
 have n:=mul_le_mul_of_nonneg_left a C
 have r:=bd ((if e=13 then (13:ℝ)/20 else 3/4)*(2*(g:ℝ)+3*d))
 have j:=mul_le_mul_of_nonneg_right (show 5<=2*(g:ℝ)+3*d by linarith only[M,x]) P
 interval_cases e<;>norm_num[unT,uhc,UT,ue3] at r n z m ⊢<;>
   linarith only[r,s,m,n,z,v,M,x,K,j]
lemma aNz.diX(v:aNz h B e P Q a p x g)
  (N:e<=15)(wa:h=C (X^d)*H)(pr:H.map (evalRingHom 0)≠0)
  (G:KO H 4 P Q p w)(we:0<d\/0<g)
  {ρ F:ℝ}(nn:0<=F)
  (k:w=1->d<=2) (c:(w=1/\ρ=1)\/(w=2/\ρ=3/4/\d=0/\aHz P Q p 3) \/
   (w=4/\ρ=1/2/\uwB P Q p))
  (fd:f.natDegree<=5)
  (fp:0<d->f.map (evalRingHom 0)≠0)
  (O:0<d\/w=4->∀i,X^(a i)∣form f 5 (P i) (Q i))
  (J:w=4->KO f 5 P Q p 2):
  uqx h B e P Q a p g<=unT e+F+(if e=13 then (25/2:ℝ) else if e=14 then 15 else 27)*d:=by
 obtain⟨u,eq,rc⟩:=v.toWall.reduce wa
 let M:=ad6 a p g 0
 let V:=2*g+3*d
 have pm (i:I):2*p i<=M i:=by unfold M ad6 aoi;omega
 have mp (i:I):0<M i:=by unfold M ad6 aoi;have:=eq i;omega
 have raw (i:I):X^(3*avW a d i+V)∣form B e (P i) (Q i):=by
  apply dvd_trans _ (v.raw i)
  apply pow_dvd_pow
  unfold V
  have:=eq i
  omega
 have o:aiO H B 4 e P Q (avW a d) (fun i=>avW a d i+V) M:=by
  refine⟨u.hd.le,u.hn,u.bd,u.rn,.inl pr,u.qn,u.pq,u.fn,u.eq,?_,?_⟩
  ·intro i
   unfold M ad6 aoi V
   have:=eq i
   omega
  intro i
  refine⟨B,v.bd,by simp,fun _=>rfl,?_⟩
  intro j _
  rw[show 2*avW a d j+(avW a d j+V)=3*avW a d j+V by omega]
  exact raw j
 have q:diY p ρ (kernel P Q M):=by
  intro η
  rcases c with ⟨_,rfl⟩|⟨_,rfl,_,fan⟩|⟨_,rfl,sh⟩
  ·simpa using G.covered v.pq (fun i=>show p i<=M i by have:=pm i;omega) η
  ·have r:=ux5 G v.pq pm fan (.inr (.inr (.inl rfl))) η
   norm_num at r ⊢;exact r
  all_goals
   have r:=ux5 G v.pq pm sh.fan (.inl rfl) η
   norm_num at r ⊢;exact r
 let z:ℝ:=UT e/Fintype.card I
 let S:=6*z*∑i,(avW a d i:ℝ)+6*z*ue3 e*∑i,(p i:ℝ)-
   ((resultant H B 4 e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j+uhc e*g
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have L:z*Fintype.card I=UT e:=div_mul_cancel₀ _ n
 have m (r:S+(if e=13 then (123/10:ℝ) else if e=14 then 244/10 else 123/10)*d<=unT e+F):uqx h B e P Q a p g<=
    unT e+F+(if e=13 then (25/2:ℝ) else if e=14 then 15 else 27)*d:=by
  have ss:(∑i,(a i:ℝ))=∑i,((avW a d i:ℝ)+(d:ℝ)):=by
   apply Finset.sum_congr rfl
   intro i _
   exact_mod_cast eq i
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
  unfold uqx
  simp only[ss,rc,Nat.cast_add,Nat.cast_mul]
  dsimp only[S,z,M] at r
  unfold z at L
  linarith only[r,congrArg (fun t:ℝ=>t*d) L,mul_le_mul_of_nonneg_right
    (l1B e v.room N) (Nat.cast_nonneg (α:=ℝ) d)]
 apply m
 have ks (i:I):avW a d i+V=avW a d i+V:=rfl
 have en:(0:ℝ)<=6*ue3 e:=by unfold ue3;split_ifs<;>norm_num
 by_cases gg:0<g
 ·obtain⟨R,T,A,U,rn,tn,an,_,ar,aw,via2,ut,uo,vol,bd⟩:=o.ftQ mp G ks (.inr rfl)
   (le_refl V) v.bd (v.prim gg) raw (ue3 e) ρ en q
  unfold V at vol bd
  push_cast at vol bd
  have vo:3*R+2*(g:ℝ)*T<=e:=by linarith only[vol,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) tn]
  by_cases K:0<d
  ·refine hNQ (g:=g) v.room N K rn nn ar aw ut uo k ?_ (by intro;omega) (by rw[if_neg (by omega)];exact vol) ?_
   ·rcases c with h|⟨_,_,h,_⟩|⟨u,r,_⟩
    ·exact .inl h
    ·omega
    exact .inr ⟨u,r⟩
   intro l
   have b:=bd z l
   rw[L] at b
   unfold S
   linarith only[b]
  have s:(if e=13 then (123/10:ℝ) else if e=14 then 244/10 else 123/10)*d=0:=by
   rw[show d=0 by omega]
   simp
  rw[s,add_zero]
  have wc:∃W ρ':ℝ,A<=W/\ρ<=ρ'/\((W=1/\ρ'=1)\/(W=2/\ρ'=3/4)):=by
   rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩|⟨u,rfl,_⟩
   ·exact⟨1,1,by simpa using aw,le_rfl,.inl ⟨rfl,rfl⟩⟩
   ·exact⟨2,3/4,by simpa using aw,le_rfl,.inr ⟨rfl,rfl⟩⟩
   refine⟨2,3/4,via2 ⟨f,fd,?_,J u⟩,by norm_num,.inr ⟨rfl,rfl⟩⟩
   intro i
   exact dvd_trans (pow_dvd_pow _ (by have:=eq i;omega:avW a d i<=a i)) (O (.inr u) i)
  obtain⟨W,ρ',aw',wide',case'⟩:=wc
  refine l1F gg v.room N rn an ar tn ut (D:=3*d) (by positivity) vo aw' (uo.trans wide') nn case' ?_
  intro l
  have b:=bd z l
  rw[L] at b
  unfold S
  linarith only[b,mul_le_mul_of_nonneg_left wide' (show 0<=3*(ue3 e)^2 by positivity)]
 have hd:0<d:=by omega
 have wd(i:I):X^(1*avW a d i+d)∣form f 5 (P i) (Q i):=by
  apply dvd_trans _ (O (.inl hd) i)
  exact pow_dvd_pow _ (by have:=eq i;omega)
 obtain⟨R,T,A,U,rn,tn,an,_,ar,aw,via2,ut,uo,vol,bd⟩:=o.ftQ mp G ks (.inl rfl)
   (show d<=V by unfold V;omega) fd (fp hd) wd (ue3 e) ρ en q
 have g0:g=0:=by omega
 have wb:=v.room
 refine hNQ (g:=g) wb N hd rn nn ar aw ut uo k ?_ ?_ ?_ ?_
 ·rcases c with h|⟨_,_,h,_⟩|⟨u,r,_⟩
  ·exact .inl h
  ·omega
  exact .inr ⟨u,r⟩
 ·intro _
  rcases c with ⟨hw,_⟩|⟨_,_,h,_⟩|⟨u,_⟩
  ·rw[hw] at aw
   norm_num at aw
   linarith only[aw]
  ·omega
  refine via2 ⟨f,fd,?_,J u⟩
  intro i
  exact dvd_trans (pow_dvd_pow _ (by have:=eq i;omega:avW a d i<=a i)) (O (.inl hd) i)
 ·rw[g0]
  norm_num at vol ⊢
  linarith only[vol]
 intro l
 have b:=bd z l
 rw[L] at b
 unfold V at b
 unfold S
 push_cast at b
 linarith only[b]
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])}(N:Ra (F:=L) d)
variable {I:Type} [Fintype I]{h H f B:L[X][X]}{e d₀ g w c:ℕ}{P Q:I->L[X]}
 {a p:I->ℕ}{x:L}{z:ℝ}
lemma mE5{A B D:L[X]}(c:h=C A*X^4+C B*X^2+C D)
  (b:¬(X∣B/\X∣h.eval (C x))):
  ∃T:L[X],T.eval 0=x/\¬X^3∣h.eval T:=by
 by_cases a:X^3∣h.eval (C x)
 case neg=>exact⟨C x,eval_C,a⟩
 refine⟨C x+X,by simp,fun d=>b ⟨?_,dvd_trans (dvd_pow_self _ (by decide)) a⟩⟩
 rw[dIe c] at d
 have q:(X:L[X])^3∣B*X^2:=
  (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3<=4)) A)).mp ((dvd_add_right a).mp d)
 rw[show (3:ℕ)=1+2 by decide,pow_add,pow_one] at q
 exact(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
variable [Nonempty I] [Infinite L]
lemma l1E(r:aCt h B e P Q a p 1 0 0 0):
 uqx h B e P Q a p 0<=unT e:=by
 have b (i:I):3*a i+0+0*p i<=ad6 a p 0 0 i:=by unfold ad6 aoi;omega
 have d (i:I):p i<=ad6 a p 0 0 i:=by unfold ad6 aoi;omega
 have q:=r.aY0 b d (ue3 e) (UT e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 unfold uqx unT
 by_cases c:e=13
 ·simp only[if_pos c,ue3,UT] at q ⊢;norm_num at q ⊢;linarith only[q]
 ·unfold ue3 UT at q ⊢;split_ifs at q ⊢<;>norm_num at q ⊢<;>linarith only[q]
lemma l15{k:ℕ}{W F:ℝ}{u:ℕ}
 (r:aCt h B e P Q a p w 0 c u)(g:c<=2)
 (f:aHz P Q p k)(j:k=1\/k=5\/k=3\/k=2)
 (b:u3j h 4 P Q p w W)
 (kO:3*(ue3 e)^2*((k:ℝ)/(k+1))+(6*ue3 e-(c:ℝ))*W+4*u<=F):
 uqx h B e P Q a p 0<=F:=by
 have d (i:I):3*a i+0+c*p i<=ad6 a p 0 0 i:=by
  unfold ad6 aoi
  have:=Nat.mul_le_mul_right (p i) g
  omega
 have l (i:I):2*p i<=ad6 a p 0 0 i:=by unfold ad6 aoi;omega
 have q:=r.hSO d l f j b (ue3 e) (UT e/Fintype.card I)
  (by unfold ue3;split_ifs<;>linarith only[show (c:ℝ)<=2 by exact_mod_cast g])
 norm_num[uqx] at q ⊢
 linarith only[q,kO]
lemma l12(r:aCt h B e P Q a p 2 0 0 0)
 (f:aHz P Q p 3)(bd:∀i,p i=1->a i<=2):
 uqx h B e P Q a p 0<=uiI e-1:=by
 have d (i:I):3*a i+0+0*p i<=ad6 a p 0 0 i:=by unfold ad6 aoi;omega
 have g (i:I):2*p i<=ad6 a p 0 0 i:=by unfold ad6 aoi;omega
 have v:aiO h B 4 e P Q a a (ad6 a p 0 0):=by
  have b:azl a p 0 0=a:=by funext i;simp[azl]
  simpa only[b,pow_zero,map_one,one_mul] using r.inputs d
 have q:=v.lOA g f bd r.aln (c:=0) (V:=0) (fun i=>by simp) (by omega)
  (ue3 e) (UT e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 have k:3*(ue3 e)^2*(3/4)+6*ue3 e*(3/4*2)<=uiI e-1:=by
  unfold ue3 uiI;split_ifs<;>norm_num
 norm_num[uqx] at q ⊢
 linarith only[q,k]
