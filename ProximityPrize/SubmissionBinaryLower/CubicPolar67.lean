import ProximityPrize.SubmissionBinaryLower.B6401KerD2
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ProximityPrize.SubmissionBinaryLower.upb
open Polynomial ubi ubw
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {K:Type*} [Field K] [CharP K 2]
def slope(x:K)(P:K[X]):K[X][X]:=
 C P.derivative+C (X-C x)*X
def lineMap(P:K[X])(R:K[X][X]):ContactPoly K →+* K[X][X]:=
 eval₂RingHom (C.comp (evalRingHom P)) R
def a2y(x y:K)(P:K[X])(R:K[X][X]):LocalPoly K →+* K[X][X]:=
 eval₂RingHom
  (eval₂RingHom (eval₂RingHom (C.comp C) R)
   (C (P-C y)-C (X-C x)*R))
  (C (X-C x)^2)
private lemma ceq{L:Type*} [CommRing L] [CharP L 2](a b:L):
    (a-b)^2=a^2+b^2:=by
 calc
  _=a^2+b^2-2*a*b:=by ring
  _=_:=by rw[show (2:L)=0 from CharTwo.two_eq_zero];ring
private lemma esA{L:Type*} [CommRing L] [CharP L 2](a:L):a+a=0:=by
 rw[<- two_mul,CharTwo.two_eq_zero,zero_mul]
private lemma iGx(x y:K)(P:K[X])(R:K[X][X])(e:ℕ×ℕ×ℕ×ℕ):
   a2y x y P R (udF x y e)=lineMap P R (ucS e):=by
 have d (a:K):a2y x y P R (locC a)=C (C a):=by simp[a2y,locC]
 have f:a2y x y P R adW=R:=by simp[a2y,adW]
 have h:a2y x y P R aee=C (P-C y)- C (X-C x)*R:=by simp[a2y,aee]
 have g:a2y x y P R ags=C (X-C x)^2:=by simp[a2y,ags]
 have a:a2y x y P R (locC (x^2)+ags)=C X^2:=by
  rw[map_add,d,g,map_sub,ceq,map_pow,map_pow]
  rw[add_comm (C X^2),<- add_assoc,esA,zero_add]
 have b:a2y x y P R (locC (y^2)+localU)=C P^2:=by
  unfold localU
  rw[map_add,d,map_add,map_pow (a2y x y P R),map_mul,map_pow (a2y x y P R),h,g,f,ceq,mul_pow,add_assoc,
   esA,add_zero,map_sub,ceq,map_pow,map_pow,add_comm (C P^2),<-add_assoc,esA,zero_add]
 have c:a2y x y P R (locC y+locC x*adW+aee)=C P+C X*R:=by
  rw[map_add,map_add,d,map_mul,d,f,h,map_sub,map_sub]
  have j:(2:K[X][X])=0:=CharTwo.two_eq_zero
  linear_combination (C (C x)-C X)*R*j
 have r:lineMap P R cR=R:=by simp[lineMap,cR]
 have u:lineMap P R cX=C X:=by simp[lineMap,cX]
 have v:lineMap P R cY=C P:=by simp[lineMap,cY]
 unfold ucS udF
 rw[map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,f,c,a,b]
 simp only[map_mul,map_pow,map_add,r,v,u]
lemma iWQ{x y:K}{P:K[X]}(a:P.eval x=y)
    {k:ℕ}{H:LocalPoly K}(b:twOrdGE H k):
    C (X-C x)^(2*k)∣a2y x y P (slope x P) H:=by
 have g:C (X-C x)^2∣C (P-C y)-C (X-C x)*slope x P:=by
  have c:=map_dvd (C:K[X] →+* K[X][X]) (hSX x P)
  rw[map_pow,map_sub _ (P-C (P.eval x)),map_mul,a] at c
  rw[slope,mul_add,<- sub_sub,<- mul_assoc,<- sq]
  exact dvd_sub c (dvd_mul_right _ _)
 rw[a2y]
 change C (X-C x)^(2*k)∣eval₂ _ _ H
 rw[eval₂_eq_sum_range]
 apply Finset.dvd_sum;intro p _
 change C (X-C x)^(2*k)∣eval₂ _ _ (H.coeff p)*_
 rw[eval₂_eq_sum_range,Finset.sum_mul]
 apply Finset.dvd_sum;intro q _
 by_cases h:p+q<k
 ·have j:(H.coeff p).coeff q=0:=b p q h
  simp[j]
 ·have d:C (X-C x)^(2*q)∣(C (P-C y)-C (X-C x)*slope x P)^q:=by
   rw[pow_mul];exact pow_dvd_pow_of_dvd g q
  have e:C (X-C x)^(2*p)=(C (X-C x)^2)^p:=by rw[pow_mul]
  have f:C (X-C x)^(2*k)∣C (X-C x)^(2*q)*C (X-C x)^(2*p):=by
   rw[<-pow_add];exact pow_dvd_pow _ (by omega)
  rw[<-e,mul_assoc]
  exact f.trans (dvd_mul_of_dvd_right (mul_dvd_mul d dvd_rfl) _)
lemma iH9{x y:K}{P:K[X]}{w W k:ℕ}(b:P.eval x=y)
   (f:KerDIdx w W 3->K)
   (c:twOrdGE (∑ e,locC (f e)*udF x y e.1) k):
   C (X-C x)^(2*k)∣lineMap P (slope x P) (∑ e,cC (f e)*ucS e.1):=by
 have h:=iWQ b c
 have d (a:K):a2y x y P (slope x P) (locC a)=lineMap P (slope x P) (cC a):=by
  simp[lineMap,a2y,cC,locC]
 simpa only[map_sum,map_mul,d,iGx] using h
section
variable {L:Type*} [CommRing L]
def polar(Q:L[X]):L:=Q.coeff 0*Q.coeff 3-Q.coeff 1*Q.coeff 2
lemma four(Q:L[X])(a:Q.natDegree<=3):
  Q=C (Q.coeff 0)+C (Q.coeff 1)*X+C (Q.coeff 2)*X^2+C (Q.coeff 3)*X^3:=by
 conv_lhs=>rw[Q.as_sum_range_C_mul_X_pow' (show Q.natDegree < 4 by omega)]
 simp[Finset.sum_range_succ]
private lemma iAF(a b c d:L):
  polar (C a+C b*X+C c*X^2+C d*X^3)=a*d-b*c:=by
 simp[polar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
lemma dzY[IsDomain L](Q:L[X])
    (m:Irreducible Q)(f:Q.natDegree=3)(p:Prime Q):polar Q≠0:=by
 intro o
 let a:=Q.coeff 0
 let b:=Q.coeff 1
 let c:=Q.coeff 2
 let d:=Q.coeff 3
 have e:d≠0:=by
  change Q.coeff 3≠0
  rw[<-f,coeff_natDegree];exact leadingCoeff_ne_zero.mpr m.ne_zero
 have l:a*d=b*c:=sub_eq_zero.mp o
 have n:Q∣(C c+C d*X)*(C b+C d*X^2):=by
  refine⟨C d, ?_⟩
  have g:C a*C d=C b*C c:=by rw[<- map_mul,l,map_mul]
  conv_rhs=>rw[four Q f.le]
  change (C c+C d*X)*(C b+C d*X^2)=
    (C a+C b*X+C c*X^2+C d*X^3)*C d
  linear_combination -g
 have j:(C c+C d*X).natDegree=1:=by
  rw[add_comm,natDegree_add_eq_left_of_natDegree_lt]
  ·simp[e]
  ·simp[e]
 have k:(C b+C d*X^2).natDegree=2:=by
  rw[add_comm,natDegree_add_eq_left_of_natDegree_lt]
  ·simp[e]
  ·simp[e]
 rcases p.dvd_or_dvd n with h|h
 ·have:=natDegree_le_of_dvd h (by intro z;rw[z,natDegree_zero] at j;omega)
  omega
 ·have:=natDegree_le_of_dvd h (by intro z;rw[z,natDegree_zero] at k;omega)
  omega
lemma lnX[CharP L 2](a b c d u v:L):
   polar (C a+C b*(C u+C v*X)+C c*(C u+C v*X)^2+C d*(C u+C v*X)^3)
    = v^3*(a*d-b*c):=by
 have f:(C u+C v*X)^2=C u^2+(C v*X)^2:=by
  rw[add_sq,show (2:L[X])=0 from CharTwo.two_eq_zero]
  ring
 have e:C a+C b*(C u+C v*X)+C c*(C u+C v*X)^2+C d*(C u+C v*X)^3=
    C (a+b*u+c*u^2+d*u^3)+C (v*(b+d*u^2))*X+C (v^2*(c+d*u))*X^2+C (v^3*d)*X^3:=by
  rw[show (C u+C v*X)^3=(C u+C v*X)^2*(C u+C v*X) from pow_succ _ 2,f]
  simp only[map_add,map_mul,map_pow];ring
 rw[e,iAF];ring
end
lemma l8d{x y:K}{P:K[X]}{w W k:ℕ}(d:P.eval x=y)
   (f:KerDIdx w W 3->K)(Q:ContactPoly K)
   (m:Q= ∑ e,cC (f e)*ucS e.1)(n:Q.natDegree<=3)
   (l:twOrdGE (∑ e,locC (f e)*udF x y e.1) k):
   (X-C x)^(4*k-3)∣(polar Q).eval P:=by
 have b:=iH9 d f l
 rw[<-m] at b
 let H:=lineMap P (slope x P) Q
 have e:polar H=(X-C x)^3*(polar Q).eval P:=by
  change polar (lineMap P (slope x P) Q)=_
  conv_lhs=>rw[four Q n]
  have c (g:BiPoly K):lineMap P (slope x P) (C g)=C (g.eval P):=by simp[lineMap]
  have r:lineMap P (slope x P) X=slope x P:=by simp[lineMap]
  simp only[map_add,map_mul,map_pow,c,r]
  unfold slope
  rw[lnX]
  simp only[polar,eval_mul,eval_sub]
 have a (j:ℕ):(X-C x)^(2*k)∣H.coeff j:=by
  change C (X-C x)^(2*k)∣H at b
  rw[<- map_pow] at b
  obtain⟨G,hG⟩ := b
  rw[hG,coeff_C_mul];exact dvd_mul_right _ _
 have h:(X-C x)^(4*k)∣polar H:=by
  rw[show 4*k=2*k+2*k by omega,pow_add]
  exact dvd_sub (mul_dvd_mul (a 0) (a 3)) (mul_dvd_mul (a 1) (a 2))
 by_cases o:k=0
 ·simp[o]
 rw[e,show 4*k=3+(4*k-3) by omega,pow_add] at h
 exact(mul_dvd_mul_iff_left (pow_ne_zero 3 (X_sub_C_ne_zero x))).mp h
open ukp
private lemma dC6{Q:ContactPoly K}{w W:ℕ}(d:wdeg w Q<=W)
    {P:K[X]}(b:P.natDegree<=w)(j:ℕ):
    ((Q.coeff j).eval P).natDegree<=W-j*(w-1):=by
 rw[eval_eq_sum_range]
 refine natDegree_sum_le_of_forall_le _ _ fun i _=> ?_
 by_cases a:(Q.coeff j).coeff i=0
 ·simp[a]
 ·refine natDegree_mul_le.trans ?_
  have h:=(uoe _ _ _).mp (hTG d j) i _
    (leadingCoeff_ne_zero.mpr a)
  have c:(P^i).natDegree<=i*w:=natDegree_pow_le.trans (Nat.mul_le_mul_left i b)
  omega
lemma iGi{ι:Type*} [DecidableEq ι] [Fintype ι]{w W:ℕ}
    (x:ι ↪ K)(y:ι->K)(S:Finset ι){P:K[X]}(a:P.natDegree<=w)
    (c: ∀ i∈S,P.eval (x i)=y i)
    (f:KerDIdx w W 3->K)(Q:ContactPoly K)
    (g:Q= ∑ e,cC (f e)*ucS e.1)(j:Q.natDegree<=3)
    (b:wdeg w Q<=W)(q:3*(w-1)<=W)
    (l:(polar Q).eval P≠0)
    (k:ι->ℕ)(d: ∀ i,twOrdGE (∑ e,locC (f e)*udF (x i) (y i) e.1) (k i)):
    (∑ i,if i∈S then 4*k i-3 else 0)<=2*W-3*(w-1):=by
 refine(uxL x Finset.univ _ l _ ?_).trans ?_
 ·intro i _
  split_ifs with h
  ·exact l8d (c i h) f Q g j (d i)
  ·simp
 ·rw[polar,eval_sub,eval_mul,eval_mul]
  have m:=dC6 b a 0
  have n:=dC6 b a 1
  have o:=dC6 b a 2
  have p:=dC6 b a 3
  apply(natDegree_sub_le _ _).trans
  apply max_le<;>apply natDegree_mul_le.trans<;>omega
lemma f4o{L:Type*} [CommRing L] [IsDomain L](Q:ContactPoly L)
    {w W B:ℕ}(d:wdeg w Q<=W)(bound:W < (B+1)*w):
    (polar Q).natDegree<=B+B:=by
 have h (j:ℕ):(Q.coeff j).natDegree<=B:=by
  by_cases b:Q.coeff j=0
  ·simp[b]
  have a:=(ug4 _ _ _).mp d j _ _
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr b))
  by_contra! c
  have e:(B+1)*w<=(Q.coeff j).natDegree*w:=Nat.mul_le_mul_right w (Nat.succ_le_of_lt c)
  omega
 exact(natDegree_sub_le _ _).trans (max_le
  (natDegree_mul_le.trans (Nat.add_le_add (h 0) (h 3)))
  (natDegree_mul_le.trans (Nat.add_le_add (h 1) (h 2))))
lemma iBq(Q:ContactPoly K[X]){H:ℕ}(c:wYZ 1 Q<=H)(j i:ℕ):
    (((polar Q).coeff j).coeff i).natDegree<=H+H:=by
 have h (a b:ℕ):(((Q.coeff a*Q.coeff b).coeff j).coeff i).natDegree<=H+H:=by
  rw[coeff_mul,udi]
  refine natDegree_sum_le_of_forall_le _ _ fun r _=> ?_
  simp only[Function.comp_apply,coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun s _=> ?_
  exact natDegree_mul_le.trans (Nat.add_le_add (unG c a r.1 s.1)
    (unG c b r.2 s.2))
 rw[polar,coeff_sub,coeff_sub]
 exact(natDegree_sub_le _ _).trans (max_le (h 0 3) (h 1 2))
lemma aYZ(Q:ContactPoly K[X])(P:K[X])(z:K):
  (polar (ubu Q z)).eval P=
   ((polar Q).map (Polynomial.mapRingHom (evalRingHom z))).eval P:=by
 simp[polar,ubu,coeff_map]
