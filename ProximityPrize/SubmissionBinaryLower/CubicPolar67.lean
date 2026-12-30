import ProximityPrize.SubmissionBinaryLower.B6401KerD2
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ProximityPrize.SubmissionBinaryLower.upb
open Polynomial ubi ubw
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {K:Type*} [Field K] [CharP K 2]
def slope (x:K)(P:K[X]) : K[X][X] :=
 C P.derivative + C (X - C x) * X
def lineMap (P:K[X])(R:K[X][X]) : ContactPoly K →+* K[X][X] :=
 eval₂RingHom (C.comp (evalRingHom P)) R
def locMap (x y:K)(P:K[X])(R:K[X][X]) : LocalPoly K →+* K[X][X] :=
 eval₂RingHom
  (eval₂RingHom (eval₂RingHom (C.comp C) R)
   (C (P - C y) - C (X - C x) * R))
  (C (X - C x) ^ 2)
private lemma ceq {L:Type*} [CommRing L] [CharP L 2](a b:L) :
    (a-b)^2 = a^2+b^2:=by
 calc
  _ = a^2+b^2-2*a*b:=by ring
  _ = _:=by rw [show (2:L)=0 from CharTwo.two_eq_zero];ring
private lemma plusSelf {L:Type*} [CommRing L] [CharP L 2](a:L) : a + a = 0:=by rw [<- two_mul,CharTwo.two_eq_zero,zero_mul]
private lemma loc_basis (x y:K)(P:K[X])(R:K[X][X])(e:ℕ × ℕ × ℕ × ℕ) :
    locMap x y P R (udF x y e) = lineMap P R (ucS e):=by
 have d (a:K) : locMap x y P R (locC a) = C (C a):=by simp [locMap,locC]
 have f : locMap x y P R locR = R:=by simp [locMap,locR]
 have h : locMap x y P R locW = C (P-C y)- C (X-C x)*R:=by simp [locMap,locW]
 have g : locMap x y P R locT = C (X - C x) ^ 2:=by simp [locMap,locT]
 have a : locMap x y P R (locC (x^2)+locT) = C X ^ 2:=by
  rw [map_add,d,g,map_sub,ceq,map_pow,map_pow];rw [add_comm (C X ^ 2),<- add_assoc,plusSelf,zero_add]
 have b : locMap x y P R (locC (y^2)+localU) = C P ^ 2:=by
  unfold localU
  rw [map_add,d,map_add,map_pow (locMap x y P R),map_mul,map_pow (locMap x y P R),h,g,f,ceq,mul_pow,add_assoc,
    plusSelf,add_zero,map_sub,ceq,map_pow,map_pow,add_comm (C P ^ 2),<-add_assoc,plusSelf,zero_add]
 have c : locMap x y P R (locC y+locC x*locR+locW) = C P+C X*R:=by
  rw [map_add,map_add,d,map_mul,d,f,h,map_sub,map_sub];have h2 : (2:K[X][X])=0:=CharTwo.two_eq_zero;linear_combination (C (C x) - C X) * R * h2
 have r : lineMap P R cR = R:=by simp [lineMap,cR]
 have u : lineMap P R cX = C X:=by simp [lineMap,cX]
 have v : lineMap P R cY = C P:=by simp [lineMap,cY]
 unfold ucS udF;rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,f,c,a,b];simp only[map_mul,map_pow,map_add,r,v,u]
lemma loc_div {x y:K} {P:K[X]}(b:P.eval x = y)
    {k:ℕ} {H:LocalPoly K}(c : twOrdGE H k) :
    C (X-C x) ^ (2*k) ∣ locMap x y P (slope x P) H:=by
 have d:C (X-C x) ^ 2 ∣ C (P-C y) - C (X-C x) * slope x P:=by
  have a:=map_dvd (C:K[X] →+* K[X][X]) (uBOL x P);rw [map_pow,map_sub _ (P-C (P.eval x)),map_mul,b] at a;rw [slope,mul_add,<- sub_sub,<- mul_assoc,<- sq];exact dvd_sub a (dvd_mul_right _ _)
 rw [locMap];change C (X-C x) ^ (2*k) ∣ eval₂ _ _ H;rw [eval₂_eq_sum_range];apply Finset.dvd_sum;intro p _
 change C (X-C x) ^ (2*k) ∣ eval₂ _ _ (H.coeff p)*_;rw [eval₂_eq_sum_range,Finset.sum_mul];apply Finset.dvd_sum;intro q _
 by_cases h : p+q<k
 .have e : (H.coeff p).coeff q = 0:=c p q h
  simp [e]
 .have h1:C (X-C x)^(2*q)∣(C (P-C y)-C (X-C x)*slope x P)^q:=by
   rw [pow_mul];exact pow_dvd_pow_of_dvd d q
  have h2:C (X-C x)^(2*p)=(C (X-C x)^2)^p:=by rw [pow_mul]
  have h3:C (X-C x)^(2*k)∣C (X-C x)^(2*q)*C (X-C x)^(2*p):=by
   rw [<-pow_add];exact pow_dvd_pow _ (by omega)
  rw [<-h2,mul_assoc];exact h3.trans (dvd_mul_of_dvd_right (mul_dvd_mul h1 dvd_rfl) _)
lemma slope_div {x y:K} {P:K[X]} {w W k:ℕ}(b:P.eval x = y)(f:KerDIdx w W 3 -> K)(c : twOrdGE (∑ e,locC (f e) * udF x y e.1) k) :
    C (X-C x) ^ (2*k) ∣ lineMap P (slope x P) (∑ e,cC (f e)*ucS e.1):=by
 have h:=loc_div b c
 have lc (a:K) : locMap x y P (slope x P) (locC a) = lineMap P (slope x P) (cC a):=by
  simp [lineMap,locMap,cC,locC]
 simpa only [map_sum,map_mul,lc,loc_basis] using h
section
variable {L:Type*} [CommRing L]
def polar (Q:L[X]) : L:=Q.coeff 0 * Q.coeff 3 - Q.coeff 1 * Q.coeff 2
lemma four (Q:L[X])(a:Q.natDegree <= 3) :
    Q = C (Q.coeff 0) + C (Q.coeff 1)*X + C (Q.coeff 2)*X^2 + C (Q.coeff 3)*X^3:=by
 conv_lhs=>rw [Q.as_sum_range_C_mul_X_pow' (show Q.natDegree < 4 by omega)]
 simp [Finset.sum_range_succ]
private lemma polar_four (a b c d:L) :
    polar (C a + C b*X + C c*X^2 + C d*X^3) = a*d - b*c:=by
 simp [polar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
lemma polar_ne [IsDomain L](Q:L[X])(g:Irreducible Q)(f:Q.natDegree = 3)(k:Prime Q) : polar Q ≠ 0:=by
 intro j;let a:=Q.coeff 0;let b:=Q.coeff 1;let c:=Q.coeff 2;let d:=Q.coeff 3
 have e : d ≠ 0:=by
  change Q.coeff 3 ≠ 0;rw [<-f,coeff_natDegree];exact leadingCoeff_ne_zero.mpr g.ne_zero
 have he : a*d = b*c:=sub_eq_zero.mp j
 have i:Q ∣ (C c + C d*X)*(C b + C d*X^2):=by
  refine ⟨C d,?_⟩;have eq:C a * C d = C b * C c:=by rw [<- map_mul,he,map_mul]
  conv_rhs=>rw [four Q f.le]
  change (C c + C d*X)*(C b + C d*X^2) =
    (C a + C b*X + C c*X^2 + C d*X^3) * C d
  linear_combination -eq
 have h1 : (C c + C d*X).natDegree = 1:=by
  rw [add_comm,natDegree_add_eq_left_of_natDegree_lt]
  .simp [e]
  .simp [e]
 have h2 : (C b + C d*X^2).natDegree = 2:=by
  rw [add_comm,natDegree_add_eq_left_of_natDegree_lt]
  .simp [e]
  .simp [e]
 rcases k.dvd_or_dvd i with h|h
 .have:=natDegree_le_of_dvd h (by intro z;rw [z,natDegree_zero] at h1;omega)
  omega
 .have:=natDegree_le_of_dvd h (by intro z;rw [z,natDegree_zero] at h2;omega)
  omega
lemma uBbq [CharP L 2](a b c d u v:L) :
   polar (C a + C b * (C u + C v*X) + C c * (C u + C v*X)^2 + C d * (C u + C v*X)^3)
    = v^3 * (a*d-b*c):=by
 have e : (C u + C v*X)^2 = C u ^ 2 + (C v * X)^2:=by
  rw [add_sq,show (2:L[X])=0 from CharTwo.two_eq_zero];ring
 have eq:C a + C b * (C u + C v*X) + C c * (C u + C v*X)^2 + C d * (C u + C v*X)^3 =
    C (a+b*u+c*u^2+d*u^3) + C (v*(b+d*u^2))*X + C (v^2*(c+d*u))*X^2 + C (v^3*d)*X^3:=by
  rw [show (C u + C v*X)^3 = (C u + C v*X)^2*(C u + C v*X) from pow_succ _ 2,e];simp only[map_add,map_mul,map_pow];ring
 rw [eq,polar_four];ring
end
lemma uCdA {x y:K} {P:K[X]} {w W k:ℕ}(d:P.eval x = y)(f:KerDIdx w W 3 -> K)(Q:ContactPoly K)(l:Q = ∑ e,cC (f e)*ucS e.1)(m:Q.natDegree <= 3)(i : twOrdGE (∑ e,locC (f e) * udF x y e.1) k) :
    (X-C x)^(4*k-3) ∣ (polar Q).eval P:=by
 have b:=slope_div d f i;rw [<-l] at b;let H:=lineMap P (slope x P) Q
 have e : polar H = (X-C x)^3 * (polar Q).eval P:=by
  change polar (lineMap P (slope x P) Q) = _
  conv_lhs=>rw [four Q m]
  have c (g:BiPoly K) : lineMap P (slope x P) (C g) = C (g.eval P):=by simp [lineMap]
  have r : lineMap P (slope x P) X = slope x P:=by simp [lineMap]
  simp only[map_add,map_mul,map_pow,c,r];unfold slope;rw [uBbq];simp only[polar,eval_mul,eval_sub]
 have a (j:ℕ) : (X-C x)^(2*k) ∣ H.coeff j:=by
  change C (X-C x) ^ (2*k) ∣ H at b;rw [<- map_pow] at b;obtain ⟨G,hG⟩:=b;rw [hG,coeff_C_mul];exact dvd_mul_right _ _
 have h : (X-C x)^(4*k) ∣ polar H:=by
  rw [show 4*k=2*k+2*k by omega,pow_add]
  exact dvd_sub (mul_dvd_mul (a 0) (a 3)) (mul_dvd_mul (a 1) (a 2))
 by_cases n : k=0
 .simp [n]
 rw [e,show 4*k=3+(4*k-3) by omega,pow_add] at h
 exact (mul_dvd_mul_iff_left (pow_ne_zero 3 (X_sub_C_ne_zero x))).mp h
open ukp
private lemma evbound {Q:ContactPoly K} {w W:ℕ}(c : wdeg w Q <= W)
    {P:K[X]}(b:P.natDegree <= w)(j:ℕ) :
    ((Q.coeff j).eval P).natDegree <= W-j*(w-1):=by
 rw [eval_eq_sum_range];refine natDegree_sum_le_of_forall_le _ _ fun i _=>?_
 by_cases a : (Q.coeff j).coeff i=0
 .simp [a]
 .refine natDegree_mul_le.trans ?_
  have h:=(uoe _ _ _).mp (uBP9 c j) i _
    (leadingCoeff_ne_zero.mpr a)
  have d : (P^i).natDegree <= i*w:=natDegree_pow_le.trans (Nat.mul_le_mul_left i b);omega
lemma hit_bound {ι:Type*} [DecidableEq ι] [Fintype ι] {w W:ℕ}(x : ι ↪ K)(y : ι -> K)(S:Finset ι) {P:K[X]}(a:P.natDegree <= w)(c : ∀ i∈S,P.eval (x i) = y i)(f:KerDIdx w W 3 -> K)(Q:ContactPoly K)(g:Q = ∑ e,cC (f e)*ucS e.1)(j:Q.natDegree <= 3)(b : wdeg w Q <= W)(m : 3*(w-1) <= W)(l : (polar Q).eval P ≠ 0)(k : ι -> ℕ)(d : ∀ i,twOrdGE (∑ e,locC (f e) * udF (x i) (y i) e.1) (k i)) :
    (∑ i,if i∈S then 4*k i-3 else 0) <= 2*W-3*(w-1):=by
 refine (uxL x Finset.univ _ l _ ?_).trans ?_
 .intro i _
  split_ifs with h
  .exact uCdA (c i h) f Q g j (d i)
  .simp
 .rw [polar,eval_sub,eval_mul,eval_mul]
  have h0:=evbound b a 0;have h1:=evbound b a 1;have h2:=evbound b a 2;have h3:=evbound b a 3;apply (natDegree_sub_le _ _).trans;apply max_le <;> apply natDegree_mul_le.trans <;> omega
lemma y_bound {L:Type*} [CommRing L] [IsDomain L](Q:ContactPoly L)
    {w W B:ℕ}(b : wdeg w Q <= W)(bound:W < (B+1)*w) :
    (polar Q).natDegree <= B+B:=by
 have h (j:ℕ) : (Q.coeff j).natDegree <= B:=by
  by_cases a:Q.coeff j=0
  .simp [a]
  have c:=(ug4 _ _ _).mp b j _ _
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr a))
  by_contra! hl
  have d : (B+1)*w <= (Q.coeff j).natDegree*w:=Nat.mul_le_mul_right w (Nat.succ_le_of_lt hl);omega
 exact (natDegree_sub_le _ _).trans (max_le
  (natDegree_mul_le.trans (Nat.add_le_add (h 0) (h 3)))
  (natDegree_mul_le.trans (Nat.add_le_add (h 1) (h 2))))
lemma seed_bound (Q:ContactPoly K[X]) {H:ℕ}(c : wYZ 1 Q <= H)(j i:ℕ) :
    (((polar Q).coeff j).coeff i).natDegree <= H+H:=by
 have h (a b:ℕ) : (((Q.coeff a * Q.coeff b).coeff j).coeff i).natDegree <= H+H:=by
  rw [coeff_mul,udi];refine natDegree_sum_le_of_forall_le _ _ fun r _=>?_
  simp only[Function.comp_apply,coeff_mul];refine natDegree_sum_le_of_forall_le _ _ fun s _=>?_
  exact natDegree_mul_le.trans (Nat.add_le_add (unG c a r.1 s.1)
    (unG c b r.2 s.2))
 rw [polar,coeff_sub,coeff_sub];exact (natDegree_sub_le _ _).trans (max_le (h 0 3) (h 1 2))
lemma special (Q:ContactPoly K[X])(P:K[X])(z:K) :
    (polar (ubu Q z)).eval P =
     ((polar Q).map (Polynomial.mapRingHom (evalRingHom z))).eval P:=by
 simp [polar,ubu,coeff_map]
end
end ProximityPrize.SubmissionBinaryLower.upb
