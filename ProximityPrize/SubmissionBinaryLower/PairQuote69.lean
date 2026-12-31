import ProximityPrize.SubmissionBinaryLower.FlexOutsideBound63
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove ucn ucD
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h B:BiPoly L} {a b c r:L[X]}
private theorem uBjs (q:L[X]):
 ((C a*X^4+C b*X^2+C q:BiPoly L)^3).coeff 6=b^3:=by
 have eq:(C a*X^4+C b*X^2+C q:BiPoly L)^3=
     C (a^3)*X^12+C (a^2*b)*X^10+C (a^2*q+b^2*a)*X^8+C (b^3)*X^6+
     C (b^2*q+q^2*a)*X^4+C (q^2*b)*X^2+C (q^3):=by
  rw[pow_succ,add_pow_char _ _ 2,add_pow_char _ _ 2]
  simp only[map_pow,map_add,map_mul]
  ring
 rw[eq]
 simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
 norm_num
private def wide74 (θ:L[X]) (H:BiPoly L):BiPoly L:=
 blow (blow (H.comp (C θ+X)))
private theorem uBQK (θ:L[X]) (H:BiPoly L) (k:ℕ):
 (wide74 θ H).coeff k=X^(2*k)*(H.comp (C θ+X)).coeff k:=by
 rw[wide74,blow_coeff,blow_coeff,two_mul,pow_add,mul_assoc]
private theorem uAuU (θ:L[X]) (H:BiPoly L) (v:E):
 V(v) (wide74 θ H)=V(φ θ+φ (X^2)*v) H:=by
 change eval₂ φ v (((H.comp (C θ+X)).comp (C X*X)).comp (C X*X))=_
 rw[eval₂_comp,eval₂_comp,eval₂_comp]
 simp only[coe_eval₂RingHom,eval₂_add,eval₂_C,eval₂_X,eval₂_mul,map_pow]
 ring_nf
include N in
private theorem uDLf (x β:L) (v:E):
 d.d2 (φ (C x+X*C β)+φ (X^2)*v)=v+φ (X^2)*d.d2 v:=by
 rw[map_add φ,map_mul φ,map_pow φ,map_add d.d2,map_add d.d2,d.m2,d.m2,d.sq1,d.sq2,N.map2,N.map2,N.map2,N.map1,N.map1]
 simp[hasseDeriv_one,hasseDeriv_C,hasseDeriv_X,add_comm]
private theorem uCAj (θ:L[X]) (src:h=C a*X^4+C b*X^2+C c)
 (bn:b.eval 0≠0) (rn:r.eval 0≠0) (B:BiPoly L):
 let G:=wide74 θ B-X*(C r*wide74 θ (h^3))
 (¬X^13∣G.coeff 7)∧∀k:ℕ,7<k→X^13∣G.coeff k:=by
 intro G
 have hh:h.comp (C θ+X)=C a*X^4+C b*X^2+C (h.eval θ):=by
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have eq(k:ℕ):G.coeff (k+1)=X^(2*(k+1))*(B.comp (C θ+X)).coeff (k+1)-
        r*(X^(2*k)*((h.comp (C θ+X))^3).coeff k):=by
   rw[show G=wide74 θ B-X*(C r*wide74 θ (h^3)) from rfl,coeff_sub,coeff_X_mul,coeff_C_mul,uBQK,uBQK,pow_comp]
 constructor
 ·rw[show (7:ℕ)=6+1 from rfl,eq,hh,uBjs]
  intro dv
  have a0:X^13∣X^(2*(6+1))*(B.comp (C θ+X)).coeff (6+1):=dvd_mul_of_dvd_left (pow_dvd_pow X (by decide)) _
  have q:= (dvd_sub_right a0).mp dv
  rw[show r*(X^(2*6)*b^3)=X^12*(r*b^3) by ring,pow_succ (X:L[X]) 12,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),
   X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_pow] at q
  exact mul_ne_zero rn (pow_ne_zero _ bn) q
 intro k hk
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
 rw[eq]
 exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _) _)
private theorem uD0r (F:BiPoly L) {v:E} (hv:high 0 v):high 0 (V(v) F):=by
 induction F using Polynomial.induction_on' with
 | add _ _ hp hq=>rw[map_add];exact high.add hp hq
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,show V(v) X=v from eval₂_X _ _,
   show V(v) (C a)=φ a from eval₂_C _ _]
  simpa using (high.basic a).mul (hv.pow n)
private theorem uBTK {u:E} {j k:ℕ} (q:high (k+j) (φ (X^j)*u)):high k u:=by
 induction j with
 | zero=>simpa using q
 | succ j ih=>
  apply ih
  rw[←Nat.add_assoc,pow_succ',map_mul,mul_assoc] at q
  exact peel q
set_option maxHeartbeats 175000 in
private theorem approx75 {Q R:L[X]} {v:E} (q:Q.eval 0≠0) (hv:high 0 v) (e:φ Q*v=φ R)
 (s:ℕ) (F:BiPoly L) (pay:high s (V(v) F)):
 ∃zz:L[X],X^s∣R-Q*zz ∧ X^s∣F.eval zz:=by
 have cop:IsCoprime (X^s) Q:=IsCoprime.pow_left (irreducible_X.coprime_iff_not_dvd.mpr (by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact q))
 obtain ⟨u,w,ee⟩:=cop
 let zz:=w*R
 have dv:X^s∣R-Q*zz:=by
  refine ⟨u*R,?_⟩
  unfold zz
  calc
   _=R*(u*X^s+w*Q)-Q*(w*R):=by rw[ee,mul_one]
   _=_:=by ring
 refine ⟨zz,dv,?_⟩
 have near:high s (v-φ zz):=by
  apply high.cancel q
  rw[mul_sub,e,←map_mul,←map_sub]
  exact hpoly dv
 obtain ⟨G,hg⟩:=X_sub_C_dvd_sub_C_eval (a:=zz) (p:=F)
 have eq:=congrArg (fun p:BiPoly L=>V(v) p) hg
 rw[map_sub,map_mul,map_sub,show V(v) X=v from eval₂_X _ _,show V(v) (C zz)=φ zz from eval₂_C _ _,
   show V(v) (C (F.eval zz))=φ (F.eval zz) from eval₂_C _ _] at eq
 have vx:=uD0r G hv
 have add:=high.mul near vx
 rw[Nat.add_zero] at add
 have t:=high.sub pay add
 rw[←eq,sub_sub_cancel] at t
 exact unpoly t
private theorem rem75 {p q:L[X]} {s:ℕ} (hp:X^s∣p*q):
 ∃n:ℕ,n≤s ∧ X^n∣p ∧ X^(s-n)∣q:=by
 by_cases pl:X^s∣p
 ·exact ⟨s,le_rfl,pl,by simp⟩
 have pn:p≠0:=by intro e;apply pl;rw[e];exact dvd_zero _
 let n:=p.rootMultiplicity 0
 have test (m:ℕ):m≤n↔X^m∣p:=by simpa only[map_zero,sub_zero] using le_rootMultiplicity_iff (a:=0) (n:=m) pn
 refine ⟨n,(lt_of_not_ge (mt (test s).mp pl)).le,(test n).mp le_rfl,?_⟩
 by_cases qn:q=0
 ·rw[qn];exact dvd_zero _
 have s1:s≤(p*q).rootMultiplicity 0:=(le_rootMultiplicity_iff (mul_ne_zero pn qn)).mpr (by simpa using hp)
 rw[rootMultiplicity_mul (mul_ne_zero pn qn)] at s1
 have s2:s-n≤q.rootMultiplicity 0:=by unfold n;omega
 simpa using (le_rootMultiplicity_iff qn).mp s2
private theorem count75 {J:Type} [Fintype J] (zz:J→ L[X]) (b:J→ℝ) (bn:∀i,0≤b i)
 (K:J→J→ℝ) (R:ℝ) (rn:0≤R) (row:∀i,∑j,b j*K i j≤R)
 (D:ℕ) (F:BiPoly L) (fn:F.map (evalRingHom 0)≠0) (fd:(F.map (evalRingHom 0)).natDegree≤D)
 (s:J→ℕ) (paid:∀i,X^(s i)∣F.eval (zz i))
 (cov:∀i j n,n≤s i→n≤s j→X^n∣zz j-zz i→(n:ℝ)≤K i j):
 ∑i,b i*(s i:ℝ)≤D*R:=by
 induction D using Nat.strong_induction_on generalizing F s with
 | ind D ih=>
  by_cases zero:∀i,s i=0
  ·simp only[zero,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
   positivity
  push Not at zero
  obtain ⟨a,ha⟩:=zero
  obtain ⟨i,hi,top⟩:=Finset.exists_max_image Finset.univ s ⟨a,Finset.mem_univ _⟩
  have mx(j:J):s j≤s i:=top j (Finset.mem_univ _)
  have si:0<s i:=(Nat.pos_of_ne_zero ha).trans_le (mx a)
  obtain ⟨G,hg⟩:=X_sub_C_dvd_sub_C_eval (a:=zz i) (p:=F)
  have ev:(F.eval (zz i)).eval 0=0:=by
   rw[←coeff_zero_eq_eval_zero,←X_dvd_iff]
   exact (dvd_pow_self _ si.ne').trans (paid i)
  have fac:=congrArg (Polynomial.map (evalRingHom 0)) hg
  rw[Polynomial.map_sub,Polynomial.map_C,coe_evalRingHom,ev,map_zero,sub_zero,
    Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at fac
  have gn:G.map (evalRingHom 0)≠0:=by intro e;rw[fac,e,mul_zero] at fn;exact fn rfl
  rw[fac,natDegree_mul (X_sub_C_ne_zero _) gn,natDegree_X_sub_C] at fd
  have step(j:J):∃n:ℕ,n≤s j∧X^n∣zz j-zz i∧X^(s j-n)∣G.eval (zz j):=by
   apply rem75
   have eq:=congrArg (Polynomial.eval (zz j)) hg
   rw[eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at eq
   rw[←eq]
   exact dvd_sub (paid j) ((pow_dvd_pow _ (mx j)).trans (paid i))
  choose n hn divi rest using step
  have recu:=ih (D-1) (by omega) G gn (by omega) (fun j=>s j-n j) rest
   (fun i j n hi hj dv=>cov i j n (hi.trans (Nat.sub_le _ _)) (hj.trans (Nat.sub_le _ _)) dv)
  calc
   _≤(∑j,b j*((s j-n j:ℕ):ℝ))+(∑j,b j*K i j):=by
    rw[←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw[←mul_add,Nat.cast_sub (hn j)]
    exact mul_le_mul_of_nonneg_left (by linarith only[cov i j (n j) ((hn j).trans (mx j)) (hn j) (divi j)]) (bn j)
   _≤((D-1:ℕ):ℝ)*R+R:=add_le_add recu (row i)
   _=D*R:=by rw[Nat.cast_sub (show 1≤D by omega)];push_cast;ring

def bonus75 {I:Type} (P Q:I→ L[X]) (p a:I→ℕ):Prop:=
 ∀(J:Type) [Fintype J] (f:J→I), (∀i,p (f i)=1) → ∀b:J→ℝ,(∀i,0≤b i) →
 (∀i,∑j,kernel P Q (capW a p 0 0) (f i) (f j)*b j=1) →
 3*(∑i,b i*(a (f i):ℝ))+4*(∑i,b i)≤7
private theorem earn75 {I:Type} {P Q R:I→ L[X]} {p a:I→ℕ} {F:BiPoly L}
 (fn:F.map (evalRingHom 0)≠0) (fd:(F.map (evalRingHom 0)).natDegree≤7)
 (tall:∀i,p i=1→4≤a i)
 (good:∀i,p i=1→∃zz:L[X],X^(3*a i-10)∣R i-Q i*zz ∧ X^(3*a i-10)∣F.eval zz)
 (cross:∀i j,p i=1→p j=1→∀m:ℕ,X^(m+2)∣P i*Q j-Q i*P j↔X^m∣R i*Q j-Q i*R j):
 bonus75 P Q p a:=by
 intro J inst f mark b bn row
 let s:=fun i=>3*a (f i)-10
 let K:=fun i j=>kernel P Q (capW a p 0 0) (f i) (f j)-2
 let T:=1-2*(∑i,b i)
 choose zz ap pay using fun i=>good (f i) (mark i)
 have cov(i j:J)(n:ℕ)(il:n≤s i)(jl:n≤s j)(dv:X^n∣zz j-zz i):(n:ℝ)≤K i j:=by
  have ds:X^(n+2)∣P (f i)*Q (f j)-Q (f i)*P (f j):=by
   rw[cross _ _ (mark i) (mark j)]
   have e:=dvd_sub (dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow _ il).trans (ap i)) (Q (f j)))
     (dvd_mul_of_dvd_right ((pow_dvd_pow _ jl).trans (ap j)) (Q (f i))))
     (dvd_mul_of_dvd_right dv (Q (f i)*Q (f j)))
   convert e using 1
   ring
  have lg(k:J)(le:n≤s k):n+2≤capW a p 0 0 (f k):=by
   unfold s at le
   unfold capW capV
   rw[mark]
   omega
  have gt:((n+2:ℕ):ℝ)≤kernel P Q (capW a p 0 0) (f i) (f j):=by
   unfold kernel
   split
   ·exact_mod_cast le_min (lg i il) (lg j jl)
   rename_i hn
   exact_mod_cast le_min (le_min (lg i il) (lg j jl)) ((le_rootMultiplicity_iff hn).mpr (by simpa using ds))
  unfold K
  push_cast at gt
  linarith
 have eq(i:J):(∑j,b j*K i j)=T:=by
  unfold K T
  simp only[mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  rw[mul_comm (2:ℝ)]
  congr 1
  exact (Finset.sum_congr rfl (fun j _=>mul_comm _ _)).trans (row i)
 have tn:0≤T:=by
  cases isEmpty_or_nonempty J with
  | inl h=>simp[T]
  | inr h=>
   obtain ⟨i⟩:=h
   rw[←eq i]
   apply Finset.sum_nonneg
   intro j _
   exact mul_nonneg (bn j) (by simpa using cov i j 0 (Nat.zero_le _) (Nat.zero_le _) (by simp))
 have cost:=count75 zz b bn K T tn (fun i=>(eq i).le) 7 F fn fd s pay cov
 have idn:(∑i,b i*(s i:ℝ))=3*(∑i,b i*(a (f i):ℝ))-10*(∑i,b i):=by
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have:=tall _ (mark i)
  unfold s
  rw[Nat.cast_sub (show 10≤3*a (f i) by omega)]
  push_cast
  ring
 rw[idn] at cost
 unfold T at cost
 norm_num at cost
 linarith

include N in
private theorem uCQ3 (x β:L) {v y:E} {j:ℕ} {F:BiPoly L}
 {n:ℕ} (nn:4≤n) (aj:j≤12) (hv:high 0 v) (hh:high n (V(y) h))
 (he:y=φ (C x+X*C β)+φ (X^2)*v) (recov:V(y) B=φ r*(V(y) h^3*d.d2 y))
 (fac:wide74 (C x+X*C β) B-X*(C r*wide74 (C x+X*C β) (h^3))=C (X^j)*F):
 high (3*n-10) (V(v) F):=by
 apply uBTK (j:=j)
 have bound:high (0+n*3+(2+0)) (φ (X^j)*V(v) F):=by
  rw[←show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _,←map_mul,←fac,map_sub,map_mul,map_mul,uAuU,uAuU,
    ←he,recov,map_pow,show V(v) X=v from eval₂_X _ _,show V(v) (C r)=φ r from eval₂_C _ _]
  have sy:d.d2 y=v+φ (X^2)*d.d2 v:=he.symm ▸ uDLf N x β v
  rw[sy]
  have hr:=((high.basic r).mul (hh.pow 3)).mul ((high.axis 2).mul (usU N hv).2)
  convert hr using 1
  ring
 exact bound.down (by omega)
include N in
private theorem jets74 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {x:L} {y:I→ E}
 (src:h=C a*X^4+C b*X^2+C c) (bn:b.eval 0≠0) (rn:r.eval 0≠0)
 (qn:∀i,p i=1→(Q i).eval 0≠0) (ye:∀i,φ (Q i)*y i=φ (P i))
 (hit:∀i,p i=1→(P i).eval 0=x*(Q i).eval 0)
 {m:I→ℕ} (tall:∀i,p i=1→4≤m i) (high4:∀i,p i=1→high (m i) (V(y i) h))
 (zero:I) (zp:p zero=1) (sh:uwB P Q p)
 (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
 bonus75 P Q p m:=by
 have first(i:I):∃R:L[X],p i=1→P i=C x*Q i+X*R:=by
  by_cases hp:p i=1
  case neg=>exact ⟨0,fun h=>False.elim (hp h)⟩
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,hit i hp,sub_self]
  obtain ⟨u,e⟩:=dv
  exact ⟨u,fun _=>by rw[←e];ring⟩
 choose S se using first
 let β:=(S zero).eval 0/(Q zero).eval 0
 let θ:=C x+X*C β
 have second(i:I):∃R:L[X],p i=1→P i=θ*Q i+X^2*R:=by
  by_cases hp:p i=1
  case neg=>exact ⟨0,fun h=>False.elim (hp h)⟩
  have e:=sh i zero hp zp
  rw[se i hp,se zero zp,show (C x*Q i+X*S i)*Q zero-Q i*(C x*Q zero+X*S zero)=X*(S i*Q zero-Q i*S zero) by ring,
    pow_two,mul_dvd_mul_iff_left X_ne_zero,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero] at e
  have dv:X∣S i-C β*Q i:=by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,sub_eq_zero]
   unfold β
   field_simp [qn zero zp]
   linear_combination e
  obtain ⟨R,e⟩:=dv
  refine ⟨R,fun _=>?_⟩
  unfold θ
  rw[se i hp,show S i=C β*Q i+X*R by rw[←e];ring]
  ring
 choose R re using second
 let l:=fun i=>(R i).eval 0/(Q i).eval 0
 let v:=fun i=>φ (R i)/φ (Q i)
 have ve(i:I)(hi:p i=1):φ (Q i)*v i=φ (R i):=by
  have nz:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn i hi;rw[z,eval_zero])
  exact mul_div_cancel₀ _ nz
 have vr(i:I)(hi:p i=1):high 0 (v i):=divreg (qn i hi) (by rw[ve i hi];exact high.basic _)
 let G:=wide74 θ B-X*(C r*wide74 θ (h^3))
 have c0:(¬X^13∣G.coeff 7)∧∀k:ℕ,7<k→X^13∣G.coeff k:=uCAj θ src bn rn B
 have gn:G≠0:=by intro e;apply c0.1;rw[e,coeff_zero];exact dvd_zero _
 obtain ⟨j,F,fac,pr⟩:=primitiveFactor gn
 have jl:j≤12:=by
  by_contra! big
  apply c0.1
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ big) _
 have fd:(F.map (evalRingHom 0)).natDegree≤7:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
  apply (mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[←coeff_C_mul,←fac,←pow_succ]
  exact (pow_dvd_pow X (show j+1≤13 by omega)).trans (c0.2 k hk)
 have pay(i:I)(hi:p i=1):high (3*m i-10) (V(v i) F):=by
  refine uCQ3 N x β (tall i hi) jl (vr i hi) (high4 i hi) ?_ (recov i) fac
  apply mul_left_cancel₀ (show φ (Q i)≠0 from (_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn i hi;rw[z,eval_zero]))
  rw[ye,re i hi,map_add,map_mul,map_mul,←ve i hi]
  unfold θ
  ring
 have cross(i k:I)(hi:p i=1)(hk:p k=1)(m:ℕ):
    X^(m+2)∣P i*Q k-Q i*P k ↔ X^m∣R i*Q k-Q i*R k:=by
  rw[re i hi,re k hk,show (θ*Q i+X^2*R i)*Q k-Q i*(θ*Q k+X^2*R k)=X^2*(R i*Q k-Q i*R k) by ring,
   Nat.add_comm m,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 refine earn75 (R:=R) pr fd tall ?_ cross
 intro i hi
 exact approx75 (qn i hi) (vr i hi) (ve i hi) _ F (pay i hi)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L

section
variable {I:Type} [Fintype I] (P Q:I→ L[X]) (M:I→ℕ)
set_option maxHeartbeats 630000 in
theorem uCOQ78 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (c:I→ℝ):fee (tie P Q M 0) c Finset.univ+(fee (tie P Q M 1) c Finset.univ+(fee (tie P Q M 2) c Finset.univ+fee (tie P Q M 3) c Finset.univ)) ≤
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=4+∑i,M i
 have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 let f:=fun n=>fee (tie P Q M n) c Finset.univ
 have h:(∑n∈({0,1,2,3}:Finset ℕ),f n) ≤ ∑n∈Finset.range b,f n:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  ·intro n hn
   simp only[Finset.mem_insert,Finset.mem_singleton] at hn
   apply Finset.mem_range.mpr
   unfold b
   omega
  ·intro n _ _
   exact nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq)
    _ (fun _ _ _ _=>Finset.mem_univ _)
 rw[Finset.sum_insert (by decide : 0 ∉ ({1,2,3}:Finset ℕ)),Finset.sum_insert (by decide : 1 ∉ ({2,3}:Finset ℕ)),Finset.sum_pair (by decide:2≠(3:ℕ))] at h
 exact h
theorem uCOQ (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (c:I→ℝ):fee (tie P Q M 0) c Finset.univ+(fee (tie P Q M 1) c Finset.univ+fee (tie P Q M 2) c Finset.univ) ≤
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=3+∑i,M i
 have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 let f:=fun n=>fee (tie P Q M n) c Finset.univ
 have h:(∑n∈({0,1,2}:Finset ℕ),f n) ≤ ∑n∈Finset.range b,f n:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  ·intro n hn
   simp only[Finset.mem_insert,Finset.mem_singleton] at hn
   apply Finset.mem_range.mpr
   unfold b
   omega
  ·intro n _ _
   exact nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq)
    _ (fun _ _ _ _=>Finset.mem_univ _)
 rw[Finset.sum_insert (by decide : 0 ∉ ({1,2}:Finset ℕ)),Finset.sum_pair (by decide:1≠(2:ℕ))] at h
 exact h
end
section
variable {I:Type} [Fintype I] {P Q:I→ L[X]} {M p:I→ℕ}
private theorem uCCx (r:I→I→Prop) [DecidableRel r] (u:I→ℝ)
  (sy:∀{i j},r i j→ r j i) (tr:∀{i j k},r i j→ r j k→ r i k)
  (p:I→ℕ) (pp:∀i,p i=0∨p i=1)
  (cp:∀i j,p i=1→ r i j→p j=1) (l:I→L)
  (gr:∀i j,p i=1→p j=1→l i=l j→ r i j)
  (a:ℝ) (s:Finset I) (cl:∀i∈s,∀j,r i j→j∈s)
  (S:Finset L) (hit:∀i∈s,p i=1→l i∈S):
  0≤(S.card:ℝ)*a^2+2*a*(∑i∈s,u i*p i)+fee r u s:=by
 induction s using Finset.strongInductionOn generalizing S with
 | _ s ih=>
 by_cases h:∃i∈s,p i=1
 case neg=>
  have e:(∑i∈s,u i*p i)=0:=Finset.sum_eq_zero fun i hi=>by
   rw[(pp i).resolve_right (fun z=>h ⟨i,hi,z⟩),Nat.cast_zero,mul_zero]
  rw[e,mul_zero,add_zero]
  exact add_nonneg (by positivity) (nn_fee r u sy tr s cl)
 obtain ⟨i,hi,ip⟩:=h
 have ii:=gr i i ip ip rfl
 have sub:s.filter (fun j=>¬r i j)⊂s:=
  ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
 have aux:=ih _ sub (retained r tr sy i s cl) (S.erase (l i)) (by
  intro j hj jp
  obtain ⟨hj,n⟩:=Finset.mem_filter.mp hj
  exact Finset.mem_erase.mpr ⟨fun y=>n (gr i j ip jp y.symm),hit j hj jp⟩)
 have eq:(∑j∈s.filter (r i),u j*p j)=row r u i:=by
  have e:(s.filter (r i))=Finset.univ.filter (r i):=by
   ext j
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   exact ⟨And.right,fun v=>⟨cl i hi j v,v⟩⟩
  rw[e,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split
  ·rename_i v
   simp[cp i j ip v]
  ·rfl
 have card:(S.card:ℝ)=((S.erase (l i)).card:ℝ)+1:=by
  exact_mod_cast (Finset.card_erase_add_one (hit i hi ip)).symm
 rw[detach r u sy tr s cl i hi,←Finset.sum_filter_add_sum_filter_not s (r i),eq,card]
 linarith only[aux,sq_nonneg (a+row r u i)]
def uACW (P Q:I→ L[X]) (p:I→ℕ):Prop:=
 ∀i j,p i=1→p j=1→X^3∣P i*Q j-Q i*P j
def uACW78 (P Q:I→ L[X]) (p:I→ℕ):Prop:=
 ∀i j,p i=1→p j=1→X^4∣P i*Q j-Q i*P j
theorem uBiU78 {g:L[X][X]} {d w:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,4*p i≤ M i) (sh:uACW78 P Q p) (η:ℝ) (u:I→ℝ):
  0≤η^2*((1:ℝ)/4)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have eq:∃x:L,∀i,p i=1→(P i).eval 0=x*(Q i).eval 0:=by
  rcases t with h|⟨T,_,_,e⟩
  ·exact ⟨0,fun i hi=>by simp[h] at hi⟩
  exact ⟨T.eval 0,fun i hi=>by by_contra ne;simp[e,ne] at hi⟩
 obtain ⟨x,hx⟩:=eq
 have pp(i:I):p i=0∨p i=1:=by
  rcases t with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw[e];split <;>simp
 have cp(n:ℕ)(i j:I)(ip:p i=1)(s:tie P Q M n i j):p j=1:=by
  rcases t with h|⟨T,_,_,e⟩
  ·simp[h] at ip
  have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
  have nz:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (hi ▸ o)
   exact o
  have b:X∣P i*Q j-Q i*P j:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) s.2.2
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,
    sub_eq_zero,mul_comm _ ((Q i).eval 0),mul_assoc] at b
  rw[e,if_pos (mul_left_cancel₀ nz b).symm]
 have one(n:ℕ)(hn:n≤3)(a:ℝ):0≤1*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M n) u Finset.univ:=by
  have ac:=uCCx (tie P Q M n) u (swap P Q M n) (merge P Q M n pq) p pp (cp n)
    (fun _=>(0:L)) (by
     intro i j ip jp _
     have:=pm i
     have:=pm j
     exact ⟨by omega,by omega,(pow_dvd_pow X (show n+1≤4 by omega)).trans (sh i j ip jp)⟩) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {0} (fun _ _ _=>by simp)
  simpa only [Finset.card_singleton,Nat.cast_one] using ac
 have v:=uCOQ78 P Q M pq u
 linarith only[v,one 0 (by decide) (η/4),one 1 (by decide) (η/4),one 2 (by decide) (η/4),one 3 (by decide) (η/4)]
theorem uBiU {g:L[X][X]} {d w:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,3*p i≤ M i) (sh:uACW P Q p) (η:ℝ) (u:I→ℝ):
  0≤η^2*((1:ℝ)/3)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have eq:∃x:L,∀i,p i=1→(P i).eval 0=x*(Q i).eval 0:=by
  rcases t with h|⟨T,_,_,e⟩
  ·exact ⟨0,fun i hi=>by simp[h] at hi⟩
  exact ⟨T.eval 0,fun i hi=>by by_contra ne;simp[e,ne] at hi⟩
 obtain ⟨x,hx⟩:=eq
 have pp(i:I):p i=0∨p i=1:=by
  rcases t with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw[e];split <;>simp
 have cp(n:ℕ)(i j:I)(ip:p i=1)(s:tie P Q M n i j):p j=1:=by
  rcases t with h|⟨T,_,_,e⟩
  ·simp[h] at ip
  have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
  have nz:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (hi ▸ o)
   exact o
  have b:X∣P i*Q j-Q i*P j:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) s.2.2
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,
    sub_eq_zero,mul_comm _ ((Q i).eval 0),mul_assoc] at b
  rw[e,if_pos (mul_left_cancel₀ nz b).symm]
 have one(n:ℕ)(hn:n≤2)(a:ℝ):0≤1*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M n) u Finset.univ:=by
  have ac:=uCCx (tie P Q M n) u (swap P Q M n) (merge P Q M n pq) p pp (cp n)
    (fun _=>(0:L)) (by
     intro i j ip jp _
     have:=pm i
     have:=pm j
     exact ⟨by omega,by omega,(pow_dvd_pow X (show n+1≤3 by omega)).trans (sh i j ip jp)⟩) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {0} (fun _ _ _=>by simp)
  simpa only [Finset.card_singleton,Nat.cast_one] using ac
 have v:=uCOQ P Q M pq u
 linarith only[v,one 0 (by decide) (η/3),one 1 (by decide) (η/3),one 2 (by decide) (η/3)]
end
namespace Inputs
variable {I:Type} [Fintype I] {g B f:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
 {a p k M:I→ℕ} {w:ℕ}
theorem uB7e78 [Infinite L] (v:Inputs g B d e P Q a a M) (pos:∀i,0< M i)
 (pm:∀i,4*p i≤M i) (sh:uACW78 P Q p)
 (trial:Trial g d P Q p w) (fd:f.natDegree≤5) (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
 (tr:Trial f 5 P Q p 2) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/4)+(0-6*η)*2≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨l,ln,lv,_,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(a i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (v.chargeVert m pos h rp mr)
 have cov:=uBiU78 trial v.pq pm sh η
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (by simpa using v.uAmm m pos rp mr fd pay tr (fun i=>by have:=v.cap i;omega) ln lv) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem uB7f78 [Infinite L] (v:Inputs g B d e P Q a a M)
 (pm:∀i,4*p i≤M i) (sh:uACW78 P Q p)
 (trial:Trial g d P Q p w) (fd:f.natDegree≤5) (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
 (tr:Trial f 5 P Q p 2) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/4)+(0-6*η)*2≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)=0:=by
  have hc:=v.cap i
  rw[zero i hi] at hc
  simp[show a i=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).uB7e78 (fun i=>i.property) (fun i=>pm i) (fun i j=>sh i j)
  (trial.restrict r) fd (fun i=>pay i) (tr.restrict r) η z le
theorem uB7d78 [Infinite L] (v:Inputs g B d e P Q a a M) (pos:∀i,0< M i)
 (pm:∀i,3*p i≤M i) (sh:uACW P Q p) (short74:∃i,p i=1∧a i≤5)
 (trial:Trial g d P Q p w) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/3)+(0-6*η)*(5/3)≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨l,ln,lv,_,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(a i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (v.chargeVert m pos h rp mr)
 have cap74:∑j,l j*(p j:ℝ)≤5/3:=by
  obtain ⟨i,ip,ia⟩:=short74
  have row74:∑j,kernel P Q M i j*l j=(a i:ℝ):=by
   rw[eq];exact lv i
  have lk (j:I):3*(p j:ℝ)≤kernel P Q M i j:=by
   have pj:p j=0∨p j=1:=by
    rcases trial with h|⟨_,_,_,e⟩
    ·exact .inl (h j)
    rw[e];split<;>simp
   rcases pj with e|e
   ·rw[e];unfold kernel;split<;>simp
   have x:=pm i
   have y:=pm j
   rw[e,Nat.cast_one,mul_one]
   unfold kernel
   split
   ·exact_mod_cast show 3≤min (M i) (M j) by omega
   rename_i h
   have u:3≤(P i*Q j-Q i*P j).rootMultiplicity 0:=by
    rw[le_rootMultiplicity_iff h,C_0,sub_zero];exact sh i j ip e
   exact_mod_cast show 3≤min (min (M i) (M j)) ((P i*Q j-Q i*P j).rootMultiplicity 0) by omega
  have cut:3*(∑j,l j*(p j:ℝ))≤(a i:ℝ):=by
   rw[Finset.mul_sum,←row74];apply Finset.sum_le_sum
   intro j _
   simpa only[mul_left_comm,mul_comm,mul_assoc] using mul_le_mul_of_nonneg_right (lk j) (ln j)
  linarith only[cut,show (a i:ℝ)≤5 by exact_mod_cast ia]
 have cov:=uBiU trial v.pq pm sh η
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ cap74 ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem uAt678 [Infinite L] (v:Inputs g B d e P Q a a M)
 (pm:∀i,3*p i≤M i) (sh:uACW P Q p) (short74:∃i,p i=1∧a i≤5)
 (trial:Trial g d P Q p w) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/3)+(0-6*η)*(5/3)≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)=0:=by
  have hc:=v.cap i
  rw[zero i hi] at hc
  simp[show a i=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).uB7d78 (fun i=>i.property) (fun i=>pm i) (fun i j=>sh i j) (by
    obtain ⟨i,e,o⟩:=short74;exact ⟨⟨i,by unfold r;have:=pm i;omega⟩,e,o⟩)
  (trial.restrict r) η z le
theorem uB7d [Infinite L] (v:Inputs g B d e P Q a a M) (pos:∀i,0< M i)
 (pm:∀i,2*p i≤M i) (sh:uwB P Q p) (short74:∃i,p i=1∧a i≤3)
 (trial:Trial g d P Q p w) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/2)+(0-6*η)*(3/2)≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨l,ln,lv,_,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(a i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (v.chargeVert m pos h rp mr)
 have cap74:∑j,l j*(p j:ℝ)≤3/2:=by
  obtain ⟨i,ip,ia⟩:=short74
  have row74:∑j,kernel P Q M i j*l j=(a i:ℝ):=by
   rw[eq];exact lv i
  have lk (j:I):2*(p j:ℝ)≤kernel P Q M i j:=by
   have pj:p j=0∨p j=1:=by
    rcases trial with h|⟨_,_,_,e⟩
    ·exact .inl (h j)
    rw[e];split<;>simp
   rcases pj with e|e
   ·rw[e];unfold kernel;split<;>simp
   have x:=pm i
   have y:=pm j
   rw[e,Nat.cast_one,mul_one]
   unfold kernel
   split
   ·exact_mod_cast show 2≤min (M i) (M j) by omega
   rename_i h
   have u:2≤(P i*Q j-Q i*P j).rootMultiplicity 0:=by
    rw[le_rootMultiplicity_iff h,C_0,sub_zero];exact sh i j ip e
   exact_mod_cast show 2≤min (min (M i) (M j)) ((P i*Q j-Q i*P j).rootMultiplicity 0) by omega
  have cut:2*(∑j,l j*(p j:ℝ))≤(a i:ℝ):=by
   rw[Finset.mul_sum,←row74];apply Finset.sum_le_sum
   intro j _
   simpa only[mul_left_comm,mul_comm,mul_assoc] using mul_le_mul_of_nonneg_right (lk j) (ln j)
  linarith only[cut,show (a i:ℝ)≤3 by exact_mod_cast ia]
 have cov:=ux5 trial v.pq pm sh.fan (.inl rfl) η
 norm_num only [Nat.cast_one] at cov
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ cap74 ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem uAt6 [Infinite L] (v:Inputs g B d e P Q a a M)
 (pm:∀i,2*p i≤M i) (sh:uwB P Q p) (short74:∃i,p i=1∧a i≤3)
 (trial:Trial g d P Q p w) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/2)+(0-6*η)*(3/2)≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)=0:=by
  have hc:=v.cap i
  rw[zero i hi] at hc
  simp[show a i=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).uB7d (fun i=>i.property) (fun i=>pm i) (fun i j=>sh i j) (by
    obtain ⟨i,e,o⟩:=short74;exact ⟨⟨i,by unfold r;have:=pm i;omega⟩,e,o⟩)
  (trial.restrict r) η z le
end Inputs
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove ucn ucD
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
private theorem uAhL (s:E):d.d1 (s^2)=0:=by
 rw[sq,d.m1,mul_comm,CharTwo.add_self_eq_zero]
include N in
private theorem uAzq {s:E} {k:ℕ} (h:high (k*2) s):high (k*2) (d.d1 s):=by
 obtain ⟨a,b,bn,e⟩:=h
 apply divreg bn
 have t:=congrArg d.d1 e
 rw[map_mul φ,pow_mul,map_pow φ,d.m1,d.m1,uAhL,zero_mul,add_zero] at t
 have t':φ b*d.d1 s=(φ (X^k))^2*d.d1 (φ a)+d.d1 (φ b)*s:=by
  rw[←t,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[t',N.map1,N.map1,←map_pow,←pow_mul]
 have A:=high.mul (high.axis (K:=L) (k*2)) (high.basic (hasseDeriv 1 a))
 have B:=high.mul (high.basic (hasseDeriv 1 b)) (show high (k*2) s from ⟨a,b,bn,e⟩)
 rw[Nat.zero_add] at B
 exact high.add A B
private theorem uAuw (F:BiPoly L) (fd:F.natDegree≤5) (u:E):
 V(u) F=φ (F.coeff 0)+φ (F.coeff 1)*u+φ (F.coeff 2)*u^2+φ (F.coeff 3)*u^3+
  φ (F.coeff 4)*u^4+φ (F.coeff 5)*u^5:=by
 rw[coe_eval₂RingHom,eval₂_eq_sum_range' _ (show F.natDegree<6 by omega)]
 simp [Finset.sum_range_succ]
private theorem uAlv (g:BiPoly L) (x:L) (y:E):
 V(y+φ (C x)) (g.comp (C (C x)+X))=V(y) g:=by
 simp only[coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
 rw[add_comm y,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
private theorem uBlu (F:BiPoly L) (deg:F.natDegree≤5) (u v Δ:E)
 (de:u-v=Δ) (uv:u^2-v^2=Δ^2) (uv4:u^4-v^4=Δ^4):
 V(u) F-V(v) F=φ (F.coeff 2)*Δ^2+
    ((φ (F.coeff 1)+φ (F.coeff 3)*u^2+φ (F.coeff 5)*u^4)*Δ+
    φ (F.coeff 3)*v*Δ^2+(φ (F.coeff 4)+φ (F.coeff 5)*v)*Δ^4):=by
  rw[uAuw F deg u,uAuw F deg v,←uv,←uv4,←de]
  ring
private theorem disc74 (F:BiPoly L) (deg:F.natDegree≤5) (u v Δ:E)
 (de:u-v=Δ) (uv:u^2-v^2=Δ^2) (uv4:u^4-v^4=Δ^4)
 (df:high 5 (V(u) F+V(v) F))
 (dh:high 4 (φ (F.coeff 1)+φ (F.coeff 3)*u^2+φ (F.coeff 5)*u^4))
 (nz:(F.coeff 2).eval 0≠0) (zx:high 1 v) (yz:high 2 Δ):
 high 5 (Δ^2):=by
 have eq:=uBlu F deg u v Δ de uv uv4
 have rA:=(dh.mul yz).down (show 5≤4+2 by decide)
 have rB:=((high.basic (F.coeff 3)).mul zx).mul (yz.pow 2)
 have rest:=rA.add rB
 have vc:=high.mul (high.basic (F.coeff 5)) (zx.down (Nat.zero_le _))
 have va:=high.add (high.basic (F.coeff 4)) vc
 have vv:=high.mul va (yz.pow 4)
 have w':=vv.down (show 5≤0+2*4 by decide)
 have rest':=rest.add w'
 rw[←CharTwo.sub_eq_add,eq] at df
 have q:=df.add rest'
 rw[add_assoc (φ (F.coeff 2)*_),CharTwo.add_self_eq_zero,add_zero] at q
 exact divreg nz q
include N in
private theorem uDia {a b c:L[X]} {h f:BiPoly L} {x:L} {y z:E}
 (src:h=C a*X^4+C b*X^2+C c) (bb:X∣b)
 (fd:f.natDegree≤5)
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
 (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
 (nz:((f.comp (C (C x)+X)).coeff 2).eval 0≠0)
 (hy:high 4 (V(y) h)) (hz:high 0 z) (yz:high 2 (y+z)) (zx:high 1 (z+φ (C x)))
 (sy:V(y) f=V(y) h*d.d1 y) (sz:V(z) f=V(z) h*d.d1 z):
 high 5 ((y+z)^2):=by
 let F:=f.comp (C (C x)+X)
 let H:=h.comp (C (C x)+X)
 let u:=y+φ (C x)
 let v:=z+φ (C x)
 have de:u-v=y+z:=by unfold u v;rw[add_sub_add_right_eq_sub,CharTwo.sub_eq_add]
 have uv:u^2-v^2=(y+z)^2:=by rw[CharTwo.sub_eq_add,←add_pow_char _ _ 2,←CharTwo.sub_eq_add u v,de]
 have uv4:u^4-v^4=(y+z)^4:=by
  rw[CharTwo.sub_eq_add,show (4:ℕ)=2^2 from rfl,←add_pow_char_pow _ _ 2 2,←CharTwo.sub_eq_add u v,de]
 have hh:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have val (w:E):V(w+φ (C x)) H=V(w) h:=uAlv _ _ _
 have diff:high 5 (V(y) h+V(z) h):=by
  have eq:V(y) h-V(z) h=φ a*(y+z)^4+φ b*(y+z)^2:=by
   rw[←val y,←val z,hh,←uv,←uv4]
   simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]
   unfold u v
   ring
  rw[←CharTwo.sub_eq_add,eq]
  have Hb:high 1 (φ b):=hpoly (i:=1) (P:=b) (by rw[pow_one];exact bb)
  have A:=high.mul (high.basic a) (high.pow yz 4)
  have B:=high.mul Hb (high.pow yz 2)
  exact high.add (A.down (show 5≤0+2*4 by decide)) B
 have df:high 5 (V(u) F+V(v) F):=by
  unfold F u v
  rw[uAlv,uAlv,sy,sz]
  have eq:V(y) h*d.d1 y+V(z) h*d.d1 z=V(y) h*d.d1 (y+z)+(V(y) h+V(z) h)*d.d1 z:=by
   rw[map_add,mul_add,add_mul,←add_assoc,add_assoc (_*_ ) (_*d.d1 z),CharTwo.add_self_eq_zero,add_zero]
  rw[eq]
  have A:=hy.mul (uAzq N (k:=1) yz)
  have B:=diff.mul (usU N hz).1
  exact high.add (A.down (show 5≤4+1*2 by decide)) B
 have dh:high 4 (φ (F.coeff 1)+φ (F.coeff 3)*u^2+φ (F.coeff 5)*u^4):=by
  have hh0:H.coeff 0=h.eval (C x):=by rw[hh];simp[coeff_C_mul,coeff_X_pow]
  have hh2:H.coeff 2=b:=by rw[hh];simp[coeff_C_mul,coeff_X_pow]
  have hh4:H.coeff 4=a:=by rw[hh];simp[coeff_C_mul,coeff_X_pow]
  change F.coeff 1=(H.coeff 0).derivative at fe
  change F.coeff 3=(H.coeff 2).derivative at fe3
  change F.coeff 5=(H.coeff 4).derivative at fe5
  rw[fe,fe3,fe5,hh0,hh2,hh4]
  have eq:V(y) h=φ a*u^4+φ b*u^2+φ (h.eval (C x)):=by
   rw[←val y,hh];simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X];rfl
  have q:=uAzq N (k:=2) hy
  rw[eq,map_add d.d1,map_add d.d1,d.m1,d.m1,show u^4=(u^2)^2 by ring,uAhL,uAhL,N.map1,N.map1,N.map1,
    hasseDeriv_one,mul_zero,zero_add,mul_zero,zero_add,←pow_mul] at q
  rw[add_comm (_+_) _,add_comm (φ _) _,←add_assoc]
  exact q
 have deg:F.natDegree≤5:=by
  unfold F
  rw[natDegree_comp,add_comm (C (C x)),natDegree_X_add_C,mul_one];exact fd
 exact disc74 F deg u v (y+z) de uv uv4 df dh nz zx yz
include N in
theorem Bench.uDyt {I:Type} {P Q:I→ L[X]} {a p:I→ℕ} {x:L} {h f B:BiPoly L} {e g:ℕ}
 (v:Bench h B e P Q a p x g)
 {A₄ A₂ A₀:L[X]} (src:h=C A₄*X^4+C A₂*X^2+C A₀)
 (ex:¬OrdinaryOrder (f.comp (C (C x)+X)) 3)
 (bb:X∣A₂)
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
 (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
 (fd:f.natDegree≤5) (fc:X^2∣(f.comp (C (C x)+X)).coeff 1)
 {y:I→ E} (ye:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
 (kh:∀i,X^(a i)∣form h 4 (P i) (Q i)) (sh:uwB P Q p)
 (tall:∀i,p i=1→4≤a i):uACW P Q p:=by
 have hi (i:I) (ip:p i=1): (Q i).eval 0≠0 ∧ high 0 (y i) ∧ high 1 (y i+φ (C x)):=by
  rw[v.hit] at ip
  split at ip
  case isFalse=>omega
  rename_i q
  refine ⟨?_,finiteHit (v.pq i) q (ye i)⟩
  intro z
  rw[z,mul_zero] at q
  exact (v.pq i).elim (fun h=>h q) (fun h=>h z)
 intro i j pi pj
 obtain ⟨qi,yi,ix⟩:=hi i pi
 obtain ⟨qj,yj,jx⟩:=hi j pj
 have eq:φ (P i*Q j-Q i*P j)=φ (Q i*Q j)*(y i+y j):=by
  rw[CharTwo.sub_eq_add,map_add,map_mul,map_mul,map_mul,←ye i,←ye j];ring
 have yz:high 2 (y i+y j):=by
  have w:=hpoly (sh i j pi pj)
  rw[eq] at w
  exact divreg (by rw[eval_mul];exact mul_ne_zero qi qj) w
 have hy:high 4 (V(y i) h):=(valForm qi (v.qn i) (ye i) v.hd.le (kh i)).down (tall i pi)
 have pf:high 3 (V(y i) f):=by rw[slo];exact (hy.mul (usU N yi).1).down (by decide)
 have nz:=lead53 _ _ ix (uAsv ix fc pf) fc ex
 have q:=uDia N src bb fd fe fe3 fe5 nz hy yj yz jx (slo i) (slo j)
 have dv:X^5∣(P i*Q j-Q i*P j)^2:=by
  apply unpoly
  rw[map_pow,eq,mul_pow]
  have bill:=((high.basic (Q i*Q j)).pow 2).mul q
  exact bill
 by_cases h0:P i*Q j-Q i*P j=0
 ·simp[h0]
 have m:5≤((P i*Q j-Q i*P j)^2).rootMultiplicity 0:=by
  rw[le_rootMultiplicity_iff (pow_ne_zero 2 h0),C_0,sub_zero]
  exact dv
 rw[pow_two,rootMultiplicity_mul (mul_ne_zero h0 h0)] at m
 simpa only[C_0,sub_zero] using (le_rootMultiplicity_iff (a:=0) h0).mp (show 3≤(P i*Q j-Q i*P j).rootMultiplicity 0 by omega)
private theorem disc78 (F:BiPoly L) (deg:F.natDegree≤5) (u v Δ:E)
 (de:u-v=Δ) (uv:u^2-v^2=Δ^2) (uv4:u^4-v^4=Δ^4)
 (df:high 7 (V(u) F+V(v) F))
 (dh:high 6 (φ (F.coeff 1)+φ (F.coeff 3)*u^2+φ (F.coeff 5)*u^4))
 (nz:(F.coeff 2).eval 0≠0) (zx:high 1 v) (yz:high 3 Δ):
 high 7 (Δ^2):=by
 have eq:=uBlu F deg u v Δ de uv uv4
 have rA:=(dh.mul yz).down (show 7≤6+3 by decide)
 have rB:=((high.basic (F.coeff 3)).mul zx).mul (yz.pow 2)
 have rest:=rA.add rB
 have vc:=high.mul (high.basic (F.coeff 5)) (zx.down (Nat.zero_le _))
 have va:=high.add (high.basic (F.coeff 4)) vc
 have vv:=high.mul va (yz.pow 4)
 have w':=vv.down (show 7≤0+3*4 by decide)
 have rest':=rest.add w'
 rw[←CharTwo.sub_eq_add,eq] at df
 have q:=df.add rest'
 rw[add_assoc (φ (F.coeff 2)*_),CharTwo.add_self_eq_zero,add_zero] at q
 exact divreg nz q
include N in
private theorem uDia78 {a b c:L[X]} {h f:BiPoly L} {x:L} {y z:E}
 (src:h=C a*X^4+C b*X^2+C c) (bb:X∣b)
 (fd:f.natDegree≤5)
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
 (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
 (nz:((f.comp (C (C x)+X)).coeff 2).eval 0≠0)
 (hy:high 6 (V(y) h)) (hz:high 0 z) (yz:high 3 (y+z)) (zx:high 1 (z+φ (C x)))
 (sy:V(y) f=V(y) h*d.d1 y) (sz:V(z) f=V(z) h*d.d1 z):
 high 7 ((y+z)^2):=by
 let F:=f.comp (C (C x)+X)
 let H:=h.comp (C (C x)+X)
 let u:=y+φ (C x)
 let v:=z+φ (C x)
 have de:u-v=y+z:=by unfold u v;rw[add_sub_add_right_eq_sub,CharTwo.sub_eq_add]
 have uv:u^2-v^2=(y+z)^2:=by rw[CharTwo.sub_eq_add,←add_pow_char _ _ 2,←CharTwo.sub_eq_add u v,de]
 have uv4:u^4-v^4=(y+z)^4:=by
  rw[CharTwo.sub_eq_add,show (4:ℕ)=2^2 from rfl,←add_pow_char_pow _ _ 2 2,←CharTwo.sub_eq_add u v,de]
 have hh:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have val (w:E):V(w+φ (C x)) H=V(w) h:=uAlv _ _ _
 have diff:high 7 (V(y) h+V(z) h):=by
  have eq:V(y) h-V(z) h=φ a*(y+z)^4+φ b*(y+z)^2:=by
   rw[←val y,←val z,hh,←uv,←uv4]
   simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]
   unfold u v
   ring
  rw[←CharTwo.sub_eq_add,eq]
  have Hb:high 1 (φ b):=hpoly (i:=1) (P:=b) (by rw[pow_one];exact bb)
  have A:=high.mul (high.basic a) (high.pow yz 4)
  have B:=high.mul Hb (high.pow yz 2)
  exact high.add (A.down (show 7≤0+3*4 by decide)) B
 have df:high 7 (V(u) F+V(v) F):=by
  unfold F u v
  rw[uAlv,uAlv,sy,sz]
  have eq:V(y) h*d.d1 y+V(z) h*d.d1 z=V(y) h*d.d1 (y+z)+(V(y) h+V(z) h)*d.d1 z:=by
   rw[map_add,mul_add,add_mul,←add_assoc,add_assoc (_*_ ) (_*d.d1 z),CharTwo.add_self_eq_zero,add_zero]
  rw[eq]
  have A:=hy.mul (uAzq N (k:=1) (yz.down (by decide)))
  have B:=diff.mul (usU N hz).1
  exact high.add (A.down (show 7≤6+1*2 by decide)) B
 have dh:high 6 (φ (F.coeff 1)+φ (F.coeff 3)*u^2+φ (F.coeff 5)*u^4):=by
  have hh0:H.coeff 0=h.eval (C x):=by rw[hh];simp[coeff_C_mul,coeff_X_pow]
  have hh2:H.coeff 2=b:=by rw[hh];simp[coeff_C_mul,coeff_X_pow]
  have hh4:H.coeff 4=a:=by rw[hh];simp[coeff_C_mul,coeff_X_pow]
  change F.coeff 1=(H.coeff 0).derivative at fe
  change F.coeff 3=(H.coeff 2).derivative at fe3
  change F.coeff 5=(H.coeff 4).derivative at fe5
  rw[fe,fe3,fe5,hh0,hh2,hh4]
  have eq:V(y) h=φ a*u^4+φ b*u^2+φ (h.eval (C x)):=by
   rw[←val y,hh];simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X];rfl
  have q:=uAzq N (k:=3) hy
  rw[eq,map_add d.d1,map_add d.d1,d.m1,d.m1,show u^4=(u^2)^2 by ring,uAhL,uAhL,N.map1,N.map1,N.map1,
    hasseDeriv_one,mul_zero,zero_add,mul_zero,zero_add,←pow_mul] at q
  rw[add_comm (_+_) _,add_comm (φ _) _,←add_assoc]
  exact q
 have deg:F.natDegree≤5:=by
  unfold F
  rw[natDegree_comp,add_comm (C (C x)),natDegree_X_add_C,mul_one];exact fd
 exact disc78 F deg u v (y+z) de uv uv4 df dh nz zx yz
include N in
theorem Bench.uDyt78 {I:Type} {P Q:I→ L[X]} {a p:I→ℕ} {x:L} {h f B:BiPoly L} {e g:ℕ}
 (v:Bench h B e P Q a p x g)
 {A₄ A₂ A₀:L[X]} (src:h=C A₄*X^4+C A₂*X^2+C A₀)
 (ex:¬OrdinaryOrder (f.comp (C (C x)+X)) 3)
 (bb:X∣A₂)
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
 (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
 (fd:f.natDegree≤5) (fc:X^2∣(f.comp (C (C x)+X)).coeff 1)
 {y:I→ E} (ye:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
 (kh:∀i,X^(a i)∣form h 4 (P i) (Q i)) (sh:uACW P Q p)
 (tall:∀i,p i=1→6≤a i):uACW78 P Q p:=by
 have hi (i:I) (ip:p i=1): (Q i).eval 0≠0 ∧ high 0 (y i) ∧ high 1 (y i+φ (C x)):=by
  rw[v.hit] at ip
  split at ip
  case isFalse=>omega
  rename_i q
  refine ⟨?_,finiteHit (v.pq i) q (ye i)⟩
  intro z
  rw[z,mul_zero] at q
  exact (v.pq i).elim (fun h=>h q) (fun h=>h z)
 intro i j pi pj
 obtain ⟨qi,yi,ix⟩:=hi i pi
 obtain ⟨qj,yj,jx⟩:=hi j pj
 have eq:φ (P i*Q j-Q i*P j)=φ (Q i*Q j)*(y i+y j):=by
  rw[CharTwo.sub_eq_add,map_add,map_mul,map_mul,map_mul,←ye i,←ye j];ring
 have yz:high 3 (y i+y j):=by
  have w:=hpoly (sh i j pi pj)
  rw[eq] at w
  exact divreg (by rw[eval_mul];exact mul_ne_zero qi qj) w
 have hy:high 6 (V(y i) h):=(valForm qi (v.qn i) (ye i) v.hd.le (kh i)).down (tall i pi)
 have pf:high 3 (V(y i) f):=by rw[slo];exact (hy.mul (usU N yi).1).down (by decide)
 have nz:=lead53 _ _ ix (uAsv ix fc pf) fc ex
 have q:=uDia78 N src bb fd fe fe3 fe5 nz hy yj yz jx (slo i) (slo j)
 have dv:X^7∣(P i*Q j-Q i*P j)^2:=by
  apply unpoly
  rw[map_pow,eq,mul_pow]
  have bill:=((high.basic (Q i*Q j)).pow 2).mul q
  exact bill
 by_cases h0:P i*Q j-Q i*P j=0
 ·simp[h0]
 have m:7≤((P i*Q j-Q i*P j)^2).rootMultiplicity 0:=by
  rw[le_rootMultiplicity_iff (pow_ne_zero 2 h0),C_0,sub_zero]
  exact dv
 rw[pow_two,rootMultiplicity_mul (mul_ne_zero h0 h0)] at m
 simpa only[C_0,sub_zero] using (le_rootMultiplicity_iff (a:=0) h0).mp (show 4≤(P i*Q j-Q i*P j).rootMultiplicity 0 by omega)

end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end

set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
section
variable {I:Type} [Fintype I] {P Q:I→ L[X]} {M p:I→ℕ}

/-- On one of two slopes, large contact forces agreement to within one order of contact. -/
def Fan72 (one:Bool) (P Q:I→ L[X]) (p a:I→ℕ) : Prop :=
 if one then uwB P Q p else
 ∃s:I→Bool,
   (∀i j,p i=1→p j=1→s i=s j→X^2∣P i*Q j-Q i*P j) ∧
   (∀i,p i=1→s i=false→a i≤2) ∧
   (∀i j,p i=1→p j=1→s i=true→s j=true→X^(a i-1)∣P i*Q j-Q i*P j)
variable {one:Bool} {a:I→ℕ}
theorem Fan72.restrict (sh:Fan72 one P Q p a) (r:I→Prop):
 Fan72 one (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) (fun i=>a i):=by
 cases one
 ·obtain ⟨s,e,h,g⟩:=sh
  exact ⟨fun i=>s i,fun i j=>e i j,fun i=>h i,fun i j=>g i j⟩
 exact fun i j=>sh i j
theorem uAsa {g:L[X][X]} {d w:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (η:ℝ) (u:I→ℝ):
  0≤η^2*(if one then 1/2 else 2/3)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have pm' (i:I):2*p i≤M i:=by have:=pm i;omega
 cases one
 ·obtain ⟨s,ls,_,_⟩:=sh
  have fan:fan54 P Q p 2:=by
   refine ⟨{0,1},by simp,fun i=>if s i then 1 else 0,?_,?_⟩
   ·intro i _;cases s i<;>simp
   intro i j ip jp eq
   apply ls i j ip jp
   cases e:s i <;>cases e':s j <;>simp[e,e'] at eq ⊢
  simpa [show (2:ℝ)+1=3 by norm_num,show (1:ℝ)+1=2 by norm_num] using ux5 t pq pm' fan (.inr (.inr (.inr rfl))) η u
 simpa [show (2:ℝ)+1=3 by norm_num,show (1:ℝ)+1=2 by norm_num] using ux5 t pq pm' (uwB.fan sh) (.inl rfl) η u
private theorem uAhj {p:ℕ} {i j:I} (hd:X^p∣P i*Q j-Q i*P j) (im:p≤M i) (jm:p≤M j):
 (p:ℝ)≤kernel P Q M i j:=by
 unfold kernel
 split
 ·exact_mod_cast le_min im jm
 rename_i hn
 exact_mod_cast le_min (le_min im jm) ((le_rootMultiplicity_iff hn).mpr (by simpa using hd))

private theorem uBPm (sh:Fan72 false P Q p a) (pm:∀i,4*p i≤M i) (am:∀i,a i≤M i)
 (pp:∀i,p i=0∨p i=1) (l:I→ℝ) (ln:∀i,0≤l i) (V:ℕ)
 (bd:∀i,p i=1→ potential (kernel P Q M) l i ≤(a i:ℝ)+V/3)
 (root:∀i j,p i=1→p j=1→X∣P i*Q j-Q i*P j):
 ∑i,l i*(p i:ℝ)≤5/3+(V:ℝ)/3:=by
 obtain ⟨s,ls,small,deep⟩:=sh
 let f(i:I):ℝ:=if p i=1 ∧ s i=true then l i else 0
 let g(i:I):ℝ:=if p i=1 ∧ s i=false then l i else 0
 let A:=∑i,f i
 let B:=∑i,g i
 have eq:∑i,l i*(p i:ℝ)=A+B:=by
  unfold A B
  rw[←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=>by rcases pp i with h|h <;>cases e:s i<;>simp[f,g,h,e])
 have An:0≤A:=Finset.sum_nonneg (fun i _=>by unfold f;split;exact ln i;exact le_rfl)
 have Bn:0≤B:=Finset.sum_nonneg (fun i _=>by unfold g;split;exact ln i;exact le_rfl)
 have v0:0≤(V:ℝ):=by positivity

 have pay(i:I)(ip:p i=1)(K:ℕ)
   (tie:∀j,p j=1→s i=true→s j=true→(K:ℝ)≤kernel P Q M i j):
   (if s i then (K:ℝ)*A+B else A+2*B)≤(a i:ℝ)+(V:ℝ)/3:=by
  apply le_trans _ (bd i ip)
  let u:ℝ:=if s i then (K:ℝ) else 1
  let v:ℝ:=if s i then 1 else 2
  rw[show (if s i then (K:ℝ)*A+B else A+2*B)=u*A+v*B by cases e:s i<;>simp[u,v,e]]
  unfold A B potential
  rw[Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have nn:0≤kernel P Q M i j:=by unfold kernel;split<;>positivity
  rcases pp j with jp|jp
  ·simp only[f,g,jp,zero_ne_one,false_and,if_false,mul_zero,add_zero]
   exact mul_nonneg nn (ln _)
  have im:4≤M i:=by have:=pm i;omega
  have jm:4≤M j:=by have:=pm j;omega
  have lo:(1:ℝ)≤kernel P Q M i j:=by
   exact_mod_cast uAhj (M:=M) (p:=1) (by simpa using root i j ip jp) (by omega) (by omega)
  cases si:s i <;>cases sj:s j <;>simp only[f,g,u,v,si,sj,jp,↓reduceIte,true_and,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,mul_zero,add_zero,zero_add]
  ·apply mul_le_mul_of_nonneg_right _ (ln _)
   exact_mod_cast uAhj (ls i j ip jp (si.trans sj.symm)) (by omega) (by omega)
  ·exact mul_le_mul_of_nonneg_right lo (ln _)
  ·exact mul_le_mul_of_nonneg_right lo (ln _)
  exact mul_le_mul_of_nonneg_right (tie j jp si sj) (ln _)
 have pA:A≤1∨2*A+B≤3+(V:ℝ)/3:=by
  by_cases ex:∃i,p i=1 ∧ s i=true
  ·let U:=Finset.univ.filter (fun i=>p i=1 ∧ s i=true)
   have un:U.Nonempty:=by obtain ⟨i,h⟩:=ex; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
   obtain ⟨i,iu,mi⟩:=Finset.exists_min_image U a un
   obtain ⟨ip,si⟩:=(Finset.mem_filter.mp iu).2
   let K:=max 2 (a i-1)
   have high (j:I)(jp:p j=1)(is:s i=true)(js:s j=true):(K:ℝ)≤kernel P Q M i j:=by
    have lm:=mi j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,jp,js⟩)
    have im:=pm i
    have jm:=pm j
    apply uAhj
    ·unfold K
     rcases max_choice 2 (a i-1) with e|e<;>rw[e]
     ·exact ls i j ip jp (is.trans js.symm)
     exact deep i j ip jp is js
    ·unfold K;have:=am i;omega
    unfold K;have:=am j;omega
   have q:=pay i ip K high
   rw[if_pos si] at q
   have k2:(2:ℝ)≤K:=by exact_mod_cast le_max_left 2 (a i-1)
   have ka:(a i:ℝ)≤K+1:=by exact_mod_cast (show a i≤K+1 by unfold K;omega)
   by_cases h:A≤1
   ·exact .inl h
   right
   have t:=mul_nonneg (sub_nonneg.mpr k2) (sub_nonneg.mpr (not_le.mp h).le)
   linarith only [t,q,ka]
  have hz:A=0:=Finset.sum_eq_zero (fun i _=>if_neg (fun h=>ex ⟨i,h⟩))
  left;linarith only[hz]
 have pB:B=0∨A+2*B≤2+(V:ℝ)/3:=by
  by_cases ex:∃i,p i=1 ∧ s i=false
  ·obtain ⟨i,ip,is⟩:=ex
   have q:=pay i ip 0 (by intro j _ t;rw[is] at t;contradiction)
   rw[if_neg (by simp[is])] at q
   have hi:(a i:ℝ)≤2:=by exact_mod_cast small i ip is
   right;linarith only[hi,q]
  exact .inl (Finset.sum_eq_zero (fun i _=>if_neg (fun h=>ex ⟨i,h⟩)))
 rw[eq]
 rcases pA with u|u <;>rcases pB with v|v <;>linarith only[u,v,v0,An,Bn]
end
local notation "ι" => emb L
variable {one:Bool}
private theorem pair75 {I:Type} [Fintype I] (D:I→I→ℝ) (sy:∀i j,D i j=D j i) (u w:I→ℝ):
 (∑i,u i*potential D w i)=∑i,w i*potential D u i:=by
 simp only[potential,Finset.mul_sum]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw[sy i j]
 ring
private theorem quad75 {I:Type} [Fintype I] (D:I→I→ℝ) (sy:∀i j,D i j=D j i)
 (psd:∀u:I→ℝ,0≤∑i,u i*(∑j,D i j*u j)) (b:I→ℝ) (p:I→ℕ)
 (proj:∀i,potential D b i=(p i:ℝ)) (η:ℝ) (u:I→ℝ):
 0≤η^2*(∑i,b i*p i)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j):=by
 let t:=fun i=>u i+η*b i
 have exp(i:I):(∑j,D i j*t j)=potential D u i+η*p i:=by
  rw[←proj]
  unfold t potential
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _=>by ring)
 have h:=psd t
 simp only[exp] at h
 have cross:(∑i,b i*potential D u i)=(∑i,u i*p i):=by
  rw[pair75 D sy]
  simp only[proj]
 have eq:(∑i,t i*(potential D u i+η*p i))=
   η^2*(∑i,b i*p i)+η*(∑i,u i*p i)+η*(∑i,b i*potential D u i)+∑i,u i*potential D u i:=by
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold t
  ring
 rw[eq,cross] at h
 change 0≤_+_+∑i,u i*potential D u i
 linarith only[h]
private theorem proj75 {I:Type} [Fintype I] {P Q:I→ L[X]} {a p M:I→ℕ}
 {g:L[X][X]} {d w:ℕ} (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
 (tr:Trial g d P Q p w) (pp:∀i,p i=0∨p i=1)
 (sy:∀i j,kernel P Q M i j=kernel P Q M j i)
 (x:I→ℝ) (xn:∀i,0≤x i) (xe:∀i,potential (kernel P Q M) x i=1)
 (l:I→ℝ) (lv:∀i,potential (kernel P Q M) l i=(a i:ℝ))
 (jt:bonus75 P Q p a) (cap:M=capW a p 0 0) (η:ℝ):
 ∃ρ:ℝ,3*(∑i,l i*(p i:ℝ))+4*ρ≤7∧
  ∀u:I→ℝ,0≤η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 let b:=fun i=>x i*(p i:ℝ)
 let r:=fun i=>p i=1
 have bn(i:I):0≤b i:=mul_nonneg (xn i) (by positivity)
 have bz(i:I)(no:¬r i):b i=0:=by simp[b,(pp i).resolve_right no]
 have dis(i j:I)(ip:p i=1)(jp:p j≠1):kernel P Q M i j=0:=by
  rcases tr with h|⟨T,_,_,e⟩
  ·rw[h] at ip;contradiction
  have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
  have hj:(P j).eval 0≠T.eval 0*(Q j).eval 0:=by intro hj;exact jp (by simp[e,hj])
  have nq:(Q i).eval 0≠0:=by
   rcases pq i with h|h
   ·exact right_ne_zero_of_mul (hi ▸ h)
   exact h
  have nz:¬IsRoot (P i*Q j-Q i*P j) 0:=by
   rw[IsRoot.def,eval_sub,eval_mul,eval_mul,hi,sub_eq_zero]
   exact fun eq=>hj (mul_left_cancel₀ nq (by linear_combination -eq))
  have ne:P i*Q j-Q i*P j≠0:=by intro e;apply nz;rw[e];simp
  simp[kernel,ne,rootMultiplicity_eq_zero nz]
 have proj(i:I):potential (kernel P Q M) b i=(p i:ℝ):=by
  rw[←one_mul (p i:ℝ),←xe i]
  unfold potential
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq:p i=p j
  ·rw[eq];unfold b;ring
  have z:kernel P Q M i j=0:=by
   rcases pp i with ip|ip
   ·rw[sy];apply dis j i ((pp j).resolve_left (fun h=>eq (ip.trans h.symm)));omega
   exact dis i j ip (by omega)
  rw[z,zero_mul,zero_mul,zero_mul]
 refine ⟨∑i,b i*(p i:ℝ),?_,quad75 _ sy ?_ b p proj η⟩
 ·have h:=jt (Subtype r) Subtype.val (fun i=>i.property) (fun i=>b i) (fun i=>bn i) (by
   intro i
   rw[←cap]
   have eq:=proj i
   rw[show p i=1 from i.property,Nat.cast_one] at eq
   unfold potential at eq
   rw[trim r _ (fun j hj=>by rw[bz j hj,mul_zero])] at eq
   exact eq)
  have hl:(∑i,l i*(p i:ℝ))=∑i:Subtype r,b i*(a i:ℝ):=by
   simp only [←proj, pair75 (kernel P Q M) sy l b,lv]
   exact trim r _ (fun i no=>by rw[bz i no,zero_mul])
  have hb:(∑i,b i*(p i:ℝ))=∑i:Subtype r,b i:=by
   rw[trim r _ (fun i no=>by rw[bz i no,zero_mul])]
   exact Finset.sum_congr rfl (fun i _=>by rw[show p i=1 from i.property,Nat.cast_one,mul_one])
  rw[hl,hb]
  exact h
 intro u
 exact (nn_fee (tie P Q M 0) u (swap P Q M 0) (merge P Q M 0 pq)
   _ (fun _ _ _ _=>Finset.mem_univ _)).trans (initial P Q M pq u)

namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem uDhz [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (trial:Trial g d P Q p w) (jt:one=true→bonus75 P Q p a)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η) (cz:c=0) (vz:V=0) (wz:w=2) (et:η=159/100)
  (mc:M=capW a p 0 0):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-2415/100
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.chargeRoot m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤(if one then (w:ℝ)+V/3 else 5/3+V/3):=by
  cases one
  ·refine uBPm sh pm ?_ pp l ln V ?_ ?_
   ·intro i;have h:=v.cap i;rw[ks] at h;omega
   ·rw[eq]
    exact fun i _=>(lv i).le
   intro i j ip jp
   rcases trial with h0|⟨T,_,_,e⟩
   ·simp[h0] at ip
   have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
   have hj:(P j).eval 0=T.eval 0*(Q j).eval 0:=by by_contra ne;simp[e,ne] at jp
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,hj]
   ring
  exact trial.upper v m pos h rp vn ln lu
 have alt:∃ρ:ℝ,3*η^2*ρ+(6*η-(c:ℝ))*(∑i,l i*(p i:ℝ))≤2415/100∧
   ∀u:I→ℝ,0≤η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
  cases one
  ·refine ⟨2/3,?_,uAsa trial v.pq pm sh η⟩
   norm_num [vz,cz,et] at db ⊢
   linarith only [db]
  obtain ⟨x,xn,xe,_⟩:=(Point.paths m).vertical (v.tag m pos)
  obtain ⟨ρ,cost,cov⟩:=proj75 v.pq trial pp (M:=M) (by rw[eq];exact fun _ _=>Point.sym _ _) x xn
    (by rw[eq];exact xe) l (by
     rw[eq]
     intro i
     have t:=lv i
     rw[vz,Nat.cast_zero,zero_div,add_zero] at t
     exact t) (jt rfl) mc η
  refine ⟨ρ,?_,cov⟩
  norm_num [vz,cz,wz,et] at db ⊢
  linarith only[cost,db]
 obtain ⟨ρ,cost,cov⟩:=alt
 rw[eq] at cov ⊢
 have db':∑i,l i*(p i:ℝ)≤∑i,l i*(p i:ℝ):=le_rfl
 refine le_trans ?_ (u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv (c:ℝ) _ _ η z ρ db' ?_ le cov)
 ·linarith only[cost]
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem uDhr [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (trial:Trial g d P Q p w) (jt:one=true→bonus75 P Q p a)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η) (cz:c=0) (vz:V=0) (wz:w=2) (et:η=159/100)
  (mc:M=capW a p 0 0):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-2415/100
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).uDhz (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (trial.restrict r)
  (fun eq J _ f=>jt eq J (fun j=>(f j).val))
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le cz vz wz et (by rw[mc];rfl)
theorem uDhv [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (trial:Trial g d P Q p w) (jt:one=true→bonus75 P Q p a)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η) (cz:c=0) (vz:V=0) (wz:w=2) (et:η=159/100)
  (mc:M=capW a p 0 0):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-2415/100
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.uAlW m pos h r rp mr top qu)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤(if one then (w:ℝ)+V/3 else 5/3+V/3):=by
  cases one
  ·refine uBPm sh pm ?_ pp l ln V ?_ ?_
   ·intro i;have h:=v.cap i;rw[ks] at h;omega
   ·rw[eq]
    exact fun i _=>(lv i).le
   intro i j ip jp
   rcases trial with h0|⟨T,_,_,e⟩
   ·simp[h0] at ip
   have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
   have hj:(P j).eval 0=T.eval 0*(Q j).eval 0:=by by_contra ne;simp[e,ne] at jp
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,hj]
   ring
  exact trial.upper v m pos h rp vn ln lu
 have alt:∃ρ:ℝ,3*η^2*ρ+(6*η-(c:ℝ))*(∑i,l i*(p i:ℝ))≤2415/100∧
   ∀u:I→ℝ,0≤η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
  cases one
  ·refine ⟨2/3,?_,uAsa trial v.pq pm sh η⟩
   norm_num [vz,cz,et] at db ⊢
   linarith only [db]
  obtain ⟨x,xn,xe,_⟩:=(Point.paths m).vertical (v.tag m pos)
  obtain ⟨ρ,cost,cov⟩:=proj75 v.pq trial pp (M:=M) (by rw[eq];exact fun _ _=>Point.sym _ _) x xn
    (by rw[eq];exact xe) l (by
     rw[eq]
     intro i
     have t:=lv i
     rw[vz,Nat.cast_zero,zero_div,add_zero] at t
     exact t) (jt rfl) mc η
  refine ⟨ρ,?_,cov⟩
  norm_num [vz,cz,wz,et] at db ⊢
  linarith only[cost,db]
 obtain ⟨ρ,cost,cov⟩:=alt
 rw[eq] at cov ⊢
 have db':∑i,l i*(p i:ℝ)≤∑i,l i*(p i:ℝ):=le_rfl
 refine le_trans ?_ (u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv (c:ℝ) _ _ η z ρ db' ?_ le cov)
 ·linarith only[cost]
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[eq,uAmw h gd pr low]
theorem uDht [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (trial:Trial g d P Q p w) (jt:one=true→bonus75 P Q p a)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η) (cz:c=0) (vz:V=0) (wz:w=2) (et:η=159/100)
  (mc:M=capW a p 0 0):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-2415/100
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).uDhv (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (trial.restrict r)
  (fun eq J _ f=>jt eq J (fun j=>(f j).val))
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le cz vz wz et (by rw[mc];rfl)
end Inputs
section
variable {I:Type} [Fintype I] [Infinite L] {h B:L[X][X]} {P Q:I→ L[X]} {a p:I→ℕ}
/-- The outside-root credit and the unmarked case share the same
energy bound with a separate estimate on each of the two slopes. -/
theorem uvw (r:Repair h B 13 P Q a p 2 0 0 0)
 (sh:Fan72 one P Q p a)
 (alt:one=true→(∃i,p i=1∧a i≤3)∨bonus75 P Q p a) (marked:∀i,p i=1→0<a i) (z:ℝ)
 (reward:ℝ) (paid:reward=0∨reward=1∧h.map (evalRingHom 0)≠0∧(h.coeff 4).eval 0=0∧
   (B.coeff 13).eval 0=0∧∀i,(Q i).eval 0≠0):
 6*z*∑i,(a i:ℝ)+6*z*(159/100)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW a p 0 0) i j+reward≤2415/100:=by
 let M:=capW a p 0 0
 have cap (i:I):3*a i+0+0*p i≤M i:=by unfold M capW capV;omega
 have pp (i:I):p i=0∨p i=1:=by
  rcases r.trial with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw[e];split<;>simp
 have pm (i:I):4*p i≤M i:=by
  unfold M capW capV
  rcases pp i with q|q
  ·omega
  have := marked i q
  omega
 have data:Inputs h B 4 13 P Q a a M:=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 by_cases sm:one=true∧∃i,p i=1∧a i≤3
 ·obtain ⟨rfl,sm⟩:=sm
  have q:=data.uAt6 (fun i=>by have:=pm i;omega) sh sm r.trial (159/100) z (by norm_num)
  have br:reward≤1:=by rcases paid with h|⟨h,_⟩<;>linarith only[h]
  unfold M at q
  linarith only[q,br]
 have jt:one=true→bonus75 P Q p a:=fun eq=>(alt eq).resolve_left (fun a=>sm ⟨eq,a⟩)
 rcases paid with r0|⟨r0,pr,low,top,qu⟩
 ·have v:=data.uDhr pm sh r.trial jt (c:=0) (V:=0) (fun i=>by simp)
    (by omega) (159/100) z (by norm_num) rfl rfl rfl rfl rfl
  cases one<;>norm_num[M,r0] at v ⊢ <;>linarith only [v]
 ·have v:=data.uDht pm sh r.trial jt (c:=0) (V:=0) (fun i=>by simp)
    (by omega) r.hdeg pr low top qu (159/100) z (by norm_num) rfl rfl rfl rfl rfl
  cases one<;>norm_num[M,r0] at v ⊢ <;>linarith only [v]
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end

set_option maxHeartbeats 1750000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove ucn ucD
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
private theorem uCep {F:Type} [DecidableEq F] (S:Finset F) (h:S.card≤2) {β:F} (hb:β∈S):
 ∀u∈S,∀v∈S,(decide (u=β)=decide (v=β) ↔ u=v):=by
 intro u hu v hv
 constructor
 ·intro e
  by_cases b:u=β
  ·subst u
   simpa [eq_comm] using e
  have c:v≠β:=by intro h;subst v;simp[b] at e
  have small:(S.erase β).card≤1:=by have:=Finset.card_erase_add_one hb;omega
  exact (Finset.card_le_one_iff.mp small) (Finset.mem_erase.mpr ⟨b,hu⟩) (Finset.mem_erase.mpr ⟨c,hv⟩)
 ·intro e;rw[e]

private theorem uDLM {A B R S Q W:L[X]} (u v:L)
 (h:A=C u*Q+X*R) (e:B=C u*W+X*S) (n:ℕ):
 (X^(n+1)∣A*W-Q*B) ↔ X^n∣R*W-Q*S:=by
 rw[h,e,show (C u*Q+X*R)*W-Q*(C u*W+X*S)=X*(R*W-Q*S) by ring,
   pow_succ',mul_dvd_mul_iff_left X_ne_zero]

private theorem uCDA {R S Q W:L[X]} (q:Q.eval 0≠0) (w:W.eval 0≠0):
 R.eval 0/Q.eval 0=S.eval 0/W.eval 0 ↔ X^1∣R*W-Q*S:=by
 rw[div_eq_div_iff q w,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
    eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm (Q.eval 0)]
private theorem uAhG {u v:E} {k:ℕ} (hu:high k u) (eq:v=u):high k v:=eq.symm ▸ hu
private theorem uBOZ {k t:ℕ} {u v:E} (hu:high k u) (nu:¬high (k+1) u)
 (m:high (k*2+t) (u^2*v)):high t v:=by
 obtain ⟨p,q,nq,eq⟩:=hu
 have pn:p.eval 0≠0:=by
  intro hz
  rw[←coeff_zero_eq_eval_zero,←X_dvd_iff] at hz
  obtain ⟨r,er⟩:=hz
  exact nu ⟨r,q,nq,by rw[pow_succ,mul_assoc,←er,eq]⟩
 have k0:=((high.basic q).pow 2).mul m
 rw[zero_mul,zero_add,←mul_assoc,←mul_pow,eq,map_mul,mul_pow,←map_pow,←pow_mul,mul_assoc] at k0
 apply high.cancel (b:=p^2) (by rw[eval_pow];exact pow_ne_zero _ pn)
 rw[map_pow]
 obtain ⟨A,B,nb,hb⟩:=k0
 have nx:φ (X^(k*2))≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr (pow_ne_zero _ X_ne_zero)
 refine ⟨A,B,nb,mul_left_cancel₀ nx ?_⟩
 rw[mul_left_comm, hb, pow_add,mul_assoc,map_mul]
private theorem uAcn {u v:E} {P Q R S:L[X]} {k:ℕ}
 (p:φ Q*u=φ P) (r:φ S*v=φ R) (q:Q.eval 0≠0) (s:S.eval 0≠0):
 high k (u-v) ↔ X^k∣P*S-Q*R:=by
 have eq:φ (Q*S)*(u-v)=φ (P*S-Q*R):=by
  rw[map_sub,map_mul,map_mul,map_mul,←p,←r]
  ring
 constructor
 ·intro a
  apply unpoly
  rw[←eq]
  exact ((high.basic (Q*S)).mul a).down (by omega)
 intro b
 apply high.cancel (b:=Q*S) (by rw[eval_mul];exact mul_ne_zero q s)
 rw[eq]
 exact hpoly b
private theorem uDiZ {k:ℕ} (a b c A B C D F G t u v y z:E) (kp:1≤k) (uv:v=t+u)
 (vh:high 1 v) (uh:high k u) (nv:¬high (k+1) u)
 (ah:high 0 a) (dh:high 0 D) (fh:high 0 F) (gh:high 0 G) (zh:high 0 z)
 (ded:high (k*2+1) ((a*t^4+b*t^2+c)*(z-y)))
 (term:high (k*2+1) (u*(B+D*t^2+G*t^4)))
 (s1:A+B*t+C*t^2+D*t^3+F*t^4+G*t^5=(a*t^4+b*t^2+c)*y)
 (s2:A+B*v+C*v^2+D*v^3+F*v^4+G*v^5=(a*v^4+b*v^2+c)*z):
 high 1 (C-b*z):=by
 have v0:=high.down vh (by decide:0≤1)
 have gv:=high.mul gh v0
 have az:=high.mul ah zh
 have sub:=high.sub (high.add fh gv) az
 have uu:=high.pow uh 2
 have uu0:=high.mul uu sub
 have q:=high.down uu0 (j:=1) (by omega)
 have dv:=high.mul dh vh
 have tail:=high.add dv q
 have ut:=high.mul uu tail
 have E2:=high.sub (high.sub ded term) ut
 refine uBOZ uh nv ?_
 refine uAhG E2 ?_
 have h2:v^2=t^2+u^2:=by rw[uv,add_pow_char _ _ 2]
 have h4:v^4=t^4+u^4:=by rw[uv,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 have h3:v^3=(t^2+u^2)*(t+u):=by rw[←h2,←uv,pow_succ]
 have h5:v^5=(t^4+u^4)*(t+u):=by rw[←h4,←uv,pow_succ]
 rw[h2,h4,h3,h5,uv] at s2
 rw[uv]
 linear_combination s2-s1
include N in
private theorem uBNw {y z:E} {k:ℕ} (kp:1≤k) {m₀:ℕ} (ku:k+2≤m₀)
 (src:h=C a*X^4+C b*X^2+C c)
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
 (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
 (fd:f.natDegree≤5)
 (hy:high 1 (y-φ (C x))) (hz:high 1 (z-φ (C x)))
 (hh:high m₀ (V(y) h)) (sy:V(y) f=V(y) h*d.d1 y) (sz:V(z) f=V(z) h*d.d1 z)
 (hd:high k (z-y)) (neq:¬high (k+1) (z-y)):
 high 1 (φ ((f.comp (C (C x)+X)).coeff 2)-φ b*d.d1 z):=by
 let R:BiPoly L:=C (C x)+X
 let H:=h.comp R
 let F:=f.comp R
 let t:=y-φ (C x)
 let v:=z-φ (C x)
 let u:=z-y
 let B:=h.eval (C x)
 have h0:H=C a*X^4+C b*X^2+C B:=by
  unfold H R B
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
    show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have val (w:E):V(w-φ (C x)) H=V(w) h:=by
  unfold H R
  simp only[coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X,add_sub_cancel]
 have hv:V(y) h=φ a*t^4+φ b*t^2+φ B:=by
  rw[←val,h0];simp only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,t]
 have hZ:V(z) h=φ a*v^4+φ b*v^2+φ B:=by
  rw[←val,h0];simp only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,v]
 have f1:F.coeff 1=B.derivative:=by change F.coeff 1=(H.coeff 0).derivative at fe;rw[h0] at fe;simpa [coeff_C_mul,coeff_X_pow,coeff_C] using fe
 have f3:F.coeff 3=b.derivative:=by change F.coeff 3=(H.coeff 2).derivative at fe3;rw[h0] at fe3;simpa [coeff_C_mul,coeff_X_pow,coeff_C] using fe3
 have fh:F.natDegree≤5:=by
  unfold F;rw[natDegree_comp]
  exact (Nat.mul_le_mul fd (show R.natDegree≤1 from (natDegree_add_le _ _).trans (by simp))).trans le_rfl
 have evalf (w:E) (t':E) (eq:t'=w-φ (C x)):
   V(w) f=φ (F.coeff 0)+φ (F.coeff 1)*t'+φ (F.coeff 2)*t'^2+φ (F.coeff 3)*t'^3+
     φ (F.coeff 4)*t'^4+φ (F.coeff 5)*t'^5:=by
  have e:V(t') F=V(w) f:=by
   unfold F R
   simp only[eq,coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X,add_sub_cancel]
  rw[←e,coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<6 by omega)]
  simp[Finset.sum_range_succ]
 have der:high (m₀-1) (φ (F.coeff 1)+φ (F.coeff 3)*t^2+φ (F.coeff 5)*t^4):=by
  have m:=high.diff1 N hh
  rw[hv,map_add,map_add,d.m1,d.m1,show (4:ℕ)=2*2 from rfl,pow_mul,d.sq1,d.sq1,mul_zero,mul_zero,
    zero_add,zero_add,N.map1,N.map1,N.map1,hasseDeriv_one,←pow_mul] at m
  have f5:F.coeff 5=a.derivative:=by
   change F.coeff 5=(H.coeff 4).derivative at fe5
   rw[h0] at fe5
   simpa [coeff_C_mul,coeff_X_pow,coeff_C] using fe5
  rw[f1,f3,f5]
  refine uAhG m ?_
  ring
 have zr:high 0 (d.d1 z):=by
  apply high.reg1 N
  simpa only [sub_add_cancel] using (hz.down (by decide:0≤1)).add (high.basic (C x))
 have ded:high (k*2+1) (V(y) h * (d.d1 z-d.d1 y)):=by
  rw[←map_sub]
  exact (hh.mul (high.diff1 N hd)).down (by omega)
 have term:high (k*2+1) (u*(φ (F.coeff 1)+φ (F.coeff 3)*t^2+φ (F.coeff 5)*t^4)):=by
  exact (hd.mul der).down (by omega)
 rw[evalf z v rfl,hZ] at sz
 rw[evalf y t rfl,hv] at sy
 rw[hv] at ded
 exact uDiZ (φ a) (φ b) (φ B) (φ (F.coeff 0)) (φ (F.coeff 1)) (φ (F.coeff 2))
   (φ (F.coeff 3)) (φ (F.coeff 4)) (φ (F.coeff 5)) t u v (d.d1 y) (d.d1 z)
   kp (by unfold v t u;ring) hz hd neq (high.basic _) (high.basic _) (high.basic _) (high.basic _) zr ded term sy sz

private theorem uAtU {y z:E} (src:h=C a*X^4+C b*X^2+C c):
 V(z) h-V(y) h=φ a*(z-y)^4+φ b*(z-y)^2:=by
 rw[src]
 simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]
 rw[sub_eq_add_neg z,CharTwo.neg_eq,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 linear_combination (CharTwo.add_self_eq_zero (φ c))
private theorem uA98 {y:E} (src:h=C a*X^4+C b*X^2+C c)
 (small:¬(X∣b∧X^3∣h.eval (C x)))
 (hy:high 1 (y-φ (C x))) (hh:high 3 (V(y) h)):b.eval 0≠0:=by
 intro eq
 have bb:X∣b:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eq]
 apply small
 refine ⟨bb,?_⟩
 apply unpoly
 have hb:=hpoly (show X^1∣b by simpa only [pow_one] using bb)
 have lift:high 3 (V(y) h-V(φ (C x)) h):=by
  rw[uAtU src]
  have ht:=high.mul (high.basic a) (high.pow hy 4)
  have bt:=high.mul hb (high.pow hy 2)
  exact high.add (ht.down (by decide:3≤0+1*4)) bt
 have cc:=high.sub hh lift
 rw[sub_sub_cancel,coe_eval₂RingHom,eval₂_at_apply] at cc
 exact cc
private theorem uDdS {y z:E} (src:h=C a*X^4+C b*X^2+C c)
 (bn:b.eval 0≠0) (hy:high 3 (V(y) h)) (hz:high 3 (V(z) h))
 (low:high 1 (z-y)):high 2 (z-y):=by
 by_contra neq
 have m:=high.sub hz hy
 rw[uAtU src] at m
 have ht:=high.mul (high.basic a) (high.pow low 4)
 have c:=high.sub m (ht.down (by decide:3≤0+1*4))
 rw[add_sub_cancel_left,mul_comm] at c
 have k:=uBOZ low neq (t:=1) c
 have t:=unpoly k
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at t
 exact bn t
include N in
private theorem bump71 {y:E} (hy:high 1 y) (dy:high 1 (d.d1 y)):high 2 y:=by
 obtain ⟨u,hu,eq⟩:=hy.split
 rw[pow_one] at eq
 rw[eq,d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,one_mul] at dy
 have A:=high.mul (high.axis (K:=L) 1) (high.reg1 N hu)
 rw[pow_one,Nat.add_zero] at A
 have B:=high.sub dy A
 rw[add_sub_cancel_left] at B
 have V:=high.mul (high.axis (K:=L) 1) B
 rw[pow_one,←eq] at V
 exact V

include N in
theorem uDa2 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  {m:I→ℕ}
  (actual:∀k,p k=1→∀n:ℕ,n≤m k→high n (V(y k) h))
  (tall:∃i,p i=1∧high 3 (V(y i) h)):
  ∃one:Bool,Fan72 one P Q p m:=by
 obtain ⟨G,gd,⟨k,gg⟩,ge⟩:=uAeN src cc small fe fd hd
 have gn:G≠0:=fun z=>gg (by rw[z,coeff_zero];exact dvd_zero _)
 obtain ⟨j,T,fac,tn⟩:=primitiveFactor gn
 have td:T.natDegree≤5:=by rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<3:=by
  by_contra! bad
  apply gg
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1→(Q i).eval 0≠0∧P i=C x*Q i+X*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun u=>False.elim (ip u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain ⟨R,eq⟩:=dv
  exact ⟨R,fun _=>⟨qn,by rw[←eq];ring⟩⟩
 choose R de using dec
 have deg:(T.map (evalRingHom 0)).natDegree≤3:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
  apply (mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[←coeff_C_mul,←fac,←pow_succ]
  -- All high powers of the slope carry at least three factors of X.
  exact dvd_trans (pow_dvd_pow X (show j+1≤3 by omega)) (ge.1 i hi)
 have root (i:I) (ip:p i=1):
   (R i).eval 0/(Q i).eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  apply uAE8 tn td fac jl qn ve
  rw[ge.2.2 v _ yv]
  exact uAeM N src cc yv hv (slo i)
 obtain ⟨i,ip,he⟩:=tall
 have der:(derivative (T.map (evalRingHom 0))).eval ((R i).eval 0/(Q i).eval 0)=0:=by
  rw[derivative_map]
  by_cases nz:T.derivative.map (evalRingHom 0)=0
  ·rw[nz,eval_zero]
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  have jt:T.derivative.natDegree≤5:=(natDegree_derivative_le T).trans (by omega)
  have je:G.derivative=C (X^j)*T.derivative:=by
   rw[fac,derivative_mul,derivative_C,zero_mul,zero_add]
  have hg:high 3 (V(v) G.derivative):=by
   rw[ge.2.1]
   exact uAtC src cc fe yv hv he
  exact (mem_roots nz).mp (Multiset.mem_toFinset.mp (uAE8 nz jt je jl qn ve hg))
 let β:=(R i).eval 0/(Q i).eval 0
 let slope (k:I):L:=(R k).eval 0/(Q k).eval 0
 have eqs(k l:I)(kp:p k=1)(lp:p l=1):
   slope k=slope l ↔ X^2∣P k*Q l-Q k*P l:=by
  obtain ⟨kn,ke⟩:=de k kp
  obtain ⟨ln,le⟩:=de l lp
  rw [uDLM x x ke le 1]
  exact uCDA kn ln
 by_cases first:∀k,p k=1→slope k=β
 ·refine ⟨true,?_⟩
  change uwB P Q p
  intro k l kp lp
  exact (eqs k l kp lp).mp ((first k kp).trans (first l lp).symm)
 push Not at first
 obtain ⟨j₀,jp,neq⟩:=first
 have size:=(uAs0 tn deg _ (root i ip) der)
 let sh (k:I):Bool:=decide (slope k=β)
 have two (k l:I) (kp:p k=1) (lp:p l=1):
     sh k=sh l ↔ X^2∣P k*Q l-Q k*P l:=
   (uCep _ size (root i ip) _ (root k kp) _ (root l lp)).trans (eqs k l kp lp)
 have hx (k:I)(kp:p k=1):high 1 (y k-φ (C x)):=by
  apply high.cancel (de k kp).1
  rw[mul_sub,ye,(de k kp).2,map_add,map_mul,map_mul,mul_comm _ (φ (C x)),add_sub_cancel_left]
  have b:=high.mul (high.axis (K:=L) 1) (high.basic (R k))
  rwa[pow_one,Nat.add_zero] at b
 have bn:=uA98 src small (hx i ip) he
 have cross (k l:I)(kp:p k=1)(lp:p l=1)(n:ℕ):high n (y k-y l) ↔ X^n∣P k*Q l-Q k*P l:=
  uAcn (ye k) (ye l) (de k kp).1 (de l lp).1

 have hitβ:sh i=true:=decide_eq_true (by rfl)
 have other:sh j₀=false:=decide_eq_false neq
 refine ⟨false,sh,fun k l kp lp=>(two k l kp lp).mp,?_,?_⟩
 ·intro k kp kf
  have si:sh k≠true:=by simp[kf]
  by_contra! hi
  have h3:=actual k kp 3 hi
  have lo:high 1 (y k-y i):=by simpa only [sub_sub_sub_cancel_right] using high.sub (hx k kp) (hx i ip)
  exact si (((two k i kp ip).mpr ((cross k i kp ip 2).mp (uDdS src bn he h3 lo))).trans hitβ)

 intro k l kp lp ks ls
 have nj:¬high 2 (y j₀-y k):=by
  intro hj
  have q:=(two j₀ k jp kp).mpr ((cross j₀ k jp kp 2).mp hj)
  simp[other,ks] at q
 have lj:high 1 (y j₀-y k):=by
  simpa only [sub_sub_sub_cancel_right] using high.sub (hx j₀ jp) (hx k kp)
 have rise(n:ℕ) (le:n≤m k-1):high n (y l-y k):=by
  induction n with
  | zero=>
   have b:high 2 (y l-y k):=(cross l k lp kp 2).mpr ((two l k lp kp).mp (ls.trans ks.symm))
   exact b.down (by decide)
  | succ n ih=>
   by_cases ne:n+1≤2
   ·exact ((cross l k lp kp 2).mpr ((two l k lp kp).mp (ls.trans ks.symm))).down ne
   have hk:=ih (by omega)
   by_contra nk
   have hh:=actual k kp (m k) le_rfl
   have q:=uBNw N (by omega:1≤n) (by omega:n+2≤m k) src fe fe3 fe5 fd (hx k kp) (hx l lp) hh (slo k) (slo l) hk nk
   have u:=uBNw N (by decide:1≤1) (by omega:1+2≤m k) src fe fe3 fe5 fd (hx k kp) (hx j₀ jp) hh (slo k) (slo j₀) lj nj
   have diff:high 1 (φ b*(d.d1 (y j₀-y l))):=by
    refine uAhG (high.sub q u) ?_
    rw[map_sub];ring
   have ll:high 1 (y j₀-y l):=by
    simpa only [sub_sub_sub_cancel_right] using high.sub (hx j₀ jp) (hx l lp)
   have w:=bump71 N ll (high.cancel bn diff)
   apply nj
   simpa only [sub_add_sub_cancel] using high.add w (hk.down (by omega:2≤n))
 have g:=(cross l k lp kp (m k-1)).mp (rise _ le_rfl)
 rw[show P k*Q l-Q k*P l=-(P l*Q k-Q l*P k) by ring]
 exact dvd_neg.mpr g
include N in
theorem uCeh {I:Type} [Fintype I] [Infinite L] {B:L[X][X]} {P Q:I→ L[X]} {m p:I→ℕ} {y:I→ E}
  (r:Repair h B 13 P Q m p 2 0 0 0)
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (tall:∃i,p i=1∧high 3 (V(y i) h))
 (taller:∀i,p i=1→∀n:ℕ,n≤m i→high n (V(y i) h))
 {r₀:L[X]} (rn:r₀.eval 0≠0)
 (recov:∀i,V(y i) B=φ r₀*(V(y i) h^3*d.d2 (y i)))
 (z:ℝ)
 (reward:ℝ) (paid:reward=0∨reward=1∧h.map (evalRingHom 0)≠0∧(h.coeff 4).eval 0=0∧
   (B.coeff 13).eval 0=0∧∀i,(Q i).eval 0≠0):
 6*z*∑i,(m i:ℝ)+6*z*(159/100)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW m p 0 0) i j+reward≤2415/100:=by
 have marked (i:I) (ip:p i=1):0<m i:=by
  have hit':(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with t|t
   ·exact right_ne_zero_of_mul (hit' ▸ t)
   exact t
  rw[r.eq]
  apply (rootMultiplicity_pos (r.fn i)).mpr
  change (form h 4 (P i) (Q i)).eval 0=0
  have v:X∣h.eval (C x):=(dvd_pow_self _ (by decide:2≠0)).trans cc
  rw[X_dvd_iff,coeff_zero_eq_eval_zero] at v
  rw[←coe_evalRingHom,form_map,coe_evalRingHom,form_eval _ _ _ _ qn (natDegree_map_le.trans hd),
    hit',mul_div_cancel_right₀ _ qn]
  have eq:(h.map (evalRingHom 0)).eval x=0:=by simpa [src] using v
  rw[eq,mul_zero]
 obtain ⟨one,sh⟩:=uDa2 N src cc small fe fe3 fe5 fd hd pq ye slo hit taller tall
 refine uvw r sh ?_ marked z reward paid
 intro eq
 subst one
 by_cases sm:∃i,p i=1∧m i≤3
 ·exact .inl sm
 have ht(i:I)(ip:p i=1):(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
 have qn(i:I)(ip:p i=1):(Q i).eval 0≠0:=by
  rcases pq i with t|t
  ·exact right_ne_zero_of_mul ((ht i ip) ▸ t)
  exact t
 obtain ⟨i,ip,he⟩:=tall
 have hx:high 1 (y i-φ (C x)):=by
  apply high.cancel (qn i ip)
  rw[mul_sub,ye,←map_mul,←map_sub]
  apply hpoly
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,ht i ip,mul_comm x,sub_self]
 have bn:=uA98 src small hx he
 exact .inr (jets74 N src bn rn qn ye ht (m:=m)
  (fun j jp=>by have h:¬m j≤3:=fun h=>sm ⟨j,jp,h⟩;omega)
  (fun j jp=>taller j jp _ le_rfl) i ip sh recov)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
