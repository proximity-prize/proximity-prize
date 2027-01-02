import ProximityPrize.SubmissionBinaryLower.FlexFan60
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV NQ Ew
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
lemma fq3
  (n:h=C a*X^4+C b*X^2+C c)
  (q:X^2∣h.eval (C x)) (small:¬(X∣b/\X^3∣h.eval (C x)))
  (s:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (r:f.natDegree<=5) (t:h.natDegree<=4):
  ∃G:BiPoly L,G.natDegree<=5/\(∃k,¬X^3∣G.coeff k) /\
    (∀i:ℕ,3< i->X^3∣G.coeff i)/\
    G=(f.comp (C (C x)+X)).comp (C X*X)+X*(h.comp (C (C x)+X)).comp (C X*X)/\∀v y:E,y=φ (C x)+φ X*v->V(v) G=V(y) f+v*V(y) h:=by
 let R:=C (C x)+(X:BiPoly L)
 let F:=f.comp R
 let H:=h.comp R
 have p:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H R
  rw[n,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have j(g:BiPoly L):(afW (g.comp R)).natDegree<=g.natDegree:=by
  change ((g.comp R).comp (C X*X)).natDegree<=_
  have small:R.natDegree<=1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one,natDegree_comp]
  exact(Nat.mul_le_mul_left _ small).trans_eq (mul_one _)
 refine⟨afW F+X*afW H,(natDegree_add_le _ _).trans (max_le ((j f).trans r)
   (natDegree_mul_le.trans ?_)),?_,?_,rfl,?_⟩
 ·rw[natDegree_X];have w:(afW H).natDegree<=4:=(j h).trans t
  omega
 ·by_cases o:X∣b
  ·refine⟨1,?_⟩
   have l:H.coeff 0=h.eval (C x):=by rw[p];simp[coeff_C_mul,coeff_X_pow,coeff_C]
   have m:F.coeff 1=(H.coeff 0).derivative:=s
   rw[coeff_add,show (1:ℕ)=0+1 from rfl,coeff_X_mul,aUF,aUF,m,l,
    pow_zero,pow_one,one_mul]
   intro z
   apply small
   refine⟨o,?_⟩
   rw[X_pow_dvd_iff]
   intro k u
   have a:=X_pow_dvd_iff.mp z k u
   interval_cases k
   ·simpa using a
   ·exact X_pow_dvd_iff.mp q _ (by decide)
   ·simpa [coeff_X_mul,coeff_derivative,CharTwo.add_self_eq_zero] using a
  refine⟨3,?_⟩
  have l:H.coeff 2=b:=by rw[p];simp[coeff_C_mul,coeff_X_pow,coeff_C]
  rw[coeff_add,show (3:ℕ)=2+1 from rfl,coeff_X_mul,aUF,aUF,l]
  intro z
  have d:=(dvd_add_right (dvd_mul_right _ _)).mp z
  rw[pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at d
  exact o d
 ·intro i A
  obtain⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  rw[coeff_add,coeff_X_mul,aUF,aUF]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 intro v y e
 change eval₂ φ v (F.comp (C X*X)+X*H.comp (C X*X))=_
 unfold F H R
 simp only[eval₂_comp,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,<-e,coe_eval₂RingHom]
lemma dhK {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (l:T.map (evalRingHom 0)≠0) (c:T.natDegree<=5)
  (h:G=C (X^j)*T) (k:j<3) (b:Q.eval 0≠0)
  (m:φ Q*v=φ R) (g:high 3 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have e:X^3∣X^j*form T 5 R Q:=by
  apply a1F
  have f:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw[map_mul,aUW T 5 c (by intro z;apply b;rw[z,eval_zero]) m,h,map_mul]
   rw[show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw[f]
  have a:=((high.basic Q).pow 5).mul g
  simpa only[zero_mul,mul_zero,zero_add] using a
 have w:X^j*X∣X^j*form T 5 R Q:=by
  rw[<-pow_succ];exact(pow_dvd_pow _ k).trans e
 have d:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,<-coe_evalRingHom,aGb,coe_evalRingHom,
    a5s _ _ _ _ b (natDegree_map_le.trans c)] at d
 exact Multiset.mem_toFinset.mpr ((mem_roots l).mpr ((mul_eq_zero.mp d).resolve_left (pow_ne_zero _ b)))
include N in
lemma fq2 {v y:E}
  (g:h=C a*X^4+C b*X^2+C c) (w:X^2∣h.eval (C x))
  (u:y=φ (C x)+φ X*v) (s:high 0 v) (m:V(y) f=V(y) h*d.d1 y):
  high 3 (V(y) f+v*V(y) h):=by
 have p:high 1 (φ X):=by simpa only[pow_one] using (high.auu (K:=L) 1)
 have B:high 2 (V(y) h):=by
  have q:=high.mul p s
  rw[Nat.add_zero,<-show y-φ (C x)=φ X*v by rw[u,add_sub_cancel_left]] at q
  apply high.byK (P:=C x) (k:=1) _ q
  have A:Oi (h.comp (C (C x)+X)) 2:=by
   rw[g,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
    show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
   intro i j D
   have G:j<=1:=by omega
   interval_cases j<;>simp[coeff_C_mul,coeff_X_pow,coeff_C]
   have e:=X_pow_dvd_iff.mp w i (by omega)
   simpa [g,coeff_zero_eq_eval_zero] using e
   have o (n:ℕ):((C (C x):BiPoly L)^n).coeff 1=0:=by rw[<-map_pow,coeff_C];rfl
   rw[o,o];simp
  have r:=upL _ _ A
  change C (X:L[X])^2∣(h.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at r
  rw[order,aQ0,pow_one]
  exact r
 have z:d.d1 y=φ X*d.d1 v+v:=by
  rw[u,map_add,d.m1,N.map1,N.map1,hasseDeriv_one,derivative_C,derivative_X,map_zero,map_one,one_mul,zero_add]
 rw[m,z,mul_add,add_assoc,mul_comm v,CharTwo.add_self_eq_zero,add_zero]
 have l:high 0 (d.d1 v):=(usU N s).1
 have t:=high.mul B (high.mul p l)
 norm_num only[Nat.add_zero,show (2:ℕ)+1=3 from rfl] at t
 exact t
lemma hHn {L:Type} [Field L] {p:L[X]} (b:p≠0)
  (deg:p.natDegree<=3) (v:L) (h:v∈p.roots.toFinset) (f:p.derivative.eval v=0):
  p.roots.toFinset.card<=2:=by
 have l:IsRoot p v:=(mem_roots b).mp (Multiset.mem_toFinset.mp h)
 obtain⟨q,a⟩:=dvd_iff_isRoot.mpr l
 have g:q≠0:=by intro e;apply b;rw[a,e,mul_zero]
 have k:q.eval v=0:=by
  rw[a,derivative_mul,derivative_sub,derivative_X,derivative_C] at f
  simpa using f
 have c:p.roots.toFinset⊆q.roots.toFinset:=by
  intro z m
  have d:=((mem_roots b).mp (Multiset.mem_toFinset.mp m))
  change p.eval z=0 at d
  rw[a,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at d
  exact Multiset.mem_toFinset.mpr ((mem_roots g).mpr (d.elim (fun t=>t.symm ▸ k) id))
 have j:q.natDegree<=2:=by
  rw[a,natDegree_mul (X_sub_C_ne_zero _) g,natDegree_X_sub_C] at deg
  omega
 exact(Finset.card_le_card c).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans j))
lemma hIt {v y:E}
 (d:h=C a*X^4+C b*X^2+C c) (m:X^2∣h.eval (C x))
 (s:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (l:y=φ (C x)+φ X*v) (A:high 0 v)
 (w:high 3 (V(y) h)):
 high 3 (V(v) (derivative ((f.comp (C (C x)+X)).comp (C X*X)+
    X*(h.comp (C (C x)+X)).comp (C X*X)))):=by
 have e:high 1 (φ X):=by simpa only[pow_one] using (high.auu (K:=L) 1)
 have B:h.derivative=0:=by
  rw[d,derivative_add,derivative_add,derivative_mul,derivative_mul,derivative_C,derivative_C,
    derivative_C,show (4:ℕ)=2*2 from rfl,pow_mul]
  have o(p:BiPoly L):derivative (p^2)=0:=by rw[pow_two,derivative_mul,mul_comm p,CharTwo.add_self_eq_zero]
  simp only[o,mul_zero,zero_mul,add_zero]
 have t:high 2 (V(y) f.derivative):=by
  have g:=high.mul e A
  rw[Nat.add_zero,<-show y-φ (C x)=φ X*v by rw[l,add_sub_cancel_left]] at g
  apply high.byK (P:=C x) (k:=1) _ g
  have u:Oi (f.derivative.comp (C (C x)+X)) 2:=by
   have n:(h.comp (C (C x)+X)).coeff 0=h.eval (C x):=by
    rw[coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero]
   have q:derivative (f.comp (C (C x)+X))=f.derivative.comp (C (C x)+X):=by
    rw[derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul]
   rw[<-q]
   intro i j D
   rcases show j=0\/j=1 by omega with rfl|rfl
   ·rw[coeff_derivative,show (0:ℕ)+1=1 by decide,s,n]
    norm_num
    rw[coeff_derivative]
    rcases show i=0\/i=1 by omega with rfl|rfl
    ·rw[X_pow_dvd_iff.mp m 1 (by decide),zero_mul]
    ·norm_num;right;rw[<- one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
   ·rw[coeff_derivative]
    norm_num;right;rw[<- one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
  have r:=upL _ _ u
  change C (X:L[X])^2∣(f.derivative.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at r
  rw[order,aQ0,pow_one]
  exact r
 have z:high 3 (φ X*V(y) f.derivative+V(y) h):=(e.mul t).add w
 simpa only[derivative_add,derivative_mul,derivative_comp,derivative_C,derivative_X,B,
   zero_mul,one_mul,zero_add,add_zero,mul_zero,zero_comp,comp_zero,coe_eval₂RingHom,
   eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_one,mul_one,eval₂_comp,l] using z
include N in
lemma mE0 {I:Type} {P Q:I-> L[X]} {p:I->ℕ} {y:I-> E}
  (w:h=C a*X^4+C b*X^2+C c) (K:X^2∣h.eval (C x))
  (t:¬(X∣b/\X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree<=5) (hd:h.natDegree<=4)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (wa:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (W:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (D:∃i,p i=1/\high 3 (V(y i) h)):
  aHz P Q p 2:=by
 obtain⟨G,gd,⟨k,gg⟩,U⟩:=fq3 w K t fe fd hd
 have gn:G≠0:=fun z=>gg (by rw[z,coeff_zero];exact dvd_zero _)
 obtain⟨j,T,g,tn⟩:=aSB gn
 have td:T.natDegree<=5:=by rw[g,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<3:=by
  by_contra! J
  apply gg
  rw[g,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ J) _
 have M (i:I):∃R:L[X],p i=1->(Q i).eval 0≠0/\P i=C x*Q i+X*R:=by
  by_cases q:p i=1
  case neg=>exact⟨0,fun u=>False.elim (q u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[W,ne] at q
  have r:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain⟨R,eq⟩:=dv
  exact⟨R,fun _=>⟨r,by rw[<-eq];ring⟩⟩
 choose R de using M
 have O:(T.map (evalRingHom 0)).natDegree<=3:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero,<-X_dvd_iff]
  apply(mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[<-coeff_C_mul,<-g,<-pow_succ]
  exact dvd_trans (pow_dvd_pow X (show j+1<=3 by omega)) (U.1 i hi)
 have s (i:I) (q:p i=1):
   (R i).eval 0/(Q i).eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
  obtain⟨r,e⟩:=de i q
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply r;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have A:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have F:high 0 v:=aGk r (by rw[A];exact high.basic _)
  have H:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,<-A]
   ring
  apply dhK tn td g jl r A
  rw[U.2.2 v _ H]
  exact fq2 N w K H F (wa i)
 obtain⟨i,q,he⟩:=D
 have S:(derivative (T.map (evalRingHom 0))).eval ((R i).eval 0/(Q i).eval 0)=0:=by
  rw[derivative_map]
  by_cases nz:T.derivative.map (evalRingHom 0)=0
  ·rw[nz,eval_zero]
  obtain⟨r,e⟩:=de i q
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply r;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have A:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have F:high 0 v:=aGk r (by rw[A];exact high.basic _)
  have H:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,<-A]
   ring
  have jt:T.derivative.natDegree<=5:=(natDegree_derivative_le T).trans (by omega)
  have je:G.derivative=C (X^j)*T.derivative:=by
   rw[g,derivative_mul,derivative_C,zero_mul,zero_add]
  have hg:high 3 (V(v) G.derivative):=by
   rw[U.2.1]
   exact hIt w K fe H F he
  exact(mem_roots nz).mp (Multiset.mem_toFinset.mp (dhK nz jt je jl r A hg))
 refine⟨(T.map (evalRingHom 0)).roots.toFinset,hHn tn O _ (s i q) S,
   fun i=>(R i).eval 0/(Q i).eval 0,s,?_⟩
 intro i l q lp B
 obtain⟨n,e⟩:=de i q
 obtain⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact(div_eq_div_iff n m).mp B
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
include N in
lemma mEZ {I:Type} {P Q:I-> L[X]} {p:I->ℕ} {y:I-> E}
  (w:h=C a*X^4+C b*X^2+C c) (M:X^2∣h.eval (C x))
  (q:¬(X∣b/\X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree<=5) (hd:h.natDegree<=4)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (J:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (H:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0):
  aHz P Q p 3:=by
 obtain⟨G,O,⟨k,U⟩,S⟩:=fq3 w M q fe fd hd
 have gn:G≠0:=fun z=>U (by rw[z,coeff_zero];exact dvd_zero _)
 obtain⟨j,T,g,tn⟩:=aSB gn
 have td:T.natDegree<=5:=by rw[g,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at O;exact O
 have jl:j<3:=by
  by_contra! A
  apply U
  rw[g,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ A) _
 have B (i:I):∃R:L[X],p i=1->(Q i).eval 0≠0/\P i=C x*Q i+X*R:=by
  by_cases r:p i=1
  case neg=>exact⟨0,fun u=>False.elim (r u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[H,ne] at r
  have s:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have F:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain⟨R,eq⟩:=F
  exact⟨R,fun _=>⟨s,by rw[<-eq];ring⟩⟩
 choose R de using B
 have D:(T.map (evalRingHom 0)).natDegree<=3:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero,<-X_dvd_iff]
  apply(mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[<-coeff_C_mul,<-g,<-pow_succ]
  exact dvd_trans (pow_dvd_pow X (show j+1<=3 by omega)) (S.1 i hi)
 refine⟨(T.map (evalRingHom 0)).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans D),fun i=>(R i).eval 0/(Q i).eval 0,?_,?_⟩
 ·intro i r
  obtain⟨s,e⟩:=de i r
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply s;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have K:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=aGk s (by rw[K];exact high.basic _)
  have W:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,<-K]
   ring
  apply dhK tn td g jl s K
  rw[S.2.2 v _ W]
  exact fq2 N w M W hv (J i)
 intro i l r lp t
 obtain⟨n,e⟩:=de i r
 obtain⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact(div_eq_div_iff n m).mp t
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
section
def uiI (e:ℕ):ℝ:=if e=13 then 106/5 else if e=14 then 135/2 else 70
def unT (e:ℕ):ℝ:=if e=13 then 337/20 else if e=14 then 135/2 else 69
lemma l1F {e g:ℕ} {S D R T H U:ℝ}
 (A:0<g) (J:13<=e) (K:e<=15) (v:0<=R) (n:0<=H) (d:H<=R) (L:0<=T)
 (I:U<=T) (x:0<=D) (q:3*R+2*(g:ℝ)*T<=e)
 {W ρ F:ℝ} (o:H<=W) (B:U<=ρ) (j:0<=F)
 (f:(W=1/\ρ=1)\/(W=2/\ρ=3/4))
 (bd:∀l:ℝ,S<=3*(ue3 e)^2*ρ+6*ue3 e*H+uhc e*g-
     (2*(g:ℝ)+D)*R+6*l*(R-UT e+ue3 e*U)+3*l^2*T):
 S<=unT e+F:=by
 have u:0<=(g:ℝ):=by positivity
 have h:=mul_nonneg x v
 have w:=mul_le_mul_of_nonneg_left I u
 have t:=mul_le_mul_of_nonneg_left B u
 have s:=mul_le_mul_of_nonneg_left d u
 have b:=mul_le_mul_of_nonneg_left q u
 have m:(1:ℝ)<=g:=by exact_mod_cast A
 by_cases p:6<=g
 ·have z:(6:ℝ)<=g:=by exact_mod_cast p
  have G:ρ<=1:=by rcases f with ⟨_,rfl⟩|⟨_,rfl⟩<;>norm_num
  have r:=bd (2/3*g)
  have C:=mul_nonneg u v
  interval_cases e
  all_goals norm_num[unT,uhc,UT,ue3] at r q b ⊢;linarith only[z,r,G,C,v,w,q,d,h,b,j]
 have k:(g:ℝ)<=5:=by exact_mod_cast (by omega:g<=5)
 have c:=mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr o)
 have a:=mul_nonneg (sub_nonneg.mpr m) n
 rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·interval_cases e
  ·have r:=bd (887/1000*g)
   norm_num[unT,uhc,UT,ue3] at r b ⊢
   linarith only[m,k,h,s,b,r,d,n,o,t,c,a,j]
  ·have r:=bd (847/1000*g)
   norm_num[unT,uhc,UT,ue3] at r b ⊢
   linarith only[m,k,h,s,b,r,d,n,o,t,c,a,j]
  ·have r:=bd (97/125*g)
   norm_num[unT,uhc,UT,ue3] at r b ⊢
   linarith only[m,k,h,s,b,r,d,n,o,t,c,a,j]
 ·interval_cases e
  ·have r:=bd (23/25*g)
   norm_num[unT,uhc,UT,ue3] at r b ⊢
   linarith only[m,k,h,s,b,r,d,n,o,t,c,a,j]
  ·have r:=bd (259/250*g)
   norm_num[unT,uhc,UT,ue3] at r b ⊢
   linarith only[m,k,h,s,b,r,d,n,o,t,c,a,j]
  ·have r:=bd (233/250*g)
   norm_num[unT,uhc,UT,ue3] at r b ⊢
   linarith only[m,k,h,s,b,r,d,n,o,t,c,a,j]
