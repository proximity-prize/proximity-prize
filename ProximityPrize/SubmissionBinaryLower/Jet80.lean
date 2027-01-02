import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
set_option Elab.async false
set_option linter.all false
section UnitRowShape68
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
open ul7 umc BCHKSSubstitutionVanish uht
namespace Graph
variable {ι:Type}{q d:ℕ}(g:Graph K q d)
local notation (priority:=high) "X" => Polynomial.X
def brt:K[X][X]:=g.A.map C + C (X^q)*g.B.map C
lemma nud:g.brt.derivative=0:=by
 simp only[brt,derivative_add,derivative_C_mul,derivative_map,g.da,g.db,Polynomial.map_zero,mul_zero,add_zero]
private lemma nvU (D k:ℕ) (c:k<=D):
  ∑j∈Finset.range (D+1),(g.bEK D j k).map C*g.brt^j=(g.B.map C)^D*C X^(q*k):=by
 have a:Finset.range (k+1) ⊆ Finset.range (D+1):=Finset.range_mono (by omega)
 rw[<-Finset.sum_subset a (fun j _ b=> by
  simp only[Finset.mem_range,not_lt] at b
  simp[bEK,Nat.choose_eq_zero_of_lt (by omega:k< j)])]
 have H:g.brt+g.A.map C=C X^q*g.B.map C:=by
  unfold brt
  rw[add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add,map_pow]
 calc
  _=(g.brt+g.A.map C)^k*(g.B.map C)^(D-k):=by
   rw[add_pow,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro j _
   simp only[bEK,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_natCast]
   ring
  _=_:=by
   rw[H,mul_pow,<-pow_mul,mul_assoc,<-pow_add,Nat.add_sub_of_le c,mul_comm]
lemma nwC {R:Type} [AddCommMonoid R] (n q:ℕ) (f:ℕ-> R):
  ∑i∈Finset.range (q*n),f i =
   ∑k∈Finset.range n,∑u∈Finset.range q,f (q*k+u):=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,ih]
private lemma nwc (P:K[X][X]):Bivariate.swap (Bivariate.swap P)=P:=by
 ext i j
 rw[dx5,dx5]
lemma m6k (D:ℕ) (P:K[X][X]) (b:∀i,(P.coeff i).natDegree<=q*D):
  (g.B.map C)^D*P =
   ∑j∈Finset.range (D+1),(∑u∈Finset.range q,(g.LS D j u P).map C*C X^u)*g.brt^j:=by
 have d:0< q:=by rcases g.hq with h|h<;>omega
 have c:(Bivariate.swap P).natDegree< q*(D+1):=by
  rw[Nat.mul_succ]
  exact(fy9 P _ b).trans_lt (by omega)
 have h:=congrArg Bivariate.swap ((Bivariate.swap P).as_sum_range_C_mul_X_pow' c)
 rw[nwc] at h
 simp only[map_sum,map_mul,map_pow,Bivariate.swap_C,Bivariate.swap_Y] at h
 conv_lhs=> rw[h,nwC (D+1) q]
 simp only[Finset.mul_sum,pow_add,LS,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,
  Polynomial.map_sum,Polynomial.map_mul]
 conv_rhs=>
  arg 2
  ext j
  rw[Finset.sum_comm]
 conv_rhs=> rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro k a
 replace a:=Finset.mem_range.mp a
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro u _
 calc
  _=((Bivariate.swap P).coeff (q*k+u)).map C*C X^u*
    (∑j∈Finset.range (D+1),(g.bEK D j k).map C*g.brt^j):=by
   rw[g.nvU D k (by omega)]
   ring
  _=_:=by
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro j _
   ring
def a9e (x:K) (P:K[X][X]):=P.eval (C x)
lemma nXh (x:K) (P:K[X]):a9e x (P.map C)=C (P.eval x):=by
 rw[a9e,eval_map,eval₂_at_apply]
def cql (f:ℕ->K[X]) (x:K) (q:ℕ):K[X]:=
 ∑u∈Finset.range q,C ((f u).eval x)*X^u
lemma nac (D:ℕ) (P:K[X][X]) (a:∀i,(P.coeff i).natDegree<=q*D) (x:K):
 C (g.B.eval x)^D*a9e x P =
  ∑j∈Finset.range (D+1),cql (fun u=>g.LS D j u P) x q*(a9e x g.brt)^j:=by
 have h:=congrArg (a9e x) (g.m6k D P a)
 simp only[a9e,eval_mul,eval_pow,eval_finsetSum,eval_C,eval_map,eval₂_at_apply] at h
 exact h
lemma bHK (D:ℕ) (P:K[X][X]) (a:∀i,(P.coeff i).natDegree<=q*D) (x:K):
 C (g.B.eval x)^D*a9e x P.derivative =
  ∑j∈Finset.range (D+1),cql (fun u=>(g.LS D j u P).derivative) x q*(a9e x g.brt)^j:=by
 have h:=congrArg (fun p=>a9e x (derivative p)) (g.m6k D P a)
 simp only[derivative_mul,derivative_sum,derivative_map,derivative_pow,derivative_C,g.nud,g.db,
   Polynomial.map_zero,mul_zero,zero_mul,zero_add,add_zero] at h
 simp only[a9e,eval_mul,eval_pow,eval_finsetSum,eval_C,eval_map,eval₂_at_apply] at h
 exact h
lemma nzb (r:K[X]) (d:r.natDegree=q) (m:0<q) (x:K) (f:ℕ->K[X])
 (a:r∣cql f x q):∀u<q,(f u).eval x=0:=by
 have b:cql f x q=0:=by
  by_contra k
  have h:(cql f x q).natDegree<q:=by
   suffices (cql f x q).natDegree<=q-1 by omega
   unfold cql
   apply natDegree_sum_le_of_forall_le
   intro j e
   have l:=Finset.mem_range.mp e
   exact(natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
  exact(d.ge.trans (natDegree_le_of_dvd a k)).not_gt h
 intro u g
 have c:=congrArg (fun p:K[X]=>p.coeff u) b
 simpa [cql,udi,coeff_C_mul_X_pow,Finset.mem_range,g] using c
lemma m6T (r:K[X]) (c:r.natDegree=q) (s:0<q) (x:K) (f:ℕ->ℕ->K[X])
 (D n:ℕ) (v:n<=D+1)
 (d:r^n∣∑j∈Finset.range (D+1),cql (f j) x q*r^j):
 ∀j<n,∀u<q,(f j u).eval x=0:=by
 have t:r≠0:=by intro h;rw[h,natDegree_zero] at c;omega
 intro j
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  intro l
  apply nzb r c s
  have h:r^(j+1)∣∑i∈Finset.range (D+1),cql (f i) x q*r^i:=
   (pow_dvd_pow _ l).trans d
  have a:j∈Finset.range (D+1):=Finset.mem_range.mpr (by omega)
  rw[<-Finset.add_sum_erase _ _ a] at h
  have b:r^(j+1)∣∑i∈(Finset.range (D+1)).erase j,cql (f i) x q*r^i:=by
   apply Finset.dvd_sum
   intro i k
   have p:=(Finset.mem_erase.mp k).1
   rcases lt_or_gt_of_ne p with o|g
   ·have z:cql (f i) x q=0:=by
     apply Finset.sum_eq_zero
     intro u m
     rw[ih i o (by omega) u (Finset.mem_range.mp m),map_zero,zero_mul]
    rw[z,zero_mul];exact dvd_zero _
   exact dvd_mul_of_dvd_right (pow_dvd_pow _ g) _
  have e:=(dvd_add_left b).mp h
  rw[pow_succ,mul_comm (cql _ _ _)] at e
  exact(mul_dvd_mul_iff_left (pow_ne_zero _ t)).mp e
def dtw (A B:K[X]) (J:ℕ) (Q:BiPoly (Polynomial K)):BiPoly (Polynomial K):=
 ∑k∈Finset.range (J+1),C (uqF A B J k Q)*X^k
lemma fIj (A B:K[X]) (J:ℕ) (Q:BiPoly (Polynomial K)) (k:ℕ):
 (dtw A B J Q).coeff k=uqF A B J k Q:=by
 by_cases h:k<J+1
 ·simp[dtw,udi,coeff_C_mul_X_pow,Finset.mem_range,h]
 simp only[dtw,udi,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,if_neg h]
 symm
 simp only[uqF,LinearMap.coe_mk,AddHom.coe_mk]
 apply Finset.sum_eq_zero
 intro i a
 simp[u3R,Nat.choose_eq_zero_of_lt (by have:=Finset.mem_range.mp a;omega:i<k)]
lemma ntQ (A B:K[X]) (J:ℕ) (Q:BiPoly (Polynomial K)) (e:Q.natDegree<=J):
 (dtw A B J Q).comp (C (A.map C)*X-C (B.map C))=Q*C (A.map C)^J:=by
 let a:K[X][X][X]:=C (A.map C)
 let b:K[X][X][X]:=C (B.map C)
 have h:=Q.as_sum_range_C_mul_X_pow' (by omega:Q.natDegree<J+1)
 conv_rhs=> rw[h,Finset.sum_mul]
 unfold dtw
 rw[sum_comp]
 simp only[sum_comp,Polynomial.mul_comp,C_comp,X_pow_comp,uqF,LinearMap.coe_mk,AddHom.coe_mk,map_sum,Finset.sum_mul,map_mul]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i c
 replace c:=Finset.mem_range.mp c
 rw[<-Finset.sum_range_add_sum_Ico _ (show i+1<=J+1 by omega)]
 rw[Finset.sum_eq_zero (s:=Finset.Ico (i+1) (J+1)) (by
   intro k d
   have h:i<k:=(Finset.mem_Ico.mp d).1
   simp[u3R,Nat.choose_eq_zero_of_lt h]),add_zero]
 calc
  _=C (Q.coeff i)*a^(J-i)*((a*X-b)+b)^i:=by
   erw[add_pow (a*X-b) b i,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro k _
   simp only[u3R,a,b,Polynomial.map_natCast,Polynomial.map_mul,Polynomial.map_pow,map_mul,map_pow,map_natCast]
   ring
  _=_:=by
   change _=C (Q.coeff i)*X^i*a^J
   erw[sub_add_cancel,mul_pow a X i,show a^J=a^(J-i)*a^i by rw[<-pow_add,Nat.sub_add_cancel (by omega)]]
   ring
lemma nwm {R:Type} [CommRing R] (V p:BiPoly R):
 KN (V.comp p)=(KN V).comp p+V.derivative.comp p*KN p:=by
 have a (c:R[X]):KN (C c)=C c.derivative:=by
  ext n
  rw[coeff_dXBi,coeff_C,coeff_C]
  split <;>simp
 have b:KN (X:BiPoly R)=0:=by ext n;rw[coeff_dXBi,coeff_X];split<;>simp
 induction V using Polynomial.induction_on with
 | C c=>simp only[C_comp,a,derivative_C,zero_comp,zero_mul,add_zero]
 | add f g hf hg=>
  rw[add_comp,aEX,hf,hg,aEX,derivative_add,add_comp,add_comp];ring
 | monomial n c ih=>
  rw[pow_succ,<-mul_assoc,mul_comp,X_comp,ar0,ih,ar0 _ X,b,
   derivative_mul (g:=X),derivative_X]
  simp only[zero_mul,mul_zero,add_zero,mul_one,add_comp,mul_comp,X_comp]
  ring
lemma ntY {R:Type} [CommRing R] (f h Q V:BiPoly R) (a b:R[X]) (J:ℕ)
 (c:V.comp (C a*X-C b)=Q*C a^J) (g:h*KN Q+f*Q.derivative=0):
 let p:=C a*X-C b
 ∃D E:BiPoly R,h*C a^J*(KN V).comp p=V.comp p*D+V.derivative.comp p*E:=by
 intro p
 refine⟨h*KN (C a^J),-(h*C a^J*KN p+f*C a*C a^J),?_⟩
 have d:=congrArg KN c
 rw[nwm,ar0] at d
 have e:=congrArg derivative c
 rw[derivative_comp,derivative_sub,derivative_C_mul,derivative_X,derivative_C,
  mul_one,sub_zero,derivative_mul,derivative_pow,derivative_C,mul_zero,mul_zero,add_zero] at e
 unfold p
 rw[c]
 linear_combination h*C a^J*d + f*C a^J*e + (C a^J)^2*g
lemma nyZ {R:Type} [CommRing R] [IsDomain R] {p:R} (e:Prime p)
 (m n:ℕ) (a b:R) (d:p^(m+n)∣a*b):p^m∣a\/p^n∣b:=by
 induction m generalizing a b n with
 | zero=>exact .inl (by simp)
 | succ m ih=>
  induction n generalizing b with
  | zero=>exact .inr (by simp)
  | succ n ig=>
   have h:=e.dvd_or_dvd ((dvd_pow_self _ (by omega:m+1+(n+1)≠0)).trans d)
   rcases h with ⟨c,rfl⟩|⟨c,rfl⟩
   ·rw[<-Nat.add_right_comm,pow_succ',mul_assoc] at d
    rcases ih (n+1) c b ((mul_dvd_mul_iff_left e.ne_zero).mp d) with k|k
    ·exact .inl (by rw[pow_succ'];exact mul_dvd_mul_left _ k)
    exact .inr k
   rw[<-Nat.add_assoc,pow_succ',mul_left_comm a] at d
   rcases ig c ((mul_dvd_mul_iff_left e.ne_zero).mp d) with k|k
   ·exact .inl k
   exact .inr (by rw[pow_succ'];exact mul_dvd_mul_left _ k)
lemma nv2 (a b:K[X]) (c:a≠0):
 (C a*X+C b).natDegree=1/\(C a*X+C b).leadingCoeff=a:=by
 have t:(C a*X+C b).natDegree=1:=by
  rw[natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul c,natDegree_X]
  rw[natDegree_C_mul c,natDegree_X,natDegree_C];decide
 refine⟨t,?_⟩
 rw[leadingCoeff,t,coeff_add,coeff_C_mul,coeff_X,coeff_C]
 simp
lemma iy4 [Finite K] (x:K) (a:g.B.eval x≠0):
 let r:=a9e x g.brt
 r.natDegree=q /\ ∃p:K[X][X],Prime p/\Associated (C r) (p^q):=by
 intro r
 have d:r=C (g.B.eval x)*X^q+C (g.A.eval x):=by
  simp only[r,a9e,brt,eval_add,eval_mul,eval_map,eval₂_at_apply,eval_C];ring
 have b:0<q:=by rcases g.hq with h|h<;>omega
 constructor
 ·rw[d,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul a,natDegree_X_pow]
  rw[natDegree_C_mul a,natDegree_X_pow,natDegree_C];exact b
 obtain⟨y,f⟩:∃y:K,y^q=g.A.eval x/g.B.eval x:=by
  rcases g.hq with h|h
  ·subst q;simp
  subst q
  exact Finite.surjective_of_injective (frobenius_inj K 2) _
 have e:r=(X-C y)^q*C (g.B.eval x):=by
  rw[d,CharTwo.sub_eq_add]
  have c:(X+C y)^q=X^q+C (y^q):=by
   rcases g.hq with h|h
   ·subst q;simp
   subst q;rw[add_sq,show (2:K[X])=0 from CharTwo.two_eq_zero,zero_mul,zero_mul,add_zero,map_pow]
  rw[c,f,add_mul,<-map_mul,div_mul_cancel₀ _ a,mul_comm _ (C (g.B.eval x))]
 refine⟨C (X-C y),prime_C_iff.mpr (prime_X_sub_C y),?_⟩
 rw[e,map_mul,map_pow]
 exact associated_mul_unit_left _ _ (((isUnit_iff_ne_zero.mpr a).map (C:K→+*K[X])).map C)
lemma nvC (r:K[X]) (V:K[X][X]) (i:ℕ):
 (V.comp (C r*X)).coeff i=V.coeff i*r^i:=by
 induction V using Polynomial.induction_on' with
 | add p q hp hq=>rw[add_comp,coeff_add,coeff_add,hp,hq,add_mul]
 | monomial n a=>
  rw[<-C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,mul_pow,<-mul_assoc,
   <-map_pow,<-map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split <;>simp_all
def cqo (x:K) (T:K[X][X]):BiPoly (Polynomial K)→+*K[X][X]:=
 (compRingHom T).comp (mapRingHom (evalRingHom (C x)))
lemma m5Y (x:K) (r:K[X]) (V:BiPoly (Polynomial K)) (i:ℕ):
 (cqo x (C r*X) V).coeff i=a9e x (V.coeff i)*r^i:=by
 change ((V.map (evalRingHom (C x))).comp (C r*X)).coeff i=_
 rw[nvC,coeff_map];rfl
lemma nv1 (x:K) (r a b:K[X]) (h:BiPoly (Polynomial K))
 (m:h.natDegree<=4) (j:¬r∣a9e x (h.coeff 4)) (k:r≠0) (f:IsUnit a):
 ¬C r^5∣cqo x (C (a*r)*X+C b) h:=by
 let P:=h.map (evalRingHom (C x))
 have c:P.coeff 4=a9e x (h.coeff 4):=by unfold P;rw[coeff_map];rfl
 have d:P.natDegree=4:=by
  refine le_antisymm (natDegree_map_le.trans m) (le_of_not_gt ?_)
  intro e
  apply j
  rw[<-c,coeff_eq_zero_of_natDegree_lt e]
  exact dvd_zero _
 have l:=nv2 (a*r) b (mul_ne_zero f.ne_zero k)
 intro g
 rw[<-map_pow] at g
 have v:=(C_dvd_iff_dvd_coeff _ _).mp g (P.natDegree*(C (a*r)*X+C b).natDegree)
 change r^5∣(P.comp _).coeff _ at v
 rw[coeff_comp_degree_mul_degree (by omega:(C (a*r)*X+C b).natDegree≠0),
  leadingCoeff,d,c,l.2,mul_pow,pow_succ,mul_comm (r^4),<-mul_assoc] at v
 exact j ((f.pow 4).dvd_mul_right.mp ((mul_dvd_mul_iff_right (pow_ne_zero 4 k)).mp v))
lemma nQ3 (x:K) (r:K[X]) (c:r≠0) (V:BiPoly (Polynomial K)) (n:ℕ)
 (b:C r^(n+1)∣cqo x (C r*X) V):
 C r^n∣cqo x (C r*X) V.derivative:=by
 obtain⟨W,a⟩:=b
 change (V.map (evalRingHom (C x))).comp (C r*X)=_ at a
 have h:=congrArg derivative a
 rw[derivative_comp,derivative_C_mul,derivative_X,mul_one,derivative_map,
  derivative_mul,derivative_pow,derivative_C,mul_zero,zero_mul,zero_add,pow_succ',mul_assoc] at h
 exact⟨W.derivative,mul_left_cancel₀ (C_ne_zero.mpr c) h⟩
lemma iPV (x:K) (A B r:K[X]) (a:A.eval x≠0)
 (V:BiPoly (Polynomial K)):
 cqo x (C (C (A.eval x)⁻¹*r)*X+C (C (A.eval x)⁻¹*C (B.eval x)))
  (V.comp (C (A.map C)*X-C (B.map C)))=cqo x (C r*X) V:=by
 simp only[cqo,RingHom.comp_apply,coe_compRingHom,coe_mapRingHom,map_comp,comp_assoc,
  Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,coe_evalRingHom,eval_map,
  eval₂_at_apply,sub_comp,mul_comp,C_comp,X_comp]
 rw[mul_add,<-mul_assoc,<-map_mul,<-mul_assoc,<-map_mul,mul_inv_cancel₀ a,map_one,one_mul,<-map_mul,<-mul_assoc,<-map_mul,mul_inv_cancel₀ a,map_one,one_mul,add_sub_cancel_right]
lemma nwb [Finite K] (x:K) (A B:K[X]) (d:A.eval x≠0) (s:g.B.eval x≠0)
 (J n:ℕ) (V Q h f:BiPoly (Polynomial K))
 (H:h.natDegree<=4) (I:¬a9e x g.brt∣a9e x (h.coeff 4))
 (v:V.comp (C (A.map C)*X-C (B.map C))=Q*C (A.map C)^J)
 (y:h*KN Q+f*Q.derivative=0)
 (l:C (a9e x g.brt)^(n+6)∣cqo x (C (a9e x g.brt)*X) V):
 C (a9e x g.brt)^n∣cqo x (C (a9e x g.brt)*X) (KN V):=by
 let r:=a9e x g.brt
 have L:0<q:=by rcases g.hq with h|h<;>omega
 obtain⟨m,p,G,b⟩:=g.iy4 x s
 have o:r≠0:=by intro e;change r.natDegree=q at m;rw[e,natDegree_zero] at m;omega
 obtain⟨D,E,z⟩:=ntY f h Q V (A.map C) (B.map C) J v y
 let ψ:=cqo x (C (C (A.eval x)⁻¹*r)*X+C (C (A.eval x)⁻¹*C (B.eval x)))
 have w:ψ (C (A.map C))=C (C (A.eval x)):=by
  simp only[ψ,cqo,RingHom.comp_apply,coe_compRingHom,coe_mapRingHom,Polynomial.map_C,
   coe_evalRingHom,eval_map,eval₂_at_apply,C_comp]
 have u:IsUnit (ψ (C (A.map C))):=w.symm ▸ (((isUnit_iff_ne_zero.mpr d).map (C:K→+*K[X])).map C)
 have t:=congrArg ψ z
 rw[map_mul,map_mul,map_pow,map_add,map_mul,map_mul,iPV x A B r d,
  iPV x A B r d,iPV x A B r d] at t
 have k:C r^(n+5)∣ψ h*cqo x (C r*X) (KN V):=by
  apply(u.pow J).dvd_mul_right.mp
  rw[mul_right_comm,t]
  exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega:n+5<=n+6)).trans l) _)
    (dvd_mul_of_dvd_left (nQ3 x r o V (n+5) l) _)
 have c:¬C r^5∣ψ h:=nv1 x r _ _ h H I o ((isUnit_iff_ne_zero.mpr (inv_ne_zero d)).map C)
 have a:=((b.pow_pow (n:=(n+5))).dvd_iff_dvd_left.mp k)
 rw[<-pow_mul,mul_add,add_comm] at a
 rcases nyZ G _ _ _ _ a with j|j
 ·rw[pow_mul] at j
  exact(c ((b.pow_pow (n:=5)).dvd_iff_dvd_left.mpr j)).elim
 rw[pow_mul] at j
 exact(b.pow_pow (n:=n)).dvd_iff_dvd_left.mpr j
lemma nvB [Fintype K] (H:K[X][X]) (A:K[X]) (y:A≠0)
 (w:A.natDegree<=780000) (m:H.natDegree<=6000000) (o:∀i,(H.coeff i).natDegree<=q*1811)
 (G:∀z∈g.S,IsCoprime (g.r z) (H.map (evalRingHom z)))
 (ld:36<=d) (U:d<=11650) (T:7000000000<=g.S.card) (v:1000000000000000<=Fintype.card K)
 (n:ℕ) (V:n<=21500000000+215070000*d):
 ∃E:Finset K,E.card=n /\ ∀x∈E,g.B.eval x≠0/\A.eval x≠0 /\ ¬a9e x g.brt∣a9e x H:=by
 have Q:0<q:=by rcases g.hq with h|h<;>omega
 obtain⟨z,zt⟩:=Finset.card_pos.mp (show 0<g.S.card by omega)
 have p:¬IsUnit (g.r z):=by
  intro u
  have l:=natDegree_eq_zero_of_isUnit u
  have r:(g.r z).natDegree=d:=g.rd z zt
  omega
 have D:g.B≠0:=by
  intro b
  have c:IsCoprime (g.r z) g.B:=g.pr z zt
  rw[b,isCoprime_zero_right] at c
  exact p c
 obtain⟨u,N,M⟩:∃u<q,g.LS 1811 0 u H≠0:=by
  by_contra! h
  have a:d+2*(6000000+1811*d)<g.S.card*d:=by
   have:=Nat.mul_le_mul_right d T
   omega
  have k:=g.dtk 1811 0 6000000 H o m a (by decide)
   (fun _ _=>by simp) h z zt
  rw[pow_one] at k
  exact p ((G z zt).isUnit_of_dvd' dvd_rfl k)
 let L:=g.B*A*g.LS 1811 0 u H
 have P:L≠0:=mul_ne_zero (mul_ne_zero D y) M
 have ld:L.natDegree+n<=Fintype.card K:=by
  have h:L.natDegree<=d+780000+(6000000+1811*d):=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add g.bd w))
    (g.cqg 1811 0 u 6000000 H m))
  omega
 let S:=L.roots.toFinset
 have a:S.card<=L.natDegree:=(Multiset.toFinset_card_le _).trans (card_roots' _)
 have f:n<=(Finset.univ\S).card:=by
  have e:=Finset.card_le_card_sdiff_add_card (s:=Finset.univ) (t:=S)
  rw[Finset.card_univ] at e
  omega
 obtain⟨E,R,J⟩:=Finset.exists_subset_card_eq f
 refine⟨E,J,?_⟩
 intro x O
 have on:L.eval x≠0:=fun e=>(Finset.mem_sdiff.mp (R O)).2 (Multiset.mem_toFinset.mpr ((mem_roots P).mpr e))
 unfold L at on
 rw[eval_mul,eval_mul] at on
 have B:=left_ne_zero_of_mul (left_ne_zero_of_mul on)
 refine⟨B,right_ne_zero_of_mul (left_ne_zero_of_mul on),?_⟩
 intro k
 have j:=dvd_mul_of_dvd_right k (C (g.B.eval x)^1811)
 rw[g.nac 1811 H o x] at j
 have I:=m6T _ (g.iy4 x B).1 Q x (fun j u=>g.LS 1811 j u H) 1811 1
    (by decide) (by rw[pow_one];exact j)
 exact(right_ne_zero_of_mul on) (I 0 (by decide) u N)
lemma nxd (D n:ℕ) (V:BiPoly (Polynomial K)) (x:K) (b:g.B.eval x≠0)
 (d:∀k i,((V.coeff k).coeff i).natDegree<=q*D)
 (h:∀k j,k+j<n->∀u<q,(g.LS D j u (V.coeff k)).eval x=0):
 C (a9e x g.brt)^n∣cqo x (C (a9e x g.brt)*X) V:=by
 let r:=a9e x g.brt
 rw[<-map_pow,C_dvd_iff_dvd_coeff]
 intro k
 rw[m5Y]
 have a:IsUnit (C (g.B.eval x)^D:K[X]):=((isUnit_iff_ne_zero.mpr b).map C).pow _
 apply a.dvd_mul_left.mp
 rw[<-mul_assoc,g.nac D (V.coeff k) (d k) x,Finset.sum_mul]
 apply Finset.dvd_sum
 intro j l
 by_cases f:k+j<n
 ·have e:cql (fun u=>g.LS D j u (V.coeff k)) x q=0:=by
   apply Finset.sum_eq_zero
   intro u c
   rw[h k j f u (Finset.mem_range.mp c),map_zero,zero_mul]
  rw[e,zero_mul,zero_mul];exact dvd_zero _
 rw[mul_assoc,<-pow_add]
 exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
lemma nxc [Finite K] (D n:ℕ) (V:BiPoly (Polynomial K)) (x:K) (c:g.B.eval x≠0)
 (f:∀k i,((V.coeff k).coeff i).natDegree<=q*D)
 (p:n<=D+1)
 (h:C (a9e x g.brt)^n∣cqo x (C (a9e x g.brt)*X) (KN V)):
 ∀k j,k+j<n->∀u<q,(g.LS D j u (V.coeff k)).derivative.eval x=0:=by
 let r:=a9e x g.brt
 have b:r.natDegree=q:=(g.iy4 x c).1
 have l:0<q:=by rcases g.hq with h|h<;>omega
 have m:r≠0:=by intro e;rw[e,natDegree_zero] at b;omega
 intro k j o
 rw[<-map_pow,C_dvd_iff_dvd_coeff] at h
 have e:=h k
 rw[m5Y,coeff_dXBi] at e
 have d:r^(n-k)∣a9e x (V.coeff k).derivative:=by
  apply(mul_dvd_mul_iff_right (pow_ne_zero k m)).mp
  rw[<-pow_add,Nat.sub_add_cancel (by omega)]
  exact e
 have a:=dvd_mul_of_dvd_right d (C (g.B.eval x)^D)
 rw[g.bHK D (V.coeff k) (f k) x] at a
 exact m6T r b l x _ D (n-k) (by omega) a j (by omega)
lemma nwe (P:K[X]) (E:Finset K) (e:P.natDegree<2*E.card)
 (zero:∀x∈E,P.eval x=0) (b:∀x∈E,P.derivative.eval x=0):P=0:=by
 by_contra f
 have c (x:K) (hx:x∈E):(X-C x)^2∣P:=by
  obtain⟨R,rfl⟩:=dvd_iff_isRoot.mpr (zero x hx)
  rw[sq]
  apply mul_dvd_mul (dvd_refl _)
  apply dvd_iff_isRoot.mpr
  have h:=b x hx
  simp only[derivative_mul,derivative_sub,derivative_X,derivative_C,eval_add,eval_mul,eval_sub,eval_X,
   eval_C,sub_self,mul_zero,zero_mul,zero_add,eval_zero,eval_one,sub_zero,one_mul,add_zero] at h
  exact h
 have d:(∏x∈E,(X-C x)^2)∣P:=by
  refine Finset.prod_dvd_of_coprime ?_ c
  intro x _ y _ h
  exact(isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))).pow
 have a:=natDegree_le_of_dvd d f
 rw[Finset.prod_pow,natDegree_pow,natDegree_prod _ _ (fun x _=> X_sub_C_ne_zero x)] at a
 simp only[natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at a
 omega
lemma hYk(A B:K[X])(J k W top:ℕ)(Q:BiPoly (Polynomial K))
 (b:A.natDegree<=780000)(c:B.natDegree<=1831000)(m:W<=24600000000)(jj:J<=21670)
 (d:∀i,(Q.coeff i).natDegree<=W-1048575*i)(e:∀i l,((Q.coeff i).coeff l).natDegree<=top):
 (uqF A B J k Q).natDegree<=42999999999 /\
  ∀i,((uqF A B J k Q).coeff i).natDegree<=top:=by
 change (∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C).natDegree<=_ /\
  ∀l,((∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C).coeff l).natDegree<=_
 constructor
 ·apply natDegree_sum_le_of_forall_le
  intro i a
  replace a:=Finset.mem_range.mp a
  refine natDegree_mul_le.trans ((Nat.add_le_add (d i) natDegree_map_le).trans ?_)
  unfold u3R
  refine(Nat.add_le_add_left (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (le_refl _))) _).trans ?_
  rw[natDegree_natCast,natDegree_pow,natDegree_pow]
  have g:=Nat.mul_le_mul_left (i-k) c
  have h:=Nat.mul_le_mul_left (J-i) b
  have j:1048575*i<=24600000000:=by omega
  omega
 intro l
 rw[udi]
 apply natDegree_sum_le_of_forall_le
 intro i _
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro f _
 rw[coeff_map]
 exact(natDegree_mul_C_le _ _).trans (e _ _)
def hYA (w D p n:ℕ) (E:Finset K) (a:E.card=n)
 (F:ℕ->BiPoly (Polynomial K) →ₗ[K] K[X][X]):
 BiPoly (Polynomial K) →ₗ[K] (Fin w × Fin (2*w+1) × Fin q × Fin n->K):=
 LinearMap.pi fun t:Fin w × Fin (2*w+1) × Fin q × Fin n=>
  (aeval ((Finset.equivFinOfCardEq a).symm t.2.2.2).val).toLinearMap.comp
   ((g.LS D (p+(cxq w t.1.val t.2.1.val).2) t.2.2.1.val).comp (F (cxq w t.1.val t.2.1.val).1))
lemma nxh (w D p n:ℕ) (E:Finset K) (c:E.card=n)
 (F:ℕ->BiPoly (Polynomial K) →ₗ[K] K[X][X]) (Q:BiPoly (Polynomial K))
 (test:g.hYA w D p n E c F Q=0)
 (k l u:ℕ) (m:k<(2*w)) (e:l<(2*w)-k) (f:u<q) (a:K) (d:a∈E):
 (g.LS D (p+l) u (F k Q)).eval a=0:=by
 have b: ∃x:Fin w, ∃y:Fin (2*w+1),cxq w x.val y.val=(k,l):=by
  by_cases j:k<w
  ·refine⟨⟨k,j⟩,⟨l,by omega⟩,?_⟩
   exact if_pos e
  ·refine⟨⟨(2*w-1)-k,by omega⟩,⟨(2*w)-l,by omega⟩,?_⟩
   unfold cxq
   dsimp only
   rw[if_neg (by omega),show (2*w-1)-((2*w-1)-k)=k by omega,show (2*w)-((2*w)-l)=l by omega]
 obtain⟨x,y,b⟩:=b
 have h:=congrFun test (x,y,⟨u,f⟩,Finset.equivFinOfCardEq c ⟨a,d⟩)
 simp only[hYA,LinearMap.pi_apply,LinearMap.comp_apply,Pi.zero_apply,b,Equiv.symm_apply_apply] at h
 change aeval a (g.LS D (p+l) u (F k Q))=0 at h
 rwa[coe_aeval_eq_eval] at h
abbrev hYo(q d w:ℕ):=Fin (w+3)×Fin (2*(w+3)+1)×Fin q×Fin (21500000000+215070000*d)
lemma nw0 [Fintype K] (w:ℕ)(A B:K[X])(J p W top:ℕ)(Q h f:BiPoly (Polynomial K))
 (D:A.natDegree<=780000)(G:B.natDegree<=1831000)(L:W<=24600000000)(jj:J<=21670)
 (I:∀i,(Q.coeff i).natDegree<=W-1048575*i)(M:∀i l,((Q.coeff i).coeff l).natDegree<=top)
 (tt:top<=q*430140000)(pp:p+(2*w)<=430140000)
 (ld:36<=d)(sz:7000000000<=g.S.card)
 (s:∀z∈g.S,∀i,g.r z^p∣(specialize Q z).coeff i)
 (R:h.natDegree<=4) (qd:Q.natDegree<=J) (P:h*KN Q+f*Q.derivative=0)
 (E:Finset K) (C:E.card=21500000000+215070000*d)
 (n:∀x∈E,g.B.eval x≠0/\A.eval x≠0 /\ ¬a9e x g.brt∣a9e x (h.coeff 4))
 (test:g.hYA (w+3) 430140000 p _ E C (uqF A B J) Q=0):
 ∀k<(2*w),∀z∈g.S,g.r z^(p+((2*w)-k))∣(uqF A B J k Q).map (evalRingHom z):=by
 have a:d+2*(42999999999+430140000*d)<g.S.card*d:=by
  have:=Nat.mul_le_mul_right d sz
  omega
 let V:=dtw A B J Q
 have v (k:ℕ):(V.coeff k).natDegree<=42999999999:=by
  rw[show V=dtw A B J Q from rfl,fIj]
  exact(hYk A B J k W top Q D G L jj I M).1
 have o (k i:ℕ):((V.coeff k).coeff i).natDegree<=q*430140000:=by
  rw[show V=dtw A B J Q from rfl,fIj]
  exact((hYk A B J k W top Q D G L jj I M).2 i).trans tt
 have H (k:ℕ) (z:K) (zt:z∈g.S):g.r z^p∣(V.coeff k).map (evalRingHom z):=by
  rw[show V=dtw A B J Q from rfl,fIj]
  exact eiE A B _ J k p Q z (s z zt)
 have c (x:K) (b:x∈E) (k j:ℕ) (kj:k+j<p+2*w+6) (u:ℕ) (hu:u<q):
   (g.LS 430140000 j u (V.coeff k)).eval x=0:=by
  by_cases T:j<p
  ·have e:=g.bcc 430140000 j 42999999999 (V.coeff k) (o k) (v k) a (by omega)
     (fun z h=>(pow_dvd_pow _ T).trans (H k z h)) u hu
   rw[e,eval_zero]
  rw[show V=dtw A B J Q from rfl,fIj,show j=p+(j-p) by omega]
  exact g.nxh (w+3) _ p _ E C _ Q test k (j-p) u (by omega) (by omega) hu x b
 have y (k j:ℕ) (kj:k+j<p+2*w) (u:ℕ) (hu:u<q):g.LS 430140000 j u (V.coeff k)=0:=by
  apply nwe _ E
  ·have:=g.cqg 430140000 j u 42999999999 (V.coeff k) (v k)
   have:=Nat.mul_le_mul_right d (Nat.sub_le 430140000 j)
   omega
  ·intro x b;exact c x b k j (by omega) u hu
  intro x b
  obtain⟨t,N,U⟩:=n x b
  have F:=g.nxd 430140000 (p+2*w+6) V x t o (c x b)
  have O:=g.nwb x A B N t J (p+2*w) V Q h f R U (ntQ A B J Q qd) P F
  exact g.nxc 430140000 (p+2*w) V x t o (by omega) O k j kj u hu
 intro k hk
 rw[<-fIj]
 have m (l:ℕ)(hl:l<=(2*w)-k):∀z∈g.S,g.r z^(p+l)∣(V.coeff k).map (evalRingHom z):=by
  induction l with
  | zero=>exact H k
  | succ l ih=>
   exact g.dtk 430140000 (p+l) 42999999999 (V.coeff k) (o k) (v k) a (by omega)
      (ih (by omega)) (y k (p+l) (by omega))
 exact m ((2*w)-k) le_rfl
def cQY(c:ℕ)(A:K[X])(F:ContactPoly (Polynomial K))(x:ι↪K)
  (P:K->K[X])(t:K[X])(a:ℕ)(bonus:K->ℕ):Prop:=
 ∃N H:K[X],N.natDegree<=1831000/\H.natDegree<=780000/\
 ∀z∈g.S,∃μ b e h:K[X],Nonempty (Frame (g.r z) A μ (ubu F z)) /\
  IsCoprime (g.r z) t/\(∀i,IsCoprime (Polynomial.X-C (x i)) (g.r z)) /\
  g.r z=b*e/\b∣P z-μ/\IsCoprime (g.r z) h/\((ubu F z).coeff 1).eval (P z)=b^4*h /\
  (IsCoprime b e/\IsCoprime e H/\e∣H*P z-N/\
  bonus z<=a*d+(4*a+(2*c))*e.natDegree\/bonus z<=a*d+4*a*e.natDegree)
lemma jRh[Fintype K](j:ℕ)(D s a J w W top h:ℕ)(bonus:K->ℕ)(A:K[X])(n:ℕ->ℕ)
  (x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (dt:top+q*J<=q*D)(nz:A≠0)
  (wd:∀k ≤ J,A.natDegree+(h-k)*U.card+n k<=Fintype.card K)
  (we:d+2*(A.natDegree+(W+D*d))< g.S.card*d)(hd:5*a+(2*j)<=D)
  (l:∀k ≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (fd:F.natDegree<=1)(df:contactDeriv F=0)(u:s%2=0)(al:a<=s)
  (pa:g.cQY j A F x P t a bonus)
  (hw:w=1048575)(dj:D=430140000)(wj:W<=24600000000)(jj:J<=21670)(ld:36<=d)(sz:7000000000<=g.S.card)
  (hi:d<=11650) (wb:1000000000000000<=Fintype.card K)
  (fh:(F.coeff 1).natDegree<=4) (hm:((F.coeff 1).coeff 4).natDegree<=6000000)
  (fz:∀i,(((F.coeff 1).coeff 4).coeff i).natDegree<=q*1811):
  azj (rows s a J q n ⊕ hYo q d j) F x y U g.S P t s J w W top h bonus:=by
 subst w D
 obtain⟨N,H,hn,hh,pass⟩:=pa
 obtain⟨T,law⟩:=g.gate 430140000 s a J 1048575 W top h A n x y U yd dt nz wd we (by omega) l
 let L:K[X]:=if H=0 then 1 else H
 have ln:L≠0:=by unfold L;split_ifs<;>simp_all only[ne_eq,not_false_eq_true,one_ne_zero]
 have lh:L.natDegree<=780000:=by unfold L;split_ifs;rw[natDegree_one];decide;exact hh
 have cp:∀z∈g.S,IsCoprime (g.r z) (((F.coeff 1).coeff 4).map (evalRingHom z)):=by
  intro z o
  obtain⟨_,_,_,_,⟨p⟩,_⟩:=pass z o
  have c:=p.cp
  simp only[ubu,coeff_map,coe_mapRingHom] at c
  exact c
 obtain⟨E,ec,V⟩:=g.nvB _ L ln lh hm fz cp ld hi sz wb (21500000000+215070000*d) le_rfl
 obtain⟨R,split⟩:=eCo T (g.hYA (j+3) 430140000 (5*a) _ E ec (uqF L N J))
 refine⟨R,?_⟩
 intro G gd dg Q C B zc wc wi wf z o wa
 obtain⟨base,added⟩:=split Q wf
 have m:=law F G fd gd df dg u (fun i hi=>by
  obtain⟨μ,_,_,_,p,_⟩:=pass i hi
  exact⟨μ,p⟩) Q C B zc wc wi base
 have fl:als (F.coeff 0) (F.coeff 1) Q=0:=by
  rw[C,dtP _ _ s fd gd df dg,CharTwo.natCast_eq_mod,u,Nat.cast_zero,zero_mul,zero_mul]
 have O:=g.nw0 j L N J (5*a) W top Q (F.coeff 1) (F.coeff 0) lh hn wj jj wc zc
   (by omega) hd ld sz m fh B fl E ec V added
 obtain⟨μ,b,e,h',⟨p⟩,ct,cx,br,bp,ch,eh,budget⟩:=pass z o
 have en:e≠0:=right_ne_zero_of_mul (br ▸ p.rn)
 have re:e∣g.r z:=⟨b,by rw[br,mul_comm]⟩
 rcases budget with ⟨cb,ce,wh,wg⟩|wg
 case inr=>
  refine⟨g.r z^a*e^(4*a),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ en),?_,
   ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left re).pow_left,
   fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right re).pow_right,?_⟩
  ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
   have rd:(g.r z).natDegree=d:=g.rd z o
   rwa [rd]
  ·have I:=uzM (ubu F z) (ubu G z) (P z) s (natDegree_map_le.trans fd)
    (natDegree_map_le.trans gd) wa
   rw[eh] at I
   have f:=m z o
   simp only[C,aQ8] at f
   exact(p.cone (ubu G z) s).lI a al f (P z) b e h' _ br bp ch I
 have M:IsCoprime e L/\e∣L*P z-N:=by
  unfold L
  split
  ·rename_i C
   rw[C,isCoprime_zero_right] at ce
   exact⟨isCoprime_one_right,ce.dvd⟩
  exact⟨ce,wh⟩
 have v:=fxd L N (P z) (g.r z) e J (5*a) (2*j) Q z B re M.1 M.2 (m z o)
  (fun k hk=>O k hk z o)
 refine⟨g.r z^a*e^(4*a+(2*j)),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ en),?_,
  ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left re).pow_left,
  fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right re).pow_right,?_⟩
 ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
  have rd:(g.r z).natDegree=d:=g.rd z o
  rwa [rd]
 ·have I:=uzM (ubu F z) (ubu G z) (P z) s (natDegree_map_le.trans fd)
   (natDegree_map_le.trans gd) wa
  rw[eh] at I
  rw[C,aQ8,I] at v
  have f:=m z o
  simp only[C,aQ8] at f
  exact eiD _ _ _ _ _ a s (2*j) br ch cb ((p.cone (ubu G z) s).lI a al f (P z) b e h' _ br bp ch I) v
