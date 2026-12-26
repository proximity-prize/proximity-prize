import ProximityPrize.SubmissionBinaryLower.TDich60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma derivative_X_sub_C_pow_four_mul (x:F) (k:ℕ) (u:F[X]) :
  ((X-C x) ^ (4*k)*u).derivative=(X-C x) ^ (4*k)*u.derivative:=by
 rw[derivative_mul,derivative_pow]
 have h4:((4*k:ℕ):F[X])=0:=by
  rw[CharP.cast_eq_zero_iff F[X] 2]
  exact ⟨2*k,by ring⟩
 rw[map_natCast,h4,zero_mul,zero_mul,zero_mul,zero_add]
private lemma hasseDeriv_two_X_sub_C_pow_four_mul (x:F) (k:ℕ) (u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ (4*k)*u)=(X-C x) ^ (4*k)*hasseDeriv 2 u:=by
 have h4:(X-C x) ^ (4*k)=((X-C x) ^ k) ^ (2 ^ 2):=by
  rw[← pow_mul]; congr 1; ring
 rw[hasseDeriv_mul]
 have hanti:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[hanti]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply]
 have hz1:hasseDeriv 1 ((X-C x) ^ (4*k))=0:=by
  rw[h4]; exact hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) _
 have hz2:hasseDeriv 2 ((X-C x) ^ (4*k))=0:=by
  rw[h4]; exact hasseDeriv_pow_two_pow_of_not_dvd 2 2 (by decide) _
 rw[hz1,hz2,zero_mul,zero_mul,add_zero,add_zero]
omit [CharP F 2] in
private lemma hasseDeriv_two_X_sub_C (x:F):hasseDeriv 2 (X-C x:F[X])=0:=by
 apply hasseDeriv_eq_zero_of_lt_natDegree
 rw[natDegree_X_sub_C]
 decide
omit [CharP F 2] in
private lemma hasseDeriv_two_X_sub_C_mul (x:F) (u:F[X]) :
  hasseDeriv 2 ((X-C x)*u)=u.derivative+(X-C x)*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have hanti:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[hanti]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,
  hasseDeriv_two_X_sub_C,zero_mul,zero_add,add_comm]
private lemma hasseDeriv_two_X_sub_C_sq (x:F):hasseDeriv 2 ((X-C x:F[X]) ^ 2)=1:=by
 have h:=hasseDeriv_sq_even 1 (X-C x:F[X])
 simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using h
private lemma hasseDeriv_two_X_sub_C_sq_mul (x:F) (u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ 2*u)=u+(X-C x) ^ 2*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have hanti:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[hanti]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,hasseDeriv_two_X_sub_C_sq,one_mul]
 have hd:((X-C x:F[X]) ^ 2).derivative=0:=by
  rw[derivative_pow,derivative_X_sub_C,mul_one,map_natCast]
  have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
  rw[h2,zero_mul]
 rw[hd,zero_mul,zero_add,add_comm]
private lemma hasseDeriv_two_X_sub_C_cube_mul (x:F) (u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ 3*u) =
   (X-C x)*u+(X-C x) ^ 2*u.derivative+(X-C x) ^ 3*hasseDeriv 2 u:=by
 have h3:(X-C x) ^ 3*u=(X-C x) ^ 2*((X-C x)*u):=by ring
 rw[h3,hasseDeriv_two_X_sub_C_sq_mul,hasseDeriv_two_X_sub_C_mul]
 ring
omit [CharP F 2] in
private lemma abs_sub_of_coprime (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (cop:IsCoprime P Q) :
  P.rootMultiplicity x=0∨Q.rootMultiplicity x=0:=by
 by_contra h
 push Not at h
 have hP:X-C x∣P:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff Pn]; omega
 have hQ:X-C x∣Q:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff Qn]; omega
 exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
omit [CharP F 2] in
private lemma abs_b_eq_add (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (cop:IsCoprime P Q) :
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
   (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=by
 rcases abs_sub_of_coprime x Pn Qn cop with h | h
 ·rw[h]; simp
 ·rw[h]; simp
private theorem cube_num70 (x:F) (J E P Q:F[X]) :
    (X-C x)^5 ∣ hasseRNum J E ((X-C x)^3*P) Q := by
 let t:F[X]:=X-C x
 have dp:(t^3*P).derivative=t^2*(P+t*P.derivative):=by
  have dx:t.derivative=1:=derivative_X_sub_C _
  have dz:(t^2).derivative=0:=by
   rw[pow_two, derivative_mul,dx,one_mul,mul_one,CharTwo.add_self_eq_zero]
  rw[pow_succ,mul_assoc,derivative_mul,dz,zero_mul,zero_add,derivative_mul,dx,one_mul]
 have hp:=hasseDeriv_two_X_sub_C_cube_mul x P
 have wp:hasseW (t^3*P) Q=t^2*(P*Q+t*(P*Q).derivative):=by
  rw[hasseW,mul_assoc]
  exact (show (t^3*(P*Q)).derivative=t^2*(P*Q+t*(P*Q).derivative) by
   rw[←mul_assoc,derivative_mul,dp,derivative_mul];ring)
 have tp:hasseT (t^3*P) Q=t*(P*Q+t*(P.derivative*Q+t*hasseT P Q)):=by
  change hasseDeriv 2 (t^3*P)=t*P+t^2*P.derivative+t^3*hasseDeriv 2 P at hp
  rw[hasseT,hp,hasseT];ring
 let L:=P*Q
 let U:=P.derivative*Q+t*hasseT P Q
 let V:=(P*Q).derivative
 let R:=J.derivative*P+J*P.derivative
 change t^5 ∣ hasseRNum J E (t^3*P) Q
 rw[hasseRNum,wp,tp,dp]
 refine ⟨hasseD 1 J E*(U*J*P+V*J*P+(L+t*V)*R)+hasseD 2 J E*(L+t*V)*J*P,?_⟩
 dsimp only[U,L,V,R]
 linear_combination t^4*hasseD 1 J E*J*P^2*Q*CharTwo.two_eq_zero (R:=F[X])

theorem hasse_h_mod_three70 (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:hasseR J E P Q≠0)
  (hJ:J.rootMultiplicity x=0)
  (h3:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))%4=3) :
  -1≤ord x (hasseR J E P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have hnum_ne:hasseRNum J E P Q≠0:=(hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
 have hord:ord x (hasseR J E P Q) =
   ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[← map_mul,ord_fraction x hnum_ne (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast; ring
 rw[hord,abs_b_eq_add x Pn Qn cop]
 let t:F[X]:=X-C x
 rcases abs_sub_of_coprime x Pn Qn cop with hp|hq
 ·let k:=Q.rootMultiplicity x/4
  have eq:Q.rootMultiplicity x=4*k+1:=by unfold k;omega
  obtain ⟨V,hV⟩:t^(4*k)∣Q:=(pow_dvd_pow _ (show 4*k≤Q.rootMultiplicity x by omega)).trans (pow_rootMultiplicity_dvd Q x)
  have b:t^(4*k)∣hasseRNum J E P Q:=by
   refine ⟨hasseRNum J E P V,?_⟩
   have dw:hasseW P Q=t^(4*k)*hasseW P V:=by
    rw[hasseW,hV,mul_left_comm];exact derivative_X_sub_C_pow_four_mul x k (P*V)
   have dt:hasseT P Q=t^(4*k)*hasseT P V:=by
    have h:hasseDeriv 2 (t^(4*k)*V)=t^(4*k)*hasseDeriv 2 V:=hasseDeriv_two_X_sub_C_pow_four_mul x k V
    rw[hasseT,hV,h,hasseT];ring
   rw[hasseRNum,dw,dt,hasseRNum];ring
  have hh:=(le_rootMultiplicity_iff hnum_ne).mpr b
  omega
 ·let k:=P.rootMultiplicity x/4
  have eq:P.rootMultiplicity x=4*k+3:=by unfold k;omega
  obtain ⟨U,hU⟩:t^(4*k+3)∣P:=by rw[←eq];exact pow_rootMultiplicity_dvd P x
  let V:=t^3*U
  have pe:P=t^(4*k)*V:=by rw[hU,pow_add,mul_assoc]
  have b:t^(4*k+4*k+5)∣hasseRNum J E P Q:=by
   have dw:hasseW P Q=t^(4*k)*hasseW V Q:=by
    rw[hasseW,pe,mul_assoc];exact derivative_X_sub_C_pow_four_mul x k (V*Q)
   have dt:hasseT P Q=t^(4*k)*hasseT V Q:=by
    have h:hasseDeriv 2 (t^(4*k)*V)=t^(4*k)*hasseDeriv 2 V:=hasseDeriv_two_X_sub_C_pow_four_mul x k V
    rw[hasseT,pe,h,hasseT];ring
   have d:P.derivative=t^(4*k)*V.derivative:=by rw[pe];exact derivative_X_sub_C_pow_four_mul x k V
   rw[pow_add,pow_add]
   apply dvd_trans (mul_dvd_mul (dvd_refl _) (show t^5∣hasseRNum J E V Q from cube_num70 x J E U Q))
   apply dvd_of_eq
   rw[hasseRNum,hasseRNum,dw,dt,d,pe]
   ring
  have hh:=(le_rootMultiplicity_iff hnum_ne).mpr b
  omega
end CharTwoHasse
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
