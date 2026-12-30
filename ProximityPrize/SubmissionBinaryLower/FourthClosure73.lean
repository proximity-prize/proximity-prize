import ProximityPrize.SubmissionBinaryLower.FourthMass73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
noncomputable section
/-For the remaining flat B5E,take even AEP derivatives of A B^15.
   The AEK B^16 is constant Dah order 8. Normalizing the second and
   mX Bkz in the local coordinate of M gives a Hankel oA
   with order at least 10 at simple domain points where A/B vanishes. -/
def U78 (A B:F[X]):=A*B^15
def j78 (i:ℕ) (U:F[X]):=hasseDeriv (2*i) U
def v78 (k U:F[X]):=j78 2 U+k*j78 1 U
def h78 (k f U:F[X]):=j78 4 U+k^2*v78 k U+k*j78 3 U+f*j78 1 U
def H78 (k U:F[X]):=j78 1 U*j78 3 U+(v78 k U)^2
def I78 (k f U:F[X]):=U*(j78 1 U*h78 k f U+v78 k U*j78 3 U)+j78 1 U*H78 k U
def L78 (k f U:F[X]):=U*(v78 k U*h78 k f U+(j78 3 U)^2)+(j78 1 U)^2*h78 k f U+(v78 k U)^3
def D78 (k f U P:F[X]):=P.derivative^4*U*H78 k U+(P*P.derivative)^2*I78 k f U+P^4*L78 k f U
theorem IlC {A B:F[X]} (flat:AFK 1 A B=0):(U78 A B).derivative=0:=by
 convert LId (B^7) flat using 2
 unfold U78
 ring
theorem CjR {U:F[X]} (hu:U.derivative=0) (i:ℕ):hasseDeriv (2*i+1) U=0:=by
 have p:=DFunLike.congr_fun (hasseDeriv_comp (R:=F) (2*i) 1) U
 change hasseDeriv (2*i) (hasseDeriv 1 U)=Nat.choose (2*i+1) (2*i) • hasseDeriv (2*i+1) U at p
 rw[Nat.choose_succ_self_right,hasseDeriv_one,hu,map_zero,add_smul,one_smul,mul_smul,two_smul,CharTwo.add_self_eq_zero,zero_add] at p
 exact p.symm
theorem Fl9 (A B:F[X]) (m i:ℕ) (lt:i<2^m):
 hasseDeriv i (A*B^(2^m))=hasseDeriv i A*B^(2^m):=by
 rw[mul_comm,hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>hasseDeriv a (B^(2^m))*hasseDeriv b A) i]
 rw[Finset.sum_range_succ']
 have z:(∑ j∈Finset.range i,hasseDeriv (j+1) (B^(2^m))*hasseDeriv (i-(j+1)) A)=0:=by
  apply Finset.sum_eq_zero
  intro j hj
  rw[unl m _ (Nat.not_dvd_of_pos_of_lt (by omega) (by have:=Finset.mem_range.mp hj;omega)),zero_mul]
 rw[z,zero_add,hasseDeriv_zero',Nat.sub_zero,mul_comm]

theorem Oyj {A B:F[X]} (flat:AFK 1 A B=0) (k f:F[X]):
 ∃ p q r t x y z w:F[X],
  B*j78 1 (U78 A B)=B^16*p+U78 A B*x∧
  B*v78 k (U78 A B)=B^16*q+U78 A B*y+j78 1 (U78 A B)*x∧
  B*j78 3 (U78 A B)=B^16*r+U78 A B*z+j78 1 (U78 A B)*y+v78 k (U78 A B)*x∧
  B*h78 k f (U78 A B)=B^16*t+U78 A B*w+j78 1 (U78 A B)*z+v78 k (U78 A B)*y+j78 3 (U78 A B)*x:=by
 have hu:=IlC flat
 have eq:U78 A B*B=A*B^(2^4):=by unfold U78;ring
 have m1:U78 A B*j78 1 B+j78 1 (U78 A B)*B=j78 1 A*B^16:=by
  have e:=congrArg (hasseDeriv 2) eq
  rw[Fl9 A B 4 2 (by decide),hasseDeriv_mul,show Finset.antidiagonal 2={(0,2),(1,1),(2,0)} by decide] at e
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
   Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
   hasseDeriv_zero',show hasseDeriv 1 (U78 A B)=0 from CjR hu 0,zero_mul,zero_add,add_zero] at e
  unfold j78
  norm_num only [Nat.reduceMul]<;>simpa only [add_assoc,Nat.reducePow] using e
 have m2:U78 A B*j78 2 B+j78 1 (U78 A B)*j78 1 B+j78 2 (U78 A B)*B=j78 2 A*B^16:=by
  have e:=congrArg (hasseDeriv 4) eq
  rw[Fl9 A B 4 4 (by decide),hasseDeriv_mul,show Finset.antidiagonal 4={(0,4),(1,3),(2,2),(3,1),(4,0)} by decide] at e
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
   Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
   hasseDeriv_zero',show hasseDeriv 1 (U78 A B)=0 from CjR hu 0,
   show hasseDeriv 3 (U78 A B)=0 from CjR hu 1,zero_mul,zero_add,add_zero] at e
  unfold j78
  norm_num only [Nat.reduceMul]<;>simpa only [add_assoc,Nat.reducePow] using e
 have m3:U78 A B*j78 3 B+j78 1 (U78 A B)*j78 2 B+j78 2 (U78 A B)*j78 1 B+j78 3 (U78 A B)*B=j78 3 A*B^16:=by
  have e:=congrArg (hasseDeriv 6) eq
  rw[Fl9 A B 4 6 (by decide),hasseDeriv_mul,show Finset.antidiagonal 6={(0,6),(1,5),(2,4),(3,3),(4,2),(5,1),(6,0)} by decide] at e
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
   Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
   hasseDeriv_zero',show hasseDeriv 1 (U78 A B)=0 from CjR hu 0,
   show hasseDeriv 3 (U78 A B)=0 from CjR hu 1,
   show hasseDeriv 5 (U78 A B)=0 from CjR hu 2,zero_mul,zero_add,add_zero] at e
  unfold j78
  norm_num only [Nat.reduceMul]<;>simpa only [add_assoc,Nat.reducePow] using e
 have m4:U78 A B*j78 4 B+j78 1 (U78 A B)*j78 3 B+j78 2 (U78 A B)*j78 2 B+j78 3 (U78 A B)*j78 1 B+j78 4 (U78 A B)*B=j78 4 A*B^16:=by
  have e:=congrArg (hasseDeriv 8) eq
  rw[Fl9 A B 4 8 (by decide),hasseDeriv_mul,show Finset.antidiagonal 8={(0,8),(1,7),(2,6),(3,5),(4,4),(5,3),(6,2),(7,1),(8,0)} by decide] at e
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
   Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
   hasseDeriv_zero',show hasseDeriv 1 (U78 A B)=0 from CjR hu 0,
   show hasseDeriv 3 (U78 A B)=0 from CjR hu 1,
   show hasseDeriv 5 (U78 A B)=0 from CjR hu 2,
   show hasseDeriv 7 (U78 A B)=0 from CjR hu 3,zero_mul,zero_add,add_zero] at e
  unfold j78
  norm_num only [Nat.reduceMul]<;>simpa only [add_assoc,Nat.reducePow] using e
 have e1:B*j78 1 (U78 A B)=j78 1 A*B^16+(U78 A B*j78 1 B):=by
  linear_combination m1 -(U78 A B*j78 1 B)*CharTwo.two_eq_zero (R:=F[X])
 have e2:B*j78 2 (U78 A B)=j78 2 A*B^16+(U78 A B*j78 2 B+j78 1 (U78 A B)*j78 1 B):=by
  linear_combination m2 -(U78 A B*j78 2 B+j78 1 (U78 A B)*j78 1 B)*CharTwo.two_eq_zero (R:=F[X])
 have e3:B*j78 3 (U78 A B)=j78 3 A*B^16+(U78 A B*j78 3 B+j78 1 (U78 A B)*j78 2 B+j78 2 (U78 A B)*j78 1 B):=by
  linear_combination m3 -(U78 A B*j78 3 B+j78 1 (U78 A B)*j78 2 B+j78 2 (U78 A B)*j78 1 B)*CharTwo.two_eq_zero (R:=F[X])
 have e4:B*j78 4 (U78 A B)=j78 4 A*B^16+(U78 A B*j78 4 B+j78 1 (U78 A B)*j78 3 B+j78 2 (U78 A B)*j78 2 B+j78 3 (U78 A B)*j78 1 B):=by
  linear_combination m4 -(U78 A B*j78 4 B+j78 1 (U78 A B)*j78 3 B+j78 2 (U78 A B)*j78 2 B+j78 3 (U78 A B)*j78 1 B)*CharTwo.two_eq_zero (R:=F[X])
 refine ⟨j78 1 A,v78 k A,j78 3 A,h78 k f A,j78 1 B,v78 k B,j78 3 B,h78 k f B,?_,?_,?_,?_⟩
 .rw[e1];ring
 .unfold v78
  rw[mul_add,mul_left_comm B k,e1,e2];ring
 .unfold v78
  rw[e3]
  grind only
 .unfold h78 v78
  simp only [mul_add,mul_left_comm B (k^2),mul_left_comm B k,mul_left_comm B f,e1,e2,e3,e4]
  grind only

theorem Itk {A B P:F[X]} (flat:AFK 1 A B=0) (k f:F[X]) (bn:B≠0)
 (dp:∃m:F[X],P.derivative=m*B^4):
 B^28∣H78 k (U78 A B)∧B^43∣D78 k f (U78 A B) P:=by
 obtain ⟨p,q,r,t,x,y,z,w,m₁,m₂,m₃,m₄⟩:=Oyj flat k f
 obtain ⟨c,dc⟩:=dp
 let u:=B*p+A*x
 let v:=B^2*q+A*B*y+u*x
 let m:=B^3*r+A*B^2*z+u*B*y+v*x
 let g:=B^4*t+A*B^3*w+u*B^2*z+v*B*y+m*x
 have eu:j78 1 (U78 A B)=B^14*u:=by
  apply mul_left_cancel₀ bn
  rw[m₁];unfold u U78;ring
 have ev:v78 k (U78 A B)=B^13*v:=by
  apply mul_left_cancel₀ bn
  rw[m₂,eu];unfold v U78;ring
 have em:j78 3 (U78 A B)=B^12*m:=by
  apply mul_left_cancel₀ bn
  rw[m₃,eu,ev];unfold m U78;ring
 have eg:h78 k f (U78 A B)=B^11*g:=by
  apply mul_left_cancel₀ bn
  rw[m₄,eu,ev,em];unfold g U78;ring
 have eH:B^2∣u*m+v^2:=by
  refine ⟨A^2*x*z+A^2*y^2+A*B*p*z+A*B*r*x+A*p*x*y+A*q*x^2+B^2*p*r+B^2*q^2+B*p^2*y+B*p*q*x,?_⟩
  unfold m v u
  grind only
 have eL:B^4∣A*(v*g+m^2)+u^2*g+v^3:=by
  refine ⟨A^3*w*y+A^3*z^2+A^2*B*q*w+A^2*B*t*y+A^2*p*w*x+A^2*p*y*z+A^2*q*y^2+A^2*r*x*y+
   A*B^2*q*t+A*B^2*r^2+A*B*p^2*w+A*B*p*q*z+A*B*p*t*x+A*B*q*r*x+A*p^2*x*z+A*p*q*x*y+A*p*r*x^2+
   A*q^2*x^2+B^2*p^2*t+B^2*q^3+B*p^3*z+B*p^2*q*y+B*p^2*r*x+B*p*q^2*x,?_⟩
  unfold g m v u
  grind only
 obtain ⟨H,dH⟩:=eH
 obtain ⟨L,dL⟩:=eL
 have hi:H78 k (U78 A B)=B^28*H:=by
  unfold H78
  rw[eu,em,ev,show (28:ℕ)=26+2 by decide,pow_add,mul_assoc (B^26),←dH];ring
 have li:L78 k f (U78 A B)=B^43*L:=by
  unfold L78
  rw[eg,ev,em,eu,show (43:ℕ)=39+4 by decide,pow_add,mul_assoc (B^39),←dL]
  unfold U78;ring
 refine ⟨⟨H,hi⟩,?_⟩
 unfold D78 I78
 rw[hi,li,eu,em,ev,eg,dc]
 refine ⟨B^16*c^4*A*H+P^2*c^2*(B^5*A*(u*g+v*m)+B^7*u*H)+P^4*L,?_⟩
 unfold U78;ring

theorem HUk {M A B P:F[X]}
 (lin:∀n,M.coeff n≠0 ->∃r:ℕ,n=2^r)
 (eq:P=A^4+M*B^4) (bb:4*B.natDegree<=P.natDegree)
 (i:ℕ) (lo:0< i) (hi:i≤4):
 4*(j78 i (U78 A B)).natDegree≤60*B.natDegree+P.natDegree:=by
 have u:(U78 A B)^(2^2)=P*B^60+M*B^(2^6):=by
  rw[eq];unfold U78
  rw[mul_pow]
  norm_num only [Nat.reducePow]
  linear_combination -(M*B^64)*CharTwo.two_eq_zero (R:=F[X])
 have m:4*(j78 i (U78 A B)).natDegree=
   (hasseDeriv (2*i*2^2) ((U78 A B)^(2^2))).natDegree:=by
  rw[uyv,natDegree_pow];rfl
 rw[m,u,map_add,Fl9 M B 6 _ (by norm_num;omega),u7Q M lin _ (by positivity)]
 apply natDegree_add_le_of_degree_le
 .have h:=natDegree_hasseDeriv_le (2*i*2^2) (P*B^60)
  have g:=natDegree_mul_le (p:=P) (q:=B^60)
  rw[natDegree_pow] at g
  omega
 .refine natDegree_mul_le.trans ?_
  rw[natDegree_C,natDegree_pow]
  norm_num;omega
theorem Omw {M A B P:F[X]}
 (lin:∀n,M.coeff n≠0 ->∃r:ℕ,n=2^r)
 (eq:P=A^4+M*B^4) (bb:4*B.natDegree<=P.natDegree)
 (pa:P.natDegree≤4*A.natDegree)
 (k f:F[X]) (kd:k.natDegree=0) (fd:f.natDegree=0):
 4*(H78 k (U78 A B)).natDegree≤120*B.natDegree+2*P.natDegree∧
 4*(D78 k f (U78 A B) P).natDegree≤4*A.natDegree+180*B.natDegree+18*P.natDegree:=by
 let m:=60*B.natDegree+P.natDegree
 let r:=4*A.natDegree+60*B.natDegree
 let U:=U78 A B
 have dr:4*U.natDegree≤r:=by
  have h:=natDegree_mul_le (p:=A) (q:=B^15)
  rw[natDegree_pow] at h;unfold U U78 r;omega
 have mr:m≤r:=by unfold m r;omega
 have ha (p q:F[X]) (c:ℕ) (h:4*p.natDegree≤c) (g:4*q.natDegree≤c):4*(p+q).natDegree≤c:=by
  have:=natDegree_add_le p q;omega
 have hm (p q:F[X]):4*(p*q).natDegree≤4*p.natDegree+4*q.natDegree:=by
  have:=natDegree_mul_le (p:=p) (q:=q);omega
 have ACX:4*(j78 1 U).natDegree≤m:=HUk lin eq bb 1 (by decide) (by decide)
 have AM1:4*(j78 2 U).natDegree≤m:=HUk lin eq bb 2 (by decide) (by decide)
 have BNz:4*(j78 3 U).natDegree≤m:=HUk lin eq bb 3 (by decide) (by decide)
 have Dru:4*(j78 4 U).natDegree≤m:=HUk lin eq bb 4 (by decide) (by decide)
 have hv:4*(v78 k U).natDegree≤m:=by
  apply ha _ _ _ AM1;refine (hm _ _).trans ?_;omega
 have hg:4*(h78 k f U).natDegree≤m:=by
  apply ha;apply ha;apply ha _ _ _ Dru
  all_goals refine (hm _ _).trans ?_;try rw[natDegree_pow]
  all_goals omega
 have hH:4*(H78 k U).natDegree≤2*m:=by
  apply ha
  .refine (hm _ _).trans ?_;omega
  .rw[natDegree_pow];omega
 have K8:4*(I78 k f U).natDegree≤r+2*m:=by
  have hh:4*(j78 1 U*h78 k f U+v78 k U*j78 3 U).natDegree≤2*m:=by
   apply ha<;>refine (hm _ _).trans ?_<;>omega
  apply ha<;>refine (hm _ _).trans ?_<;>omega
 have hl:4*(L78 k f U).natDegree≤r+2*m:=by
  have hh:4*(v78 k U*h78 k f U+(j78 3 U)^2).natDegree≤2*m:=by
   apply ha
   .refine (hm _ _).trans ?_;omega
   .rw[natDegree_pow];omega
  apply ha;apply ha
  .refine (hm _ _).trans ?_;omega
  .refine (hm _ _).trans ?_;rw[natDegree_pow];omega
  .rw[natDegree_pow];omega
 have dp:=natDegree_derivative_le P
 have dm:=hm P P.derivative
 have dh:4*(D78 k f U P).natDegree≤r+2*m+16*P.natDegree:=by
  have hu:=hm (P.derivative^4) U
  rw[natDegree_pow] at hu
  apply ha;apply ha
  all_goals refine (hm _ _).trans ?_;try rw[natDegree_pow]
  all_goals omega
 change 4*(H78 k U).natDegree≤_∧4*(D78 k f U P).natDegree≤_
 unfold r m at dh
 unfold m at hH
 omega

theorem O4n (x:F) (U:F[X]) (zero:(X-C x)∣U):
 (X-C x)^10∣U+(X-C x)*hasseDeriv 1 U+(X-C x)^2*hasseDeriv 2 U+
  (X-C x)^3*hasseDeriv 3 U+(X-C x)^4*hasseDeriv 4 U+(X-C x)^5*hasseDeriv 5 U+
  (X-C x)^6*hasseDeriv 6 U+(X-C x)^7*hasseDeriv 7 U+(X-C x)^8*hasseDeriv 8 U+
  (X-C x)^9*hasseDeriv 9 U:=by
 obtain ⟨V,rfl⟩:=zero
 refine ⟨hasseDeriv 9 V,?_⟩
 rw[ASi x 0 V,ASi x 1 V,ASi x 2 V,ASi x 3 V,ASi x 4 V,ASi x 5 V,
    ASi x 6 V,ASi x 7 V,ASi x 8 V,hasseDeriv_zero']
 generalize (X-C x)=At8
 linear_combination (At8^1*V+At8^2*hasseDeriv 1 V+At8^3*hasseDeriv 2 V+At8^4*hasseDeriv 3 V+At8^5*hasseDeriv 4 V+At8^6*hasseDeriv 5 V+At8^7*hasseDeriv 6 V+At8^8*hasseDeriv 7 V+At8^9*hasseDeriv 8 V)*CharTwo.two_eq_zero (R:=F[X])
theorem RTV (x:F) (U:F[X]) (flat:U.derivative=0) (zero:(X-C x)∣U) (k f:F[X]):
 let W:=(X-C x)^2
 let S:=W+k*W^2+f*W^4
 (X-C x)^10∣U+S*j78 1 U+S^2*v78 k U+S^3*j78 3 U+S^4*h78 k f U:=by
 have d:=O4n x U zero
 rw[show hasseDeriv 1 U=0 from CjR flat 0,show hasseDeriv 3 U=0 from CjR flat 1,
  show hasseDeriv 5 U=0 from CjR flat 2,show hasseDeriv 7 U=0 from CjR flat 3,
  show hasseDeriv 9 U=0 from CjR flat 4] at d
 simp only [mul_zero,add_zero] at d
 intro W S
 have ws:(X-C x)^10=W^5:=by unfold W;ring
 rw[ws]
 have e:W^5∣U+W*j78 1 U+W^2*j78 2 U+W^3*j78 3 U+W^4*j78 4 U:=by
  unfold j78 W
  simp only [←pow_mul,Nat.reduceMul]
  exact d
 have s2:S^2=W^2+k^2*W^4+f^2*W^8:=by unfold S;rw[CharTwo.add_sq,CharTwo.add_sq];ring
 have s3:∃c:F[X],S^3=W^3+k*W^4+W^5*c:=by
  refine ⟨f*W+k^2*(1+k*W+f*W^3)+f^2*W^3*S,?_⟩
  rw[pow_succ,s2];unfold S;ring
 have s4:∃c:F[X],S^4=W^4+W^5*c:=by
  refine ⟨k^4*W^3+f^4*W^11,?_⟩
  rw[show (4:ℕ)=2*2 by decide,pow_mul,s2,CharTwo.add_sq,CharTwo.add_sq];ring
 obtain ⟨c,hc⟩:=s3
 obtain ⟨b,hb⟩:=s4
 have ee:(U+S*j78 1 U+S^2*v78 k U+S^3*j78 3 U+S^4*h78 k f U)=
  U+W*j78 1 U+W^2*j78 2 U+W^3*j78 3 U+W^4*j78 4 U+
   W^5*(f^2*W^3*v78 k U+c*j78 3 U+b*h78 k f U):=by
  rw[s2,hc,hb];unfold S h78 v78
  clear * - U W k f c b
  generalize W=At8
  linear_combination (k*At8^2*j78 1 U+f*At8^4*j78 1 U+k^2*At8^4*(j78 2 U+k*j78 1 U)+k*At8^4*j78 3 U)*CharTwo.two_eq_zero (R:=F[X])
 rw[ee];exact dvd_add e (dvd_mul_right _ _)
theorem RTW (x:F) {M:F[X]} (lin:∀n,M.coeff n≠0 ->∃r:ℕ,n=2^r)
 (one:M.coeff 1≠0) (mz:(X-C x)∣M):
 let W:=(X-C x)^2
 let S:=W+C (M.coeff 2/M.coeff 1)^2*W^2+C (M.coeff 4/M.coeff 1)^2*W^4
 (X-C x)^10∣M^2+C (M.coeff 1)^2*S:=by
 intro W S
 obtain ⟨V,eq⟩:=mz
 have d:(X-C x)^5∣M+(X-C x)*hasseDeriv 1 M+(X-C x)^2*hasseDeriv 2 M+
   (X-C x)^3*hasseDeriv 3 M+(X-C x)^4*hasseDeriv 4 M:=by
  refine ⟨hasseDeriv 4 V,?_⟩
  rw[eq,ASi x 0 V,ASi x 1 V,ASi x 2 V,ASi x 3 V,hasseDeriv_zero']
  generalize (X-C x)=At8
  linear_combination (At8*V+At8^2*hasseDeriv 1 V+At8^3*hasseDeriv 2 V+At8^4*hasseDeriv 3 V)*CharTwo.two_eq_zero (R:=F[X])
 have nc:M.coeff 3=0:=by
  by_contra hn
  obtain ⟨r,rr⟩:=lin _ hn
  by_cases hh:2≤r
  .have:2^2≤(2:ℕ)^r:=Nat.pow_le_pow_right (by decide) hh;omega
  interval_cases r<;>contradiction
 rw[u7Q M lin 1 (by decide),u7Q M lin 2 (by decide),u7Q M lin 3 (by decide),u7Q M lin 4 (by decide),nc,map_zero,mul_zero,add_zero] at d
 have g:=pow_dvd_pow_of_dvd d 2
 have ce (n:ℕ):C (M.coeff 1)*C (M.coeff n/M.coeff 1)=C (M.coeff n):=by
  rw[← map_mul,mul_div_cancel₀ _ one]
 have a:((X-C x)^5)^2=(X-C x)^10:=by ring
 rw[a,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq] at g
 have b:M^2+C (M.coeff 1)^2*S=M^2+((X-C x)*C (M.coeff 1))^2+((X-C x)^2*C (M.coeff 2))^2+((X-C x)^4*C (M.coeff 4))^2:=by
  unfold S W
  conv_rhs=>rw[← ce 2,←ce 4]
  ring
 rw[b];exact g

theorem O0d (x:F) {M A B P:F[X]}
 (lin:∀n,M.coeff n≠0 ->∃r:ℕ,n=2^r)
 (one:M.coeff 1≠0) (mz:(X-C x)∣M) (az:(X-C x)^2∣A)
 (flat:AFK 1 A B=0) (eq:P=A^4+M*B^4):
 (X-C x)^10∣D78 (C (M.coeff 2/M.coeff 1)^2) (C (M.coeff 4/M.coeff 1)^2) (U78 A B) P:=by
 let W:=(X-C x)^2
 let k:=C (M.coeff 2/M.coeff 1)^2
 let f:=C (M.coeff 4/M.coeff 1)^2
 let S:=W+k*W^2+f*W^4
 let U:=U78 A B
 have dp:P.derivative=C (M.coeff 1)*B^4:=by
  have zz (V:F[X]):hasseDeriv 1 (V^4)=0:=unl 2 1 (by decide) V
  rw[eq,map_add,derivative_mul,←hasseDeriv_one,zz,zz,u7Q M lin 1 (by decide),mul_zero,add_zero,zero_add]
 have rel:(X-C x)^10∣P^2+P.derivative^2*S:=by
  have ht:(X-C x)^10∣M^2+C (M.coeff 1)^2*S:=RTW x lin one mz
  have hu:(X-C x)^10∣A^8:=by
   have q:=pow_dvd_pow_of_dvd az 8
   rw[←pow_mul] at q;exact dvd_trans (pow_dvd_pow _ (by decide)) q
  rw[dp,eq,CharTwo.add_sq,show (A^4)^2+(M*B^4)^2+(C (M.coeff 1)*B^4)^2*S=A^8+(M^2+C (M.coeff 1)^2*S)*B^8 by ring]
  exact dvd_add hu (dvd_mul_of_dvd_left ht _)
 have z:(X-C x)∣U:=dvd_mul_of_dvd_left (dvd_trans (dvd_pow_self _ (by decide:(2:ℕ)≠0)) az) _
 have sv:(X-C x)^10∣S^5:=by
  have ds:W∣S:=⟨1+k*W+f*W^3,by unfold S;ring⟩
  have q:=pow_dvd_pow_of_dvd ds 5
  unfold W at q;rw[←pow_mul] at q;exact q
 let u:=j78 1 U
 let v:=v78 k U
 let w:=j78 3 U
 let h:=h78 k f U
 let K:=u*h+v*w
 let J:=v*h+w^2
 have qt:(X-C x)^10∣U+S*u+S^2*v+S^3*w+S^4*h:=RTV x U (IlC flat) z k f
 have tr:(X-C x)^10∣U*H78 k U+S*I78 k f U+S^2*L78 k f U:=by
  have e:U*H78 k U+S*I78 k f U+S^2*L78 k f U=
    (U+S*u+S^2*v+S^3*w+S^4*h)*(H78 k U+S*K+S^2*J)+S^5*(w*J+h*K+S*h*J):=by
   change U*(u*w+v^2)+S*(U*K+u*(u*w+v^2))+S^2*(U*J+u^2*h+v^3)=_
   change _=(U+S*u+S^2*v+S^3*w+S^4*h)*(u*w+v^2+S*K+S^2*J)+S^5*(w*J+h*K+S*h*J)
   unfold J K
   clear * - u v w h U S
   grind only
  rw[e];exact dvd_add (dvd_mul_of_dvd_left qt _) (dvd_mul_of_dvd_left sv _)
 change (X-C x)^10∣D78 k f U P
 have e:D78 k f U P=P.derivative^4*(U*H78 k U+S*I78 k f U+S^2*L78 k f U)+
    (P^2+P.derivative^2*S)*(P.derivative^2*I78 k f U+(P^2+P.derivative^2*S)*L78 k f U):=by
  unfold D78
  clear * - U k f P S
  grind only
 rw[e]
 exact dvd_add (dvd_mul_of_dvd_right tr _) (dvd_mul_of_dvd_left rel _)

theorem LSY (c A B P k f:F[X]):
 H78 k (U78 (c*A) (c*B))=c^32*H78 k (U78 A B)∧
 D78 k f (U78 (c*A) (c*B)) (c^4*P)=c^64*D78 k f (U78 A B) P:=by
 have u:U78 (c*A) (c*B)=U78 A B*c^(2^4):=by unfold U78;ring
 have j (i:ℕ) (h:i≤4):j78 i (U78 (c*A) (c*B))=j78 i (U78 A B)*c^16:=by
  unfold j78;rw[u,Fl9 _ c 4 _ (by norm_num;omega)];rfl
 have v:v78 k (U78 (c*A) (c*B))=v78 k (U78 A B)*c^16:=by
  unfold v78;rw[j 2 (by decide),j 1 (by decide)];ring
 have g:h78 k f (U78 (c*A) (c*B))=h78 k f (U78 A B)*c^16:=by
  unfold h78;rw[j 4 (by decide),v,j 3 (by decide),j 1 (by decide)];ring
 have h:H78 k (U78 (c*A) (c*B))=c^32*H78 k (U78 A B):=by
  unfold H78;rw[j 1 (by decide),j 3 (by decide),v];ring
 refine ⟨h,?_⟩
 have d:(c^4*P).derivative=c^4*P.derivative:=by
  have t:derivative (c^4)=0:=by rw[←hasseDeriv_one];exact unl 2 1 (by decide) c
  rw[derivative_mul,t,zero_mul,zero_add]
 unfold D78 I78 L78
 rw[d,h,g,v,j 1 (by decide),j 3 (by decide),u]
 norm_num only [Nat.reducePow]
 ring
theorem O26 (x:F) {A B P:F[X]} (an:A≠0) (bn:B≠0)
 (M:F[X]) (flat:AFK 1 A B=0) (eq:P=A^4+M*B^4):
 ∃(d:ℕ) (a b:F[X]),(d:ℤ)=min (mult x A) (mult x B)∧A=(X-C x)^d*a∧B=(X-C x)^d*b∧
  P=((X-C x)^d)^4*(a^4+M*b^4)∧AFK 1 a b=0∧a≠0∧b≠0:=by
 let d:=min (A.rootMultiplicity x) (B.rootMultiplicity x)
 have md:(d:ℤ)=min (mult x A) (mult x B):=by unfold mult d;omega
 obtain ⟨a,da⟩:=DPw x (A:=A) d (by omega)
 obtain ⟨b,db⟩:=DPw x (A:=B) d (by omega)
 rw[da] at an flat eq
 rw[db] at bn flat eq
 refine ⟨d,a,b,md,da,db,?_,?_,right_ne_zero_of_mul an,right_ne_zero_of_mul bn⟩
 .rw[eq];ring
 .let c:=(X-C x)^d
  have cn:c≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
  have f:derivative (c*a*(c*b))=0:=by
   rw[derivative_mul,mul_comm (derivative _)]
   simpa only[AFK,hasseDeriv_one] using flat
  rw[show c*a*(c*b)=c^2*(a*b) by ring,derivative_mul,sq,zero_mul,zero_add] at f
  rw[AFK,hasseDeriv_one,mul_comm b,←derivative_mul]
  exact (mul_eq_zero.mp f).resolve_left (pow_ne_zero _ cn)

theorem Osg {U:F[X]} (flat:U.derivative=0) (k:F[X]):
 (H78 (k^2) U).derivative=0∧hasseDeriv 2 (H78 (k^2) U)=0∧hasseDeriv 3 (H78 (k^2) U)=0:=by
 have d (i:ℕ):(j78 i U).derivative=0:=by
  have p:=DFunLike.congr_fun (hasseDeriv_comp (R:=F) 1 (2*i)) U
  change hasseDeriv 1 (j78 i U)=(Nat.choose (1+2*i) 1) • hasseDeriv (1+2*i) U at p
  rw[hasseDeriv_one,add_comm 1 (2*i),CjR flat,smul_zero] at p
  exact p
 have a:hasseDeriv 2 (j78 1 U)=0:=by
  have p:=DFunLike.congr_fun (hasseDeriv_comp (R:=F) 2 2) U
  change hasseDeriv 2 (j78 1 U)=(6:ℕ) • hasseDeriv 4 U at p
  rw[show (6:ℕ)=2*3 by decide,mul_smul,two_smul,CharTwo.add_self_eq_zero] at p;exact p
 have b:hasseDeriv 2 (j78 3 U)=0:=by
  have p:=DFunLike.congr_fun (hasseDeriv_comp (R:=F) 2 6) U
  change hasseDeriv 2 (j78 3 U)=(28:ℕ) • hasseDeriv 8 U at p
  rw[show (28:ℕ)=2*14 by decide,mul_smul,two_smul,CharTwo.add_self_eq_zero] at p;exact p
 have f:(H78 (k^2) U).derivative=0:=by
  rw[H78,map_add,sq,derivative_mul,d,d];ring
 refine ⟨f,?_,CjR f 1⟩
 have dv:(v78 (k^2) U).derivative=0:=by
  rw[v78,map_add,derivative_mul,d,sq,d];ring
 rw[H78,map_add,DgQ,a,b,show hasseDeriv 2 (v78 (k^2) U ^ 2)=_ from uw0 1 (v78 (k^2) U),hasseDeriv_one,d,d,dv]
 ring
theorem Osi (x:F) {U:F[X]} (flat:U.derivative=0) (k:F[X])
 (hn:H78 (k^2) U≠0) (z:(H78 (k^2) U).eval x=0):
 4≤mult x (H78 (k^2) U):=by
 obtain ⟨a,b,c⟩:=Osg flat k
 let H:=H78 (k^2) U
 have y:(X-C x)^4∣H+(X-C x)*hasseDeriv 1 H+(X-C x)^2*hasseDeriv 2 H+(X-C x)^3*hasseDeriv 3 H:=by
  obtain ⟨V,e⟩:=show (X-C x)∣H from dvd_iff_isRoot.mpr z
  refine ⟨hasseDeriv 3 V,?_⟩
  rw[e,ASi x 0 V,ASi x 1 V,ASi x 2 V,hasseDeriv_zero']
  generalize (X-C x)=At8
  linear_combination (At8*V+At8^2*hasseDeriv 1 V+At8^3*hasseDeriv 2 V)*CharTwo.two_eq_zero (R:=F[X])
 unfold H at y
 rw[hasseDeriv_one,a,b,c] at y
 simp only[mul_zero,add_zero] at y
 exact DFA x hn 4 y
theorem O1r (x:F) {U:F[X]} (un:U≠0) (k:F[X]) (h:H78 k U=0) (a:mult x U=4):False:=by
 have e:(j78 1 U).eval x=0:=by
  apply dvd_iff_isRoot.mp
  rw[←pow_one (X-C x)]
  exact hdiv x U 1 2 (by omega)
 have v:(j78 2 U).eval x=0:=by
  have y:=congrArg (eval x) h
  simp only [H78,v78,eval_add,eval_mul,eval_pow,e,zero_mul,mul_zero,add_zero,zero_add,eval_zero] at y
  exact eq_zero_of_pow_eq_zero y
 obtain ⟨V,g⟩:=DPw x (A:=U) 4 (by omega)
 have l:j78 2 U=(X-C x)^4*hasseDeriv 4 V+V:=by
  rw[g]
  change hasseDeriv 4 _=_
  rw[F8k,hasseDeriv_zero',hasseDeriv_zero']
  have m (i:ℕ) (u:i≠0) (hi:i<4):hasseDeriv i ((X-C x)^4)=0:=unl 2 i (by norm_num;omega) _
  have f:hasseDeriv 4 ((X-C x)^4)=1:=by
   have r:=uyv 2 1 (X-C x)
   rw[hasseDeriv_one,derivative_X_sub_C,one_pow] at r;exact r
  rw[f,m 1 (by decide) (by decide),m 2 (by decide) (by decide),m 3 (by decide) (by decide)]
  ring
 rw[l] at v
 simp only[eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide:(4:ℕ)≠0),zero_mul,zero_add] at v
 obtain ⟨W,d⟩:=dvd_iff_isRoot.mpr (show V.IsRoot x from v)
 have zv:(X-C x)^5∣U:=⟨W,by rw[g,d];ring⟩
 have:=DFA x un 5 zv;omega

theorem MDU {M A B P:F[X]}
 (lin:∀n,M.coeff n≠0 ->∃r:ℕ,n=2^r) (eq:P=A^4+M*B^4):
 P.derivative=C (M.coeff 1)*B^4:=by
 have zz (V:F[X]):hasseDeriv 1 (V^4)=0:=unl 2 1 (by decide) V
 rw[eq,map_add,derivative_mul,←hasseDeriv_one,zz,zz,u7Q M lin 1 (by decide),mul_zero,add_zero,zero_add]
theorem LVy (x:F) {M A B P:F[X]} (an:A≠0) (bn:B≠0)
 (lin:∀n,M.coeff n≠0 ->∃r:ℕ,n=2^r) (one:M.coeff 1≠0)
 (flat:AFK 1 A B=0) (eq:P=A^4+M*B^4):
 let k:=C (M.coeff 2/M.coeff 1)^2
 let f:=C (M.coeff 4/M.coeff 1)^2
 let H:=H78 k (U78 A B)
 let D:=D78 k f (U78 A B) P
 (H≠0→28*mult x B+4*min (mult x A) (mult x B)≤mult x H)∧
 (D≠0→43*mult x B+21*min (mult x A) (mult x B)+
  (if mult x M=1∧mult x B<mult x A then 10 else 0)≤mult x D):=by
 intro k f H D
 obtain ⟨d,a,b,md,da,db,de,hab,aa,bb⟩:=O26 x an bn M flat eq
 let c:=(X-C x)^d
 let Q:=a^4+M*b^4
 have cn:c≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
 have mc:mult x c=(d:ℤ):=by simp only[c,mult,rootMultiplicity_X_sub_C_pow]
 have am:mult x A=(d:ℤ)+mult x a:=by
  rw[da,Bxy x cn aa,mc]
 have bm:mult x B=(d:ℤ)+mult x b:=by
  rw[db,Bxy x cn bb,mc]
 have eH:H=c^32*H78 k (U78 a b):=by
  unfold H;rw[da,db];exact (LSY c a b Q k f).1
 have eD:D=c^64*D78 k f (U78 a b) Q:=by
  unfold D;rw[da,db,de];exact (LSY c a b Q k f).2
 obtain ⟨hdiv,B2p⟩:=Itk (P:=Q) hab k f bb ⟨_,MDU (M:=M) (A:=a) (B:=b) lin rfl⟩
 constructor
 .intro hn
  obtain ⟨V,hv⟩:=hdiv
  rw[eH,hv] at hn ⊢
  have vn:=right_ne_zero_of_mul hn
  rw[Bxy x (pow_ne_zero _ cn) vn,Bxy x (pow_ne_zero _ bb) (right_ne_zero_of_mul vn),DPS x cn,mc,DPS x bb]
  have:=EgH x V;omega
 .intro dn
  rw[eD] at dn ⊢
  have yn:=right_ne_zero_of_mul dn
  rw[Bxy x (pow_ne_zero _ cn) yn,DPS x cn,mc]
  split
  next h=>
   have par:=pair x an bn flat
   have mz:(X-C x)∣M:=by simpa using DPw x (A:=M) 1 (by omega)
   have az:(X-C x)^2∣a:=DPw x 2 (by omega)
   have t:(X-C x)^10∣D78 k f (U78 a b) Q:=O0d x lin one mz az hab rfl
   have:=DFA x yn 10 t;omega
  next=>
   obtain ⟨V,hv⟩:=B2p
   rw[hv] at yn ⊢
   rw[Bxy x (pow_ne_zero _ bb) (right_ne_zero_of_mul yn),DPS x bb]
   have:=EgH x V;omega
theorem O1t (x:F) {M A B P:F[X]} (an:A≠0) (bn:B≠0)
 (lin:∀n,M.coeff n≠0 ->∃r:ℕ,n=2^r) (one:M.coeff 1≠0)
 (flat:AFK 1 A B=0) (eq:P=A^4+M*B^4):
 let k:=C (M.coeff 2/M.coeff 1)^2
 let f:=C (M.coeff 4/M.coeff 1)^2
 let H:=H78 k (U78 A B)
 let D:=D78 k f (U78 A B) P
 D=0→H≠0→28*mult x B+4*min (mult x A) (mult x B)+
  (if mult x A=0 then 4*mult x P else 0)≤mult x H:=by
 intro k f H D dz hn
 have hb:28*mult x B+4*min (mult x A) (mult x B)≤mult x H:=(LVy x an bn lin one flat eq).1 hn
 by_cases hh:mult x A=0∧0<mult x P
 case neg=>split<;>omega
 obtain ⟨ha,hp⟩:=hh
 have av:A.eval x≠0:=by
  intro za
  have g:0<A.rootMultiplicity x:=(rootMultiplicity_pos an).mpr za
  unfold mult at ha;omega
 have zp:P.eval x=0:=by
  apply dvd_iff_isRoot.mp
  simpa using DPw x (A:=P) 1 (by omega)
 have bv:B.eval x≠0:=by
  intro zb
  rw[eq,eval_add,eval_pow,eval_mul,eval_pow,zb,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at zp
  exact pow_ne_zero 4 av zp
 have mb:mult x B=0:=by
  have j:=mt (rootMultiplicity_pos bn).mp bv
  unfold mult;omega
 have pd:P.derivative.eval x≠0:=by
  rw[MDU lin eq,eval_mul,eval_C,eval_pow];exact mul_ne_zero one (pow_ne_zero _ bv)
 have mp:mult x P≤1:=by
  by_contra! h
  have j:=hdiv x P 1 1 (by omega)
  rw[pow_one,hasseDeriv_one] at j
  exact pd (dvd_iff_isRoot.mp j)
 have uv:(U78 A B).eval x≠0:=by
  rw[U78,eval_mul,eval_pow];exact mul_ne_zero av (pow_ne_zero _ bv)
 have zh:H.eval x=0:=by
  have h:=congrArg (eval x) dz
  unfold D D78 at h
  simp only [eval_add,eval_mul,eval_pow,zp,zero_pow (by decide:(2:ℕ)≠0),
   zero_pow (by decide:(4:ℕ)≠0),zero_mul,add_zero,eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ pd) uv)
 have h4:4≤mult x H:=Osi x (IlC flat) _ hn zh
 rw[if_pos ha];omega
theorem O1D {t l v D u T e A s w z b B:ℤ}
 (Kw:CdY t l v D u T e)
 (top:2*T<=t+l)
 (upper:4*A+3*T<=2*D+4*(l+u)+4*t)
 (Ya:Fts t l s v) (hn:0<=s)
 (dom:D+2*u<=A)
 (rem:5*(D+2*u)+12*v<=4*A+4*e+2*s+2*l)
 (eq:A=B+524288) (wL:4*w≤4*B+t+e) (zL:4*z≤4*A+4*B+9*(t+e))
 (bh:2*b+T≤2*t+2*l):
 2*(4*A+8*b+8*(s+l)+11*w+3*z+A+2*B)+9*(t+e)<2*(26*(D+2*u)+80*v)∧
 2*b+2*(s+l)+2*w+z<5*(D+2*u)+13*v∧
 13*b+13*(s+l)+19*w+9*z-12*B<38*(D+2*u)+124*v:=by
 obtain ⟨h0,h1,h2,h3⟩:=Ya
 obtain ⟨t0,l0,v0,d0,u0,T0,high,short,syz,raw⟩:=Kw
 refine ⟨?_,?_,?_⟩
 .linarith only[h2,h3,eq,wL,zL,bh,upper,high,syz,raw,l0,T0]
 .linarith only[h2,h3,eq,wL,zL,bh,upper,high,syz,raw,l0,T0]
 .linarith only[h2,h3,eq,wL,zL,bh,upper,syz,raw,l0,v0,dom]
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4400
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
attribute [local irreducible] LY
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
local notation "K" => BinaryIRSProfile.Field
omit [CharP F 2] [IsAlgClosed F] in
private theorem DEC (P:F[X]) (s:Finset F):
  (∑ x∈s,mult x P)<=(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  (Int.ofNat_le.mpr (uj9 P s))
omit [CharP F 2] in
private theorem EWS (P:F[X]) (s:Finset F) (ss:P.roots.toFinset ⊆ s):
  (∑ x∈s,mult x P)=(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  congrArg (fun n:ℕ=>(n:ℤ)) (ujo P s ss)
omit [Field F] [CharP F 2] [IsAlgClosed F] in
private theorem DnA (Au9 s:Finset F):
  (∑ x∈s,(if x∈Au9 then 1 else 0:ℤ))<=(Au9.card:ℤ):=by
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have ss:(s.filter fun x=>x∈Au9) ⊆ Au9:=fun x hx=>(Finset.mem_filter.mp hx).2
 have sm':=Finset.card_le_card ss
 omega
set_option maxHeartbeats 3500000 in
theorem SK3 (M:F[X]) (K3:M.natDegree=2097152) (δ L O E a A B:F[X]) (μ:F) (Au9:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (lin:∀n,(M).coeff n≠0 ->∃r:ℕ,n=2^r) (one:(M).coeff 1≠0)
  (DJn:C μ*a*E=A^4+M*B^4)
  {t v T:ℤ}
  (Kw:CdY t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (Ya:Jet73.Fts t L.natDegree Au9.card v)
  (K2:F[X]) (bh:2*(K2.natDegree:ℤ)+T<=2*t+2*L.natDegree)
  (P:F[X]) (DSt:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P->mult x P=1/\1<=mult x B/\
   3+mult x O<=mult x E/\mult x (M)=1/\1<=mult x a/\ 2*mult x a+2*mult x O<=mult x E)
  (ON:∀ x:F,∃ h r y:ℤ,h+mult x L=mult x K2/\
   YC (mult x δ) h (mult x E) (mult x (M)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈Au9 then 1 else 0)):
  False:=by
 let R:=C μ*a*E
 let s:=(δ.roots.toFinset ∪ O.roots.toFinset ∪ P.roots.toFinset) ∪ (B.roots.toFinset ∪ R.roots.toFinset)
 have ds:=EWS δ s (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) Finset.subset_union_left)
 have os:=EWS O s (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) Finset.subset_union_left)
 have ps:=EWS P s (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
 have bs:=EWS B s (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
 have rs:=EWS R s (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)
 have es:=DEC E s
 have ms:=DnA Au9 s
 have su:=DEC A s
 have ls:=DEC L s
 have tr (x:F):YC.u3k (mult x B) (mult x O) (mult x E) (mult x (M)) (mult x a) (mult x P):=
  (EgH x P).eq_or_lt.imp Eq.symm (fun h=>by
   obtain ⟨u,b,c,d,e,_⟩:=triple x h
   exact ⟨u,b,c,d,e⟩)
 have extra (x:F) (h:mult x P=1):2*mult x a+2*mult x O<=mult x E:=
  (triple x (by omega)).2.2.2.2.2
 have domAux (x:F) (_:x∈s):(mult x δ+2*mult x O)<=mult x A:=by
  obtain ⟨h,r,y,hZ,p⟩:=ON x
  exact p.FJy
 have dom:=Finset.sum_le_sum domAux
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ds,os,ps,DSt] at dom
 have remAux (x:F) (_:x∈s):5*(mult x δ+2*mult x O)+12*mult x P<=4*mult x A+4*mult x E+2*(if x∈Au9 then 1 else 0:ℤ)+2*mult x L:=by
  obtain ⟨h,r,y,hZ,p⟩:=ON x
  exact p.Fta (tr x)
 have rem:=Finset.sum_le_sum remAux
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ds,os,ps,DSt] at rem
 obtain ⟨small,nw,nk,final⟩:=Jet73.gate Kw top upper Ya (Int.natCast_nonneg _)
  (dom.trans su) (by linarith only [rem,es,ms,ls,su])
 have ma:=mul_ne_zero (C_ne_zero.mpr mn) aa
 have rn:R≠0:=mul_ne_zero ma en
 have rd:(R.natDegree:ℤ)<=t+(E.natDegree:ℤ):=by
  unfold R
  rw[natDegree_mul ma en,natDegree_mul (C_ne_zero.mpr mn) aa,natDegree_C]
  omega
 have rv (x:F):mult x R=mult x a+mult x E:=by
  unfold R
  rw[Bxy _ ma en,Bxy _ (C_ne_zero.mpr mn) aa,LXm,zero_add]
 have nn:M≠0:=by intro z;apply one;rw[z,coeff_zero]
 have pc (x:F):YC.GBC (mult x (M)) (mult x a) (mult x E) (mult x A) (mult x B):=by
  have h:=Mro x rn (pow_ne_zero 4 an) (mul_ne_zero nn (pow_ne_zero 4 bn)) DJn
  rw[rv,DPS _ an,Bxy _ nn (pow_ne_zero 4 bn),DPS _ bn] at h
  exact ⟨h.2,h.1⟩
 obtain ⟨bb,F8t,sdeg75,c,c2⟩:=Jet73.H9E lin one (show R=A^4+M*B^4 from DJn) bn
 have flat:AFK 1 A B=0:=by
  by_contra nz
  have firstAux (x:F) (_:x∈s):mult x δ+2*mult x O<=mult x (AFK 1 A B):=by
   obtain ⟨h,r,y,hZ,p⟩:=ON x
   have K9:=p.d2
   exact Jet73.O0k x nz _ (by have:=EgH x δ;have:=EgH x O;omega) (by omega) p.FJy
  have first:=Finset.sum_le_sum firstAux
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ds,os] at first
  have Ef3:=DEC (AFK 1 A B) s
  specialize F8t 1
  clear * - first small Ef3 F8t rd es ms ls
  omega
 have AE6 (x:F):=(Jet73.pair x an bn flat)
 have wn:AFK 2 A B≠0:=by
  intro z
  have wzAux (x:F) (_:x∈s):12*(mult x δ+2*mult x O)+24*mult x P<=10*mult x A+8*mult x E+2*(if x∈Au9 then 1 else 0:ℤ)+2*mult x L:=by
   obtain ⟨h,r,y,hZ,p⟩:=ON x
   exact p.SfC (tr x) (pc x) (AE6 x) (Jet73.O5x x an bn z)
  have wz:=Finset.sum_le_sum wzAux
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ds,os,ps,DSt] at wz
  linarith only[wz,nw,su,es,ms,ls]
 let G:=B*R^2
 have gn:G≠0:=mul_ne_zero bn (pow_ne_zero 2 rn)
 have gf:(A*G).derivative=0:=Jet73.LId R flat
 have gv (x:F):mult x G=mult x B+2*(mult x a+mult x E):=by
  unfold G;rw[Bxy _ bn (pow_ne_zero 2 rn),DPS _ rn,rv];norm_num
 have kn:Jet73.BHa (C c^2) A G≠0:=by
  intro z
  have kzAux (x:F) (_:x∈s):20*(mult x δ+2*mult x O)+33*mult x P<=16*mult x A+6*mult x E+7*(if x∈Au9 then 1 else 0:ℤ)+mult x K2:=by
   obtain ⟨h,r,y,hZ,p⟩:=ON x
   rw[<-hZ]
   refine p.Pc9 (tr x) (pc x) (AE6 x) (extra x) ?_ ?_ ?_ ?_ ?_
   .rw[<-gv];exact fun h=>Jet73.Osr x an gn gf _ h z
   .rw[<-gv];exact fun h=>Jet73.Mpl x an gn gf _ (.inl h) z
   .rw[<-gv];exact fun h=>Jet73.Mpl x an gn gf _ (.inr h) z
   .rw[<-gv];exact fun h=>Jet73.LXc x an gn gf _ (.inl h) z
   .rw[<-gv];exact fun h=>Jet73.LXc x an gn gf _ (.inr h) z
  have kz:=Finset.sum_le_sum kzAux
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ds,os,ps,DSt] at kz
  have zs:=DEC K2 s
  specialize nk _ bh
  linarith only[kz,nk,su,es,ms,zs]
 let U:=Jet73.U78 A B
 let k:=C (M.coeff 2/M.coeff 1)^2
 let f:=C (M.coeff 4/M.coeff 1)^2
 let H:=Jet73.H78 k U
 let J:=Jet73.D78 k f U R
 let W:=AFK 2 A B
 let BpV:=Jet73.BHa (C c^2) A G
 have main:2097152+4*B.natDegree=4*A.natDegree:=by
  have eq:M*B^4=R-A^4:=by unfold R;rw[DJn,add_sub_cancel_left]
  have bd:=natDegree_sub_le R (A^4)
  have bd':=natDegree_sub_le R (M*B^4)
  have eq':R-M*B^4=A^4:=by unfold R;rw[DJn,add_sub_cancel_right]
  rw[←eq,natDegree_mul nn (pow_ne_zero _ bn),K3,natDegree_pow,natDegree_pow] at bd
  rw[eq',natDegree_mul nn (pow_ne_zero _ bn),K3,natDegree_pow,natDegree_pow] at bd'
  clear * - final rd bd bd'
  omega
 have K4:=DEC W s
 have K5:=DEC BpV s
 have zs:=DEC K2 s
 have dk:4*BpV.natDegree<=4*A.natDegree+4*B.natDegree+9*R.natDegree:=
  Jet73.RtK c A B R c2 sdeg75
 specialize sdeg75 2
 change 4*W.natDegree≤4*B.natDegree+R.natDegree at sdeg75
 obtain ⟨de,he,ze⟩:=Jet73.O1D (w:=W.natDegree) (z:=BpV.natDegree) (B:=B.natDegree)
  Kw top upper Ya (Int.natCast_nonneg _) (dom.trans su) (by linarith only [rem,es,ms,ls,su])
  (by omega) (by omega) (by omega) bh
 obtain ⟨hd,jd⟩:=Jet73.Omw lin (show R=A^4+M*B^4 from DJn) bb (by omega) k f
  (by unfold k;rw[natDegree_pow,natDegree_C]) (by unfold f;rw[natDegree_pow,natDegree_C])
 change 4*H.natDegree≤120*B.natDegree+2*R.natDegree at hd
 change 4*J.natDegree≤4*A.natDegree+180*B.natDegree+18*R.natDegree at jd
 have pt (x:F):
  (J≠0→26*(mult x δ+2*mult x O)+80*mult x P+43*mult x B≤
    4*mult x A+8*mult x K2+8*((if x∈Au9 then 1 else 0:ℤ)+mult x L)+11*mult x W+3*mult x BpV+mult x J)∧
  (H=0→5*(mult x δ+2*mult x O)+13*mult x P≤
    2*mult x K2+2*((if x∈Au9 then 1 else 0:ℤ)+mult x L)+2*mult x W+mult x BpV)∧
  (J=0→H≠0→38*(mult x δ+2*mult x O)+124*mult x P+4*mult x R+28*mult x B≤
    13*mult x K2+13*((if x∈Au9 then 1 else 0:ℤ)+mult x L)+19*mult x W+9*mult x BpV+mult x H):=by
  obtain ⟨h,r,y,hZ,p⟩:=ON x
  rw[←hZ]
  have hk:=Jet73.LHT x an gn gf _ kn
  have up:=Jet73.OXW x gn gf _ kn
  rw[gv] at up
  have hks:=Jet73.Onw x an gn gf _ kn
  rw[gv,←add_assoc (2*mult x A) (mult x B)] at hk hks
  obtain ⟨di,hi,zi⟩:=p.O4K (w:=mult x W) (z:=mult x BpV) (tr x) (pc x) (AE6 x) (extra x) (EgH _ _) (Jet73.OwU x A B 2 wn)
   (Jet73.O5w x an bn flat wn) (EgH _ _)
   (fun hle=>hk.elim id (fun h=>False.elim (by omega))) hks up
  refine ⟨?_,?_,?_⟩
  .intro jn
   have q:=(Jet73.LVy x an bn lin one flat (show R=A^4+M*B^4 from DJn)).2 jn
   change 43*mult x B+21*min (mult x A) (mult x B)+(if mult x M=1∧mult x B<mult x A then 10 else 0)≤mult x J at q
   linarith only [q,di]
  .intro hz
   apply hi
   intro xa xb
   have un:U≠0:=mul_ne_zero an (pow_ne_zero _ bn)
   apply Jet73.O1r x un k hz
   unfold U Jet73.U78
   rw[Bxy _ an (pow_ne_zero _ bn),DPS _ bn,xa,xb];norm_num
  .intro jz hn
   have q:=Jet73.O1t x an bn lin one flat (show R=A^4+M*B^4 from DJn) jz hn
   change 28*mult x B+4*min (mult x A) (mult x B)+(if mult x A=0 then 4*mult x R else 0)≤mult x H at q
   rw[rv] at q ⊢
   linarith only [q,zi]
 by_cases jn:J=0
 .by_cases hn:H=0
  .have h:=Finset.sum_le_sum (s:=s) (fun x _=>(pt x).2.1 hn)
   simp only[Finset.sum_add_distrib,←Finset.mul_sum,ds,os,ps,DSt] at h
   linarith only[h,he,K4,K5,zs,ms,ls]
  have h:=Finset.sum_le_sum (s:=s) (fun x _=>(pt x).2.2 jn hn)
  simp only[Finset.sum_add_distrib,←Finset.mul_sum,ds,os,ps,DSt,bs,rs] at h
  have hh:=DEC H s
  have K6:4*(H.natDegree:ℤ)≤120*(B.natDegree:ℤ)+2*R.natDegree:=by omega
  have bl:4*(B.natDegree:ℤ)≤R.natDegree:=by omega
  linarith only[h,ze,K4,K5,zs,ms,ls,hh,K6,bl]
 have h:=Finset.sum_le_sum (s:=s) (fun x _=>(pt x).1 jn)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ds,os,ps,DSt,bs] at h
 have jj:=DEC J s
 have K7:4*(J.natDegree:ℤ)≤4*(A.natDegree:ℤ)+180*B.natDegree+18*R.natDegree:=by omega
 linarith only[h,de,K4,K5,zs,ms,ls,su,jj,K7,rd]
theorem SK4 (i:K→+*F) (tP:K[X]) (input:CQ9 tP/\ tP.coeff 1≠0) (K3:tP.natDegree=2097152) (δ L O E a A B:F[X]) (μ:F) (Au9:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (DJn:C μ*a*E=A^4+tP.map i*B^4)
  {t v T:ℤ}
  (Kw:CdY t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (Ya:Jet73.Fts t L.natDegree Au9.card v)
  (K2:F[X]) (bh:2*(K2.natDegree:ℤ)+T<=2*t+2*L.natDegree)
  (P:F[X]) (DSt:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P->mult x P=1/\1<=mult x B/\
   3+mult x O<=mult x E/\mult x (tP.map i)=1/\1<=mult x a/\ 2*mult x a+2*mult x O<=mult x E)
  (ON:∀ x:F,∃ h r y:ℤ,h+mult x L=mult x K2/\
   YC (mult x δ) h (mult x E) (mult x (tP.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈Au9 then 1 else 0)):
  False:=by
 have base:=Jet73.OtH i tP input
 exact SK3 (tP.map i) (by rw[natDegree_map];exact K3) δ L O E a A B μ Au9 an bn aa en mn base.1 base.2
  DJn Kw top ad upper Ya K2 bh P DSt triple ON
theorem SeL (R:K[X] ->Prop)
 (h:∀tP:K[X],CQ9 tP/\ tP.coeff 1≠0 ->R tP):R LY:=
 by
  have g (k:ℕ) (hk:k<=21):R (CCj k hk):=
   h _ (uzT k hk)
  exact Eq.mp (congrArg R upX) (g 21 le_rfl)
def Ms7 (i:K→+*F) (tP:K[X]):Prop:=
 ∀ (δ L O E a A B:F[X]) (μ:F) (Au9:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (DJn:C μ*a*E=A^4+tP.map i*B^4)
  {t v T:ℤ}
  (Kw:CdY t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (Ya:Jet73.Fts t L.natDegree Au9.card v)
  (K2:F[X]) (bh:2*(K2.natDegree:ℤ)+T<=2*t+2*L.natDegree)
  (P:F[X]) (DSt:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P->mult x P=1/\1<=mult x B/\
   3+mult x O<=mult x E/\mult x (tP.map i)=1/\1<=mult x a/\ 2*mult x a+2*mult x O<=mult x E)
  (ON:∀ x:F,∃ h r y:ℤ,h+mult x L=mult x K2/\
   YC (mult x δ) h (mult x E) (mult x (tP.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈Au9 then 1 else 0)),False
theorem G4H (i:K→+*F):Ms7 i LY:=by
 refine SeL (fun M=>M.natDegree=2097152 ->Ms7 i M) ?_ ucP.udu
 intro tP u md
 exact @SK4 F _ _ _ i tP u md
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2

