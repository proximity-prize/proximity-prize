import ProximityPrize.SubmissionBinaryLower.FourthRoofLinear48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.HE.Iu.NO.uez
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
section
include K in
lemma jUu(V:Finset K)(card:7<=V.card)(H:ℕ)
  (a b c d e f g:K[X])
  (l:∀z∈V,(a+C z*b+C (z^2)*c+C (z^3)*d+C (z^4)*e+C (z^5)*f+C (z^6)*g).natDegree<=H):
  b.natDegree<=H/\d.natDegree<=H/\f.natDegree<=H:=by
 suffices n: ∀j,H< j->b.coeff j=0/\d.coeff j=0/\f.coeff j=0 by
  exact⟨natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(n j h).1,
   natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(n j h).2.1,
   natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(n j h).2.2⟩
 intro j t
 let p:=C (a.coeff j)+C (b.coeff j)*X+C (c.coeff j)*X^2+C (d.coeff j)*X^3+
  C (e.coeff j)*X^4+C (f.coeff j)*X^5+C (g.coeff j)*X^6
 have m:p.natDegree<=6:=by
  unfold p
  repeat first | apply(natDegree_add_le _ _).trans | apply max_le
  ·rw[natDegree_C];decide
  all_goals exact(natDegree_C_mul_le _ _).trans (by simp)
 have w:p=0:=by
  by_contra v
  have o:V⊆p.roots.toFinset:=by
   intro z u
   rw[Multiset.mem_toFinset,mem_roots v]
   have h:=coeff_eq_zero_of_natDegree_lt ((l z u).trans_lt t)
   simp only[coeff_add,coeff_C_mul] at h
   simpa only[IsRoot,p,eval_add,eval_C,eval_mul,eval_pow,eval_X,mul_comm (b.coeff j),
    mul_comm (c.coeff j),mul_comm (d.coeff j),mul_comm (e.coeff j),mul_comm (f.coeff j),mul_comm (g.coeff j)] using h
  have c:=(Finset.card_le_card o).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans m))
  omega
 have k (j:ℕ):p.coeff j=0:=by rw[w,coeff_zero]
 have q:=k 1
 have r:=k 3
 have s:=k 5
 norm_num[p,coeff_add,coeff_C_mul,coeff_X_pow] at q r s
 exact⟨q,r,s⟩
end
section
open VE
noncomputable def u3x (d e f a b c P Q:K[X]):=
 Q^6*d+Q^4*e*P^2+Q^2*f*P^4+(Q*P*(a*P^4+b*P^2*Q^2+c*Q^4)).derivative
private lemma mG4(d e g a b c P Q:K[X]):
  u3x d e g a b c P Q=
  Q^4*(Q^2*d+e*P^2+(Q*P*c).derivative)+
  Q^2*P^2*(g*P^2+(Q*P*b).derivative)+P^4*(Q*P*a).derivative:=by
 unfold u3x
 rw[show Q*P*(a*P^4+b*P^2*Q^2+c*Q^4)=
   (Q*P*a)*P^4+(Q*P*b)*(P*Q)^2+(Q*P*c)*Q^4 by ring,
   derivative_add,derivative_add,derivative_mul (f:=Q*P*a),
   derivative_mul (f:=Q*P*b),derivative_mul (f:=Q*P*c),
   RA,ufG,ufG]
 ring
private lemma fv5(T R V a:K[X])(z:K):
  ((T+C z*R)*(C z*V)*a).derivative=
  C z*(T*V*a).derivative+C z^2*(R*V*a).derivative:=by
 rw[show (T+C z*R)*(C z*V)*a=C z*(T*V*a)+C (z^2)*(R*V*a) by rw[map_pow];ring,
   derivative_add,derivative_mul (f:=C z),derivative_mul (f:=C (z^2)),derivative_C,derivative_C,map_pow]
 ring
lemma eLC(U:Finset K)(card:7<=U.card)
  (d h j a b c T R V:K[X])(H:ℕ)
  (l:∀z∈U,(u3x d h j a b c (C z*V) (T+C z*R)).natDegree<=H):
  (T^4*(T*V*c).derivative).natDegree<=H /\
  (T^2*(V^2*(T*V*b).derivative)).natDegree<=H /\
  (V^4*(T*V*a).derivative+R^2*(V^2*(T*V*b).derivative)+R^4*(T*V*c).derivative).natDegree<=H:=by
 let e:=T^2*d
 let f:=R^2*d+h*V^2+(R*V*c).derivative
 let g:=V^2*(j*V^2+(R*V*b).derivative)
 let k:=V^4*(R*V*a).derivative
 refine jUu U card H (T^4*e) _ (T^4*f) _ (R^4*e+T^2*g) _ (R^4*f+R^2*g+k) ?_
 intro z o
 have n:(T+C z*R)^2=T^2+C z^2*R^2:=by rw[add_pow_char _ _ 2,mul_pow]
 have m:(T+C z*R)^4=T^4+C z^4*R^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow]
 refine Eq.trans_le (congrArg natDegree ?_) (l z o)
 rw[mG4,fv5,fv5,fv5,m,n]
 unfold e f g k
 simp only[map_pow]
 ring
end
section
lemma fuT(T R V a b c:K[X])(W w e d:ℕ)
  (j:T≠0)(s:T.natDegree=d)(r:R.natDegree<=d)
  (g:V≠0)(t:V.natDegree=d+w+e)
  (u:4*(w+e)<=W)
  (p0:(T^4*(T*V*c).derivative).natDegree<=6*d+W)
  (p1:(T^2*(V^2*(T*V*b).derivative)).natDegree<=6*d+W)
  (p2:(V^4*(T*V*a).derivative+R^2*(V^2*(T*V*b).derivative)+R^4*(T*V*c).derivative).natDegree<=6*d+W):
  (T*V*c).derivative.natDegree<=2*d+W /\
  (T*V*b).derivative.natDegree+2*(w+e)<=2*d+W /\
  (T*V*a).derivative.natDegree+4*(w+e)<=2*d+W:=by
 have k:(T*V*c).derivative.natDegree<=2*d+W:=by
  by_cases h:(T*V*c).derivative=0
  ·simp[h]
  rw[natDegree_mul (pow_ne_zero _ j) h,natDegree_pow] at p0
  omega
 have m:(T*V*b).derivative.natDegree+2*(w+e)<=2*d+W:=by
  by_cases h:(T*V*b).derivative=0
  ·rw[h,natDegree_zero];omega
  rw[natDegree_mul (pow_ne_zero _ j) (mul_ne_zero (pow_ne_zero _ g) h),
   natDegree_mul (pow_ne_zero _ g) h,natDegree_pow,natDegree_pow] at p1
  omega
 refine⟨k,m,?_⟩
 have n:(R^2*(V^2*(T*V*b).derivative)).natDegree<=6*d+W:=by
  have l:=natDegree_mul_le (p:=R^2) (q:=V^2*(T*V*b).derivative)
  have h:=natDegree_mul_le (p:=V^2) (q:=(T*V*b).derivative)
  rw[natDegree_pow] at l h
  omega
 have o:(R^4*(T*V*c).derivative).natDegree<=6*d+W:=by
  have l:=natDegree_mul_le (p:=R^4) (q:=(T*V*c).derivative)
  rw[natDegree_pow] at l
  omega
 have f (x y:K[X])(xy:(x+y).natDegree<=6*d+W)(hy:y.natDegree<=6*d+W):x.natDegree<=6*d+W:=by
  conv_lhs=>rw[<-add_sub_cancel_right x y]
  exact(natDegree_sub_le _ _).trans (max_le xy hy)
 have last:=f _ _ (f _ _ p2 o) n
 by_cases h:(T*V*a).derivative=0
 ·rw[h,natDegree_zero];omega
 rw[natDegree_mul (pow_ne_zero _ g) h,natDegree_pow] at last
 omega
end
section
include K in
lemma lL1(V:Finset K)(card:7<=V.card)(H:ℕ)
  (a b c d e f g:K[X])
  (l:∀z∈V,(a+C z*b+C (z^2)*c+C (z^3)*d+C (z^4)*e+C (z^5)*f+C (z^6)*g).natDegree<=H):
  c.natDegree<=H/\e.natDegree<=H/\g.natDegree<=H:=by
 suffices n: ∀j,H< j->c.coeff j=0/\e.coeff j=0/\g.coeff j=0 by
  exact⟨natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(n j h).1,
   natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(n j h).2.1,
   natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(n j h).2.2⟩
 intro j t
 let p:=C (a.coeff j)+C (b.coeff j)*X+C (c.coeff j)*X^2+C (d.coeff j)*X^3+
  C (e.coeff j)*X^4+C (f.coeff j)*X^5+C (g.coeff j)*X^6
 have m:p.natDegree<=6:=by
  unfold p
  repeat first | apply(natDegree_add_le _ _).trans | apply max_le
  ·rw[natDegree_C];decide
  all_goals exact(natDegree_C_mul_le _ _).trans (by simp)
 have w:p=0:=by
  by_contra v
  have o:V⊆p.roots.toFinset:=by
   intro z u
   rw[Multiset.mem_toFinset,mem_roots v]
   have h:=coeff_eq_zero_of_natDegree_lt ((l z u).trans_lt t)
   simp only[coeff_add,coeff_C_mul] at h
   simpa only[IsRoot,p,eval_add,eval_C,eval_mul,eval_pow,eval_X,mul_comm (b.coeff j),
    mul_comm (c.coeff j),mul_comm (d.coeff j),mul_comm (e.coeff j),mul_comm (f.coeff j),mul_comm (g.coeff j)] using h
  have c:=(Finset.card_le_card o).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans m))
  omega
 have k (j:ℕ):p.coeff j=0:=by rw[w,coeff_zero]
 have q:=k 2
 have r:=k 4
 have s:=k 6
 norm_num[p,coeff_add,coeff_C_mul,coeff_X_pow] at q r s
 exact⟨q,r,s⟩
open VE
private lemma mG6(d e g a b c P Q:K[X]):
  u3x d e g a b c P Q=
  Q^4*(Q^2*d+e*P^2+(Q*P*c).derivative)+
  Q^2*P^2*(g*P^2+(Q*P*b).derivative)+P^4*(Q*P*a).derivative:=by
 unfold u3x
 rw[show Q*P*(a*P^4+b*P^2*Q^2+c*Q^4)=
   (Q*P*a)*P^4+(Q*P*b)*(P*Q)^2+(Q*P*c)*Q^4 by ring,
   derivative_add,derivative_add,derivative_mul (f:=Q*P*a),
   derivative_mul (f:=Q*P*b),derivative_mul (f:=Q*P*c),
   RA,ufG,ufG]
 ring
private lemma fv8(T R V a:K[X])(z:K):
  ((T+C z*R)*(C z*V)*a).derivative=
  C z*(T*V*a).derivative+C z^2*(R*V*a).derivative:=by
 rw[show (T+C z*R)*(C z*V)*a=C z*(T*V*a)+C (z^2)*(R*V*a) by rw[map_pow];ring,
   derivative_add,derivative_mul (f:=C z),derivative_mul (f:=C (z^2)),derivative_C,derivative_C,map_pow]
 ring
lemma f9n(U:Finset K)(card:7<=U.card)
  (d e f a b c T R V:K[X])(H:ℕ)
  (l:∀z∈U,(u3x d e f a b c (C z*V) (T+C z*R)).natDegree<=H):
  (T^4*(R^2*d+e*V^2+(R*V*c).derivative)).natDegree<=H /\
  (R^4*(T^2*d)+T^2*(V^2*(f*V^2+(R*V*b).derivative))).natDegree<=H /\
  (R^4*(R^2*d+e*V^2+(R*V*c).derivative)+R^2*(V^2*(f*V^2+(R*V*b).derivative))+V^4*(R*V*a).derivative).natDegree<=H:=by
 let g:=T^2*d
 let h:=R^2*d+e*V^2+(R*V*c).derivative
 let j:=V^2*(f*V^2+(R*V*b).derivative)
 let k:=V^4*(R*V*a).derivative
 refine lL1 U card H (T^4*g) (T^4*(T*V*c).derivative) (T^4*h)
  (T^2*(V^2*(T*V*b).derivative)) (R^4*g+T^2*j)
  (V^4*(T*V*a).derivative+R^2*(V^2*(T*V*b).derivative)+R^4*(T*V*c).derivative)
  (R^4*h+R^2*j+k) ?_
 intro z o
 have n:(T+C z*R)^2=T^2+C z^2*R^2:=by rw[add_pow_char _ _ 2,mul_pow]
 have m:(T+C z*R)^4=T^4+C z^4*R^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow]
 refine Eq.trans_le (congrArg natDegree ?_) (l z o)
 rw[mG6,fv8,fv8,fv8,m,n]
 unfold g h j k
 simp only[map_pow]
 ring
end
section
open VE
private lemma eBv(x y:K[X])(k:ℕ)(a:(x+y).natDegree<=k)(b:y.natDegree<=k):
  x.natDegree<=k:=by
 conv_lhs=>rw[<-add_sub_cancel_right x y]
 exact(natDegree_sub_le _ _).trans (max_le a b)
private lemma hSo(T A:K[X])(a:T≠0)(k n m:ℕ)(b:m<=k)
  (bound:(T^n*A).natDegree+m<=n*T.natDegree+k):A.natDegree+m<=k:=by
 by_cases z:A=0
 ·rw[z,natDegree_zero];omega
 rw[natDegree_mul (pow_ne_zero _ a) z,natDegree_pow] at bound
 omega
lemma hAN(T R V f h g a b c:K[X])(W w d:ℕ)
  (m:T≠0)(k:T.natDegree=d)(u:R.natDegree<=d)
  (n:V≠0)(v:V.natDegree=d+w)
  (x:4*w<=W)(m0:f.natDegree<=W)
  (p0:(T^4*(R^2*f+h*V^2+(R*V*c).derivative)).natDegree<=6*d+W)
  (p1:(R^4*(T^2*f)+T^2*(V^2*(g*V^2+(R*V*b).derivative))).natDegree<=6*d+W)
  (p2:(R^4*(R^2*f+h*V^2+(R*V*c).derivative)+R^2*(V^2*(g*V^2+(R*V*b).derivative))+V^4*(R*V*a).derivative).natDegree<=6*d+W):
  (h*V^2+(R*V*c).derivative).natDegree<=2*d+W /\
  (g*V^2+(R*V*b).derivative).natDegree+2*w<=2*d+W /\
  (R*V*a).derivative.natDegree+4*w<=2*d+W:=by
 have j:(R^2*f+h*V^2+(R*V*c).derivative).natDegree<=2*d+W:=by
  exact hSo T _ m _ 4 0 (by omega) (by rw[k];omega)
 have o:(V^2*(g*V^2+(R*V*b).derivative)).natDegree<=4*d+W:=by
  have e:(R^4*(T^2*f)).natDegree<=6*d+W:=by
   have l:=natDegree_mul_le (p:=R^4) (q:=T^2*f)
   have t:=natDegree_mul_le (p:=T^2) (q:=f)
   rw[natDegree_pow] at l t
   omega
  rw[add_comm] at p1
  have s:=eBv _ _ _ p1 e
  exact hSo T _ m _ 2 0 (by omega) (by rw[k];omega)
 have r:(V^4*(R*V*a).derivative).natDegree<=6*d+W:=by
  rw[add_comm] at p2
  apply eBv _ _ _ p2
  apply(natDegree_add_le _ _).trans
  apply max_le
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 refine⟨?_,?_,?_⟩
 ·rw[add_assoc,add_comm] at j
  exact eBv _ _ _ j (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
 ·by_cases z:(g*V^2+(R*V*b).derivative)=0
  ·rw[z,natDegree_zero];omega
  rw[natDegree_mul (pow_ne_zero _ n) z,natDegree_pow] at o
  omega
 by_cases z:(R*V*a).derivative=0
 ·rw[z,natDegree_zero];omega
 rw[natDegree_mul (pow_ne_zero _ n) z,natDegree_pow] at r
 omega
lemma hAO(T R V M a b:K[X])(W w e d L s:ℕ)
  (g:T≠0)(x:T.natDegree=d)(t:R.natDegree<=d)
  (j:V≠0)(A:V.natDegree=d+w+e)
  (f:a≠0)(o:a.natDegree+4*(w+e)+w+s<=W+1)(bd:b.natDegree+L+w+s<=W+1)
  (m:L+2*(w+e)<=W)
  (y:(T*V*b).derivative.natDegree+L<=2*d+W)
  (z:(T*V*a).derivative.natDegree+4*(w+e)<=2*d+W)
  (v:(R*V*a).derivative.natDegree+4*(w+e)<=2*d+W)
  (u:(M*V^2+(R*V*b).derivative).natDegree+L<=2*d+W):
  M.natDegree+L+2*(w+e)+a.natDegree+4*(w+e)+w+s<=2*W+1:=by
 by_cases h:M=0
 ·rw[h,natDegree_zero];omega
 have k:T*a*(M*V^2)=T*a*(M*V^2+(R*V*b).derivative)+
   T*b*(R*V*a).derivative+R*a*(T*V*b).derivative+R*b*(T*V*a).derivative:=by
  simp only[derivative_mul]
  linear_combination -(T*a*b*R.derivative*V+T*a*b*R*V.derivative+
   T*a*R*V*b.derivative+T*b*R*V*a.derivative+R*a*b*T.derivative*V+
   R*a*b*T*V.derivative)*CharTwo.two_eq_zero (R:=K[X])
 have n:(T*a*(M*V^2)).natDegree+L+4*(w+e)+w+s<=3*d+2*W+1:=by
  rw[k]
  have c (q p r:K[X]):(q*p*r).natDegree<=q.natDegree+p.natDegree+r.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have l:=(natDegree_add_le (T*a*(M*V^2+(R*V*b).derivative)+
   T*b*(R*V*a).derivative+R*a*(T*V*b).derivative) (R*b*(T*V*a).derivative)).trans
   (max_le_max ((natDegree_add_le _ _).trans
    (max_le_max ((natDegree_add_le _ _).trans
     (max_le_max (c _ _ _) (c _ _ _))) (c _ _ _))) (c _ _ _))
  omega
 rw[natDegree_mul (mul_ne_zero g f) (mul_ne_zero h (pow_ne_zero _ j)),
  natDegree_mul g f,natDegree_mul h (pow_ne_zero _ j),natDegree_pow] at n
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.HE.Iu.NO.uez
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO
namespace uez
section
lemma lMr(u:v.Equiv w)(a:TD.ueG S 84 f.a){z:K}(b:z∈S):
  ∃L⊆u.V,7<=L.card/\∀x∈L,(j.h z).natDegree<=(j.h x).natDegree:=by
 obtain⟨F,fd,fe⟩:=a (f.a z).natDegree
 have n:(f.a z).coeff (f.a z).natDegree≠0:=leadingCoeff_ne_zero.mpr (f.an z b)
 have m:F≠0:=by
  intro e
  exact n ((fe z b).trans (by rw[e,eval_zero]))
 have k:F.roots.toFinset.card<=84:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans fd)
 let L:=u.V \ F.roots.toFinset
 have g(x:K)(hx:x∈L):(j.h z).natDegree<=(j.h x).natDegree:=by
  obtain⟨hv,hn⟩:=Finset.mem_sdiff.mp hx
  have mem:=(u.good x hv).mem
  have d:(f.a z).natDegree<=(f.a x).natDegree:=by
   by_contra! h
   apply hn
   rw[Multiset.mem_toFinset,mem_roots m]
   exact(fe x mem).symm.trans (coeff_eq_zero_of_natDegree_lt h)
  rw[j.ea _ b,j.ea _ mem,natDegree_mul (j.hn z b) j.an,natDegree_mul (j.hn x mem) j.an] at d
  lia
 have l:u.V.card<=L.card+84:=by
  have e:=Finset.card_sdiff_add_card_inter u.V F.roots.toFinset
  have c:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=u.V) (s₂:=F.roots.toFinset))).trans k
  unfold L
  lia
 have:=u.size
 exact⟨L,Finset.sdiff_subset,by lia,g⟩
lemma fvy(u:v.Equiv w)(j:Pin f w g P Az)(G:q=1\/q=2)
  (J:TD.ueG S 84 f.a)
  {z:K}(h0:z=u.z\/z∈u.V)(k:p.Tt z):
  let T:=p.r z*v.t
  let R:=p.r₁*v.t
  ∃U:Finset K,7<=U.card/\R.natDegree<=T.natDegree /\
   ∀x∈U,(u3x (w.M0 z) (w.M1 z) (w.M2 z) (f.a z) (f.H*f.b z) (f.c z)
     (C x*v.V) (T+C x*R)).natDegree<=6*T.natDegree+g.WF:=by
 let T:=p.r z*v.t
 let R:=p.r₁*v.t
 let a (x:K):=z^q+x^q
 have s:Function.Injective a:=by
  intro x y N
  have e:x^q=y^q:=add_left_cancel N
  by_contra n
  exact bUt G n (by unfold gap HE.x;rw[e,CharTwo.add_self_eq_zero])
 have B (x:K):T+C (a x)*R=p.r x*v.t:=by
  unfold T R a HE.Iu.r HE.x
  rw[map_add]
  linear_combination C (z^q)*p.r₁*v.t*CharTwo.two_eq_zero (R:=K[X])
 have o (x:K):C (a x)*v.V=v.u z x:=by
  unfold a HE.Iu.NO.u HE.x
  rw[map_add]
 have W:(p.r z).natDegree=(p.r u.z).natDegree:=by
  obtain e|e:=h0
  ·rw[e]
  exact(u.abl _ e).symm
 have A (x:K)(hx:x∈u.V):(p.r z).natDegree=(p.r x).natDegree:=W.trans (u.abl _ hx)
 obtain⟨L,sub,sz,hh⟩:=lMr u J k.mem
 refine⟨L.image a,by rw[Finset.card_image_of_injective _ s];exact sz,?_,?_⟩
 ·obtain⟨x,hx,y,hy,zx,_⟩:=hJy u J k.mem
  have M:C (a x)≠0:=by
   unfold a
   rw[map_add]
   exact bUt G zx
  by_cases rn:R=0
  ·change R.natDegree<=_
   rw[rn,natDegree_zero]
   exact Nat.zero_le _
  have c:C (a x)*R=p.r x*v.t-T:=by rw[<-B];ring
  have b:=(congrArg natDegree c).le.trans (natDegree_sub_le _ _)
  rw[natDegree_mul M rn,natDegree_C,zero_add,natDegree_mul (u.good x hx).rn v.tn,
    <-A x hx] at b
  change R.natDegree<=T.natDegree
  unfold T at *
  rw[natDegree_mul k.rn v.tn] at b ⊢
  simpa using b
 ·intro l O
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp O
  have m:=sub hx
  have d:=uvy (j.d x (u.good x m).mem).D 0
  rw[<-j.m0 x (u.good x m).mem] at d
  have Q:=(show (w.M0 x).natDegree<=g.WF by simpa only[Fin.val_zero,mul_zero,zero_mul,add_zero,(j.d _ _).weight] using d)
  have h:=hH5 u h0 m k (A _ m) (hh x hx) _ Q
  unfold HE.Iu.con at h
  rw[f9v k.mem,<-A _ m] at h
  change (u3x _ _ _ _ _ _ _ (T+C (a x)*R)).natDegree<=6*T.natDegree+g.WF
  rw[B,o]
  unfold T
  rw[natDegree_mul k.rn v.tn]
  exact h
end
section
lemma lMq(u:v.Equiv w)(c:Pin f w g P Az)(s:q=1\/q=2)
  (O:TD.ueG S 84 f.a)
  {z:K}(h0:z=u.z\/z∈u.V)(h:safe v g z){e:ℕ}(o:SK v z=e):
  (w.M1 z).natDegree+2*wY+e<=g.WF/\(w.M2 z).natDegree+4*wY+3*e<=g.WF:=by
 have hz:p.Tt z:=h0.elim (fun h=>h.symm ▸ u.hz) (u.good z)
 by_cases M:e=0
 ·have l:=uvy (c.d _ hz.mem).D 1
  have m:=uvy (c.d _ hz.mem).D 2
  rw[<-c.m1,(c.d _ hz.mem).weight] at l
  rw[<-c.m2,(c.d _ hz.mem).weight] at m
  simp only[M,mul_zero,add_zero]
  exact⟨l,m⟩
 have A:v.V≠0:=by
  intro k
  simp[SK,k] at o
  omega
 have Q:(p.r z).natDegree=(p.r u.z).natDegree:=by
  obtain e|e:=h0
  ·rw[e]
  exact(u.abl _ e).symm
 have B (x:K)(hx:x∈u.V):(p.r z).natDegree=(p.r x).natDegree:=Q.trans (u.abl _ hx)
 obtain⟨x,hx,y,hy,zx,zy,xy,ax,ay⟩:=hJy u O hz.mem
 let d:=(p.r z).natDegree+v.t.natDegree
 have j(t:K)(ht:t∈u.V):(p.r t*v.t).natDegree=d:=by
  rw[natDegree_mul (u.good t ht).rn v.tn,<-B _ ht]
 have C (x y:K)(n:x≠y):(v.u x y).natDegree=d+wY+e:=by
  rw[(fwF s A n).2]
  unfold SK at o
  unfold d
  lia
 have a:=hBx u c s h0 hx zx hz (B _ hx) A ax h o (by omega)
 have b:=hBx u c s h0 hy zy hz (B _ hy) A ay h o (by omega)
 have G:v.u z x*(p.r y*v.t)+v.u z y*(p.r x*v.t)=p.r z*v.t*v.u y x:=by
  rw[mul_comm (v.u z x),hT1]
 have H:=mul_ne_zero hz.rn v.tn
 have J:=(fwF s A xy.symm).1
 have L:(p.r z*v.t*v.u y x).natDegree=2*d+wY+e:=by
  rw[natDegree_mul H J,natDegree_mul hz.rn v.tn,C _ _ xy.symm]
  unfold d
  lia
 have N:4*(wY+e)<=g.WF:=by
  have:=h.1
  simp only[wY] at *
  lia
 exact mGg N (C _ _ zx) (j _ hx) (C _ _ zy) (j _ hy)
  (G.symm ▸ mul_ne_zero H J) (by rw[G];exact L) a b
def f4q(D:kA)(e:ℕ):Prop:=
 e=0\/∃U:K[X],U≠0/\∀i:Fin 3,
  (U*D.gj i).derivative.natDegree+(wY+e)+2*i.val*(wY+e)<=D.W_F+U.natDegree
lemma i4m(u:v.Equiv w)(j:Pin f w g P Az)(o:q=1\/q=2)
  (x:TD.ueG S 84 f.a)
  {z:K}(hz:z∈S)(h0:z=u.z\/z∈u.V)(h:safe v g z){e:ℕ}(l:SK v z=e):
  f4q (j.d z hz).D e:=by
 by_cases zero:e=0
 ·exact Or.inl zero
 have good:p.Tt z:=h0.elim (fun h=>h.symm ▸ u.hz) (u.good z)
 let T:=p.r z*v.t
 have tn:T≠0:=mul_ne_zero good.rn v.tn
 have m:v.V≠0:=by
  intro n
  unfold SK at l
  rw[n,natDegree_zero] at l
  omega
 have y:v.V.natDegree=T.natDegree+wY+e:=by
  unfold T
  rw[natDegree_mul good.rn v.tn]
  unfold SK at l
  omega
 obtain⟨U,sz,rd,sm⟩:=fvy u j o x h0 good
 obtain⟨p0,p1,p2⟩:=eLC U sz _ _ _ _ _ _ _ _ _ _ sm
 have k:4*(wY+e)<=g.WF:=by
  have:=h.1
  have s:=(j.d z hz).D.hWF_lo
  rw[(j.d z hz).weight] at s
  simp only[wY] at *
  omega
 obtain⟨c,b,a⟩:=fuT _ _ _ _ _ _ _ _ _ _ tn rfl rd m y k p0 p1 p2
 right
 refine⟨T*v.V,mul_ne_zero tn m,?_⟩
 intro i
 rw[natDegree_mul tn m,(j.d z hz).weight]
 rw[j.a z hz] at a
 rw[j.b z hz] at b
 rw[j.c z hz] at c
 fin_cases i
 ·change (T*v.V*(j.d z hz).D.gj 0).derivative.natDegree+(wY+e)+0*(wY+e)<=_
  omega
 ·change (T*v.V*(j.d z hz).D.gj 1).derivative.natDegree+(wY+e)+2*(wY+e)<=_
  omega
 ·change (T*v.V*(j.d z hz).D.gj 2).derivative.natDegree+(wY+e)+4*(wY+e)<=_
  omega
def uj3(D:kA)(e:ℕ):Prop:=
 (D.gj 2).natDegree+4*e+5242874<=D.W_F /\
 (D.gj 1).natDegree+2*e+2+5242874<=2097152+D.W_F /\
 (Mi D 1).natDegree+2*wY+e<=D.W_F/\(Mi D 2).natDegree+4*wY+3*e<=D.W_F/\f4q D e
lemma cxN(u:v.Equiv w)(c:Pin f w g P Az)(l:q=1\/q=2)
  (m:TD.ueG S 84 f.a)
  {z:K}(j:z∈S)(h0:z=u.z\/z∈u.V)(h:safe v g z){e:ℕ}(k:SK v z=e):
  uj3 (c.d z j).D e:=by
 have t:=lMq u c l m h0 h k
 have n:=(c.d z j).D.hWF_lo
 rw[(c.d z j).weight] at n
 unfold uj3
 refine⟨?_,?_,?_,?_,i4m u c l m j h0 h k⟩
 all_goals simp only[<-c.a,<-c.b,<-c.m1,<-c.m2,(c.d z j).weight]
 all_goals obtain⟨a,b⟩:=h;simp only[wY] at *;lia
end
end uez
end HE.Iu.NO
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Hv
open Fl ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
open ub2 ub2.ubr ub2.ubr.HE.Iu.NO.uez
lemma u07{D:kA}{ix:ℕ}(H:uj3 D ix)(i:Fin 3):
  (D.gj i).natDegree+(2*i.val*wY+wY)+2*i.val*ix<=D.W_F+1 /\
  (Mi D i).natDegree+2*i.val*wY+2*i.val*ix<=D.W_F+ix:=by
 obtain⟨a,b,c,d,_⟩:=H
 fin_cases i
 ·have l:=D.uh3 0
  have u:=D.hWF_lo
  have m:=uvy D 0
  simp[wY] at *
  lia
 ·simp[wY] at *
  lia
 ·simp[wY] at *
  lia
lemma ehD{D:kA}{ix:ℕ}(H:uj3 D ix)(i:Fin 3):
  ((D.gj i).natDegree:ℤ)+(2*i.val*wY+wY)+2*i.val*ix<=D.W_F+1 /\
  ((Mi D i).natDegree:ℤ)+2*i.val*wY+2*i.val*ix<=D.W_F+ix:=by
 exact_mod_cast u07 H i
lemma l6p{D:kA}{ix:ℕ}(H:uj3 D ix)
  (i j:Fin 3)(u:K[X])(h:u≠0)(f:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+2*ix<=
   2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY+ix:=by
 let I:=2*i.val*wY
 let J:=2*j.val*wY
 have a:(I:ℤ)=2*(i.val:ℤ)*wY:=by unfold I;push_cast;rfl
 have c:(J:ℤ)=2*(j.val:ℤ)*wY:=by unfold J;push_cast;rfl
 rw[<-a,<-c]
 have k:=(ehD H i).1
 have gj:=(ehD H j).1
 rw[<-a] at k
 rw[<-c] at gj
 rcases H.2.2.2.2 with r | ⟨U,g,d⟩
 ·have o:(D.gj i*D.gj j).derivative≠0:=fun z=>pow_ne_zero _ h (f.trans z)
  have n:(D.gj i*D.gj j).natDegree≠0:=fun z=>o (derivative_of_natDegree_zero z)
  have l:=natDegree_derivative_lt n
  rw[<-f,natDegree_pow] at l
  have m:(D.gj i*D.gj j).natDegree<=(D.gj i).natDegree+(D.gj j).natDegree:=natDegree_mul_le
  omega
 have w (i:Fin 3):((U*D.gj i).derivative.natDegree:ℤ)+(wY+ix)+
   2*(i.val:ℤ)*(wY+ix)<=D.W_F+U.natDegree:=by exact_mod_cast d i
 have p:=w i
 have q:=w j
 rw[mul_add,<-a] at p
 rw[mul_add,<-c] at q
 have e:U*u^2=D.gj i*(U*D.gj j).derivative+D.gj j*(U*D.gj i).derivative:=by
  simp only[f,derivative_mul]
  linear_combination -(D.gj i*D.gj j*U.derivative)*CharTwo.two_eq_zero (R:=K[X])
 have b:=(congrArg natDegree e).le.trans ((natDegree_add_le _ _).trans
  (max_le_max natDegree_mul_le natDegree_mul_le))
 rw[natDegree_mul g (pow_ne_zero _ h),natDegree_pow] at b
 omega
lemma hCg{D:kA}(S:pX D){ix:ℕ}(H:uj3 D ix)
  (i j:Fin 3)(u:K[X])(q:u≠0)(p:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+max 0 (jO (Ec S)-wY)<=
   2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY+ix:=by
 let w:=wY
 let I:=2*i.val*w
 let J:=2*j.val*w
 change 2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+max 0 (jO (Ec S)-w)<=
  2*(D.W_F:ℤ)+1-(2*(i.val:ℤ)*w)-(2*(j.val:ℤ)*w)-2*w+ix
 have e:(I:ℤ)=2*(i.val:ℤ)*w:=by unfold I;push_cast;rfl
 have f:(J:ℤ)=2*(j.val:ℤ)*w:=by unfold J;push_cast;rfl
 rw[<-e,<-f]
 have k:=ehD H i
 have gj:=ehD H j
 change ((D.gj i).natDegree:ℤ)+(2*i.val*w+w)+2*i.val*ix<=D.W_F+1 /\
  ((Mi D i).natDegree:ℤ)+2*i.val*w+2*i.val*ix<=D.W_F+ix at k
 change ((D.gj j).natDegree:ℤ)+(2*j.val*w+w)+2*j.val*ix<=D.W_F+1 /\
  ((Mi D j).natDegree:ℤ)+2*j.val*w+2*j.val*ix<=D.W_F+ix at gj
 rw[<-e] at k
 rw[<-f] at gj
 have n:2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix<=2*(D.W_F:ℤ)+1-I-J-2*w:=by
  have s:(D.gj i*D.gj j).derivative≠0:=fun z=>pow_ne_zero _ q (p.trans z)
  have r:(D.gj i*D.gj j).natDegree≠0:=fun z=>s (derivative_of_natDegree_zero z)
  have l:=natDegree_derivative_lt r
  rw[<-p,natDegree_pow] at l
  have m:(D.gj i*D.gj j).natDegree<=(D.gj i).natDegree+(D.gj j).natDegree:=natDegree_mul_le
  omega
 by_cases o:w< jO (Ec S)
 ·have t:Ec S≠0:=fun z=>by
   rw[z,show jO (0:E)=0 by simp[jO]] at o
   omega
  let a:=Mi D i
  let c:=Mi D j
  have v:(a.natDegree:ℤ)+(I:ℤ)+2*(i.val:ℤ)*ix<=D.W_F+ix:=k.2
  have x:(c.natDegree:ℤ)+(J:ℤ)+2*(j.val:ℤ)*ix<=D.W_F+ix:=gj.2
  have d:=uy7 S i j
  change ji (D.gj i*D.gj j).derivative*Ec S=
   ji (D.gj i*c+D.gj j*a) at d
  rw[<-p,map_pow] at d
  have g:=congrArg jO d
  rw[EU (pow_ne_zero _ (nz _ q)) t,El (nz _ q),
   spatialDegree_algebraMap,spatialDegree_algebraMap] at g
  have h:((D.gj i*c+D.gj j*a).natDegree:ℤ)<=
    max (((D.gj i).natDegree:ℤ)+c.natDegree) (((D.gj j).natDegree:ℤ)+a.natDegree):=by
   exact_mod_cast (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  have b:(max (((D.gj i).natDegree:ℤ)+c.natDegree)
    (((D.gj j).natDegree:ℤ)+a.natDegree))<=2*(D.W_F:ℤ)+1-I-J-w+ix-2*(i.val:ℤ)*ix-2*(j.val:ℤ)*ix:=
   max_le (by omega) (by omega)
  rw[max_eq_right (by omega)]
  omega
 ·rw[max_eq_left (by omega),add_zero]
  omega
lemma hCh{D:kA}(S:pX D){ix:ℕ}(H:uj3 D ix)
  (i j:Fin 3)(u:K[X])(b:u≠0)(a:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+max (2*(ix:ℤ)) (max 0 (jO (Ec S)-wY))<=
   2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY+ix:=by
 rw[<-max_add_add_left]
 exact max_le (l6p H i j u b a) (hCg S H i j u b a)
