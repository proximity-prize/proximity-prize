import ProximityPrize.SubmissionBinaryLower.AuxTangent64
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]{I:Type}
def uzk(e:ℕ):ℝ:=if e=13 then 17/4 else if e=14 then 20/3 else 172/25
namespace aG5
variable {h B:L[X][X]}{e c v t:ℕ}{P Q:I->L[X]}
section
lemma glF{n z bound OT:ℝ}(q:0<n)(r:ℕ)(j:0<=OT)
  (ze:(z=UT e/\bound=(if e=13 then 24 else 28)) \/
      (z=UT e/\bound=(if e=13 then 19 else if e=14 then 68/5 else 27)/\(e=14->(r:ℝ)<=(500/2317)*OT)) \/
      (z=uzk e/\bound=(if e=13 then 1/2 else 31/2)))
  (C:13<=e)(A:e<=15){a b K R S:ℝ}(V k:ℕ)
  (u:a=b+n*c)(sp:v=0\/r=0)
  (g:V+2*t+r=3*c+2*v+k)
  (l:S+(c:ℝ)*e+4*r=R+4*k)
  (p:6*(z/n)*(b+n*((V:ℝ)/3))<=S+(V:ℝ)/3*e+3*(z/n)^2*K):
  6*(z/n)*a+uhc e*v-R-3*(z/n)^2*K+(if e=13/\bound=19 then 8 else if e=14/\bound=68/5/\t=0 then 8 else 0)*(v:ℝ)<=bound*c+(if e=13/\bound=19 then 17 else (if e=13 then 10 else 19))*t+OT:=by
 have h:6*(z/n)*(b+n*((V:ℝ)/3))=6*(z/n)*a-6*z*c+2*z*V:=by
  rw[u];field_simp;ring
 rw[h] at p
 have s:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast g
 have E:0<=(v:ℝ):=by positivity
 have D:0<=(t:ℝ):=by positivity
 have y:0<=(c:ℝ):=by positivity
 have w:0<=(V:ℝ):=by positivity
 have B:0<=(k:ℝ):=by positivity
 rcases ze with ⟨rfl,rfl⟩|⟨rfl,rfl,f⟩|⟨rfl,rfl⟩
 all_goals
  first
  | have d:(if e=14 then (r:ℝ) else 0)<=(500/2317)*OT:=by
     split
     ·rename_i m;exact f m
     linarith only[j]
  | have d:0<=(500/2317)*OT:=by linarith only[j]
 all_goals
  rcases sp with sp|sp
  ·have o:(v:ℝ)=0:=by exact_mod_cast sp
   interval_cases e<;>norm_num[uhc,UT,uzk] at p l d ⊢<;>
     (try split)<;>(try have x:(t:ℝ)=0:=by exact_mod_cast (by assumption:t=0))<;>
     linarith
  have o:(r:ℝ)=0:=by exact_mod_cast sp
  interval_cases e<;>norm_num[uhc,UT,uzk] at p l d ⊢<;>
     (try split)<;>(try have x:(t:ℝ)=0:=by exact_mod_cast (by assumption:t=0))<;>
    linarith
lemma hFi[Fintype I] [Infinite L]{z bound rate OT:ℝ}(p:0< Fintype.card I)(O:0<=OT)
  (ze:(((z=UT e/\bound=(if e=13 then 24 else 28)) \/
      (z=UT e/\bound=(if e=13 then 19 else if e=14 then 68/5 else 27)/\(e=14 -> ∀r:ℕ,C (X^r)∣B->(r:ℝ)<=(500/2317)*OT)) \/
      (z=uzk e/\bound=(if e=13 then 1/2 else 31/2)))/\rate=uhc e)\/(e=14/\z=14/3/\bound=2/\rate=28/3))(lo:13<=e)(W:e<=15)(J:(C (X^c)*h).natDegree=4)(bd:B.natDegree<=e)
  (y:resultant (C (X^c)*h) B 4 e≠0)(K:h.map (evalRingHom 0)≠0)
  (vp:0< v->B.map (evalRingHom 0)≠0)(qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (H:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=aoi a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+rate*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13/\bound=19 then 8 else if e=14/\bound=68/5/\t=0 then 8 else 0)*(v:ℝ)<=bound*c+(if e=13/\bound=19 then 17 else (if e=13 then 10 else 19))*t+OT:=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have u (i:I):a i=b i+c:=(charge h _ _ _ _ (H i)).2
  have S:B≠0:=by intro T;rw[T] at y;simp at y
  obtain⟨r,G,fac,pr⟩:=aSB S
  have A:v=0\/r=0:=by
   by_cases F:v=0
   ·exact .inl F
   right
   by_contra N
   apply vp (by omega)
   simp[fac,N]
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have U:G.natDegree<=e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have s:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at y
   exact right_ne_zero_of_mul y
  let V:=3*c+2*v-(2*t+r)
  let k:=2*t+r-(3*c+2*v)
  have w:V+2*t+r=3*c+2*v+k:=by unfold V k;omega
  have re:aCt h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans U,(costs s _).1,Or.inl K,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (H i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at K;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at J
    exact J
   ·intro p
    rw[show k=0 by unfold V at p;unfold k;omega,pow_zero,C_1,one_mul]
    exact⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,bNC G e (P i) (Q i) (X^r),<-mul_assoc,<-pow_add] at g
   rw[bNC]
   have l:X^(2*t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply(mul_dvd_mul_iff_left l).mp
   rw[<-pow_add,mul_left_comm]
   change X^(2*t+r+(3*b i+V))∣X^k*(X^(2*t+r)*form G e (P i) (Q i))
   have ii:2*t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[u];omega
   rw[ii,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0<=M i:=by
   change _<=3*a i+2*v+2*0
   rw[u];unfold V;omega
  have q:=re.aY0 m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have d:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have N:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,<-pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) s
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs s k).2;omega)
  have R:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[u,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast p
  rcases ze with ⟨ze,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  ·apply glF (n:=n) (b:=∑i,(b i:ℝ)) np r O _ lo W V k R A w d q
   rcases ze with x|⟨x,D,E⟩|x
   ·exact .inl x
   ·exact .inr (.inl ⟨x,D,fun u=>E u r ⟨G,fac⟩⟩)
   exact .inr (.inr x)
  rw[if_neg (by norm_num: ¬((14:ℕ)=13/\(2:ℝ)=19)),
     if_neg (by norm_num: ¬((14:ℕ)=14/\(2:ℝ)=68/5/\t=0)),zero_mul,add_zero]
  apply le_trans _ (le_add_of_nonneg_right O)
  rw[if_neg (by decide:¬(14:ℕ)=13)]
  have o:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast w
  have h:6*((14/3)/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*((14/3)/n)*(∑i,(a i:ℝ))-28*c+28/3*V:=by rw[R];field_simp;ring
  rw[h] at q
  norm_num at q d
  rcases A with A|A
  ·subst v
   norm_num at q o ⊢
   linarith only[q,d,o,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) V]
  subst r
  norm_num at d o ⊢
  linarith only[Nat.cast_nonneg (α:=ℝ) t,q,d,o,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) k]
lemma hFj[Fintype I] [Infinite L]{z bound rate:ℝ}(o:0< Fintype.card I)
  (ze:e=14/\((z=4/\bound=0/\rate=20/3)\/(z=13/3/\bound=0/\rate=8)))(lo:13<=e)(hi:e<=15)(E:(C (X^c)*h).natDegree=4)(bd:B.natDegree<=e)
  (w:resultant (C (X^c)*h) B 4 e≠0)(H:h.map (evalRingHom 0)≠0)
  (A:0< v->B.map (evalRingHom 0)≠0)(F:∀i,Q i≠0)
  (W:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (D:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=aoi a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+rate*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    <=bound*c+4*t:=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have x (i:I):a i=b i+c:=(charge h _ _ _ _ (D i)).2
  have N:B≠0:=by intro O;rw[O] at w;simp at w
  obtain⟨r,G,fac,pr⟩:=aSB N
  have sp:v=0\/r=0:=by
   by_cases S:v=0
   ·exact .inl S
   right
   by_contra J
   apply A (by omega)
   simp[fac,J]
  have U:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have R:G.natDegree<=e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) U,natDegree_C,zero_add] at bd
   exact bd
  have p:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at w
   exact right_ne_zero_of_mul w
  let V:=3*c+2*v-(t+r)
  let k:=t+r-(3*c+2*v)
  have y:V+t+r=3*c+2*v+k:=by unfold V k;omega
  have re:aCt h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans R,(costs p _).1,Or.inl H,?_,
    F,W,fun i=>(charge _ _ _ _ _ (D i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at H;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at E
    exact E
   ·intro o
    rw[show k=0 by unfold V at o;unfold k;omega,pow_zero,C_1,one_mul]
    exact⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,bNC G e (P i) (Q i) (X^r),<-mul_assoc,<-pow_add] at g
   rw[bNC]
   have l:X^(t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply(mul_dvd_mul_iff_left l).mp
   rw[<-pow_add,mul_left_comm]
   change X^(t+r+(3*b i+V))∣X^k*(X^(t+r)*form G e (P i) (Q i))
   have T:t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[x];omega
   rw[T,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0<=M i:=by
   change _<=3*a i+2*v+2*0
   rw[x];unfold V;omega
  have q:=re.aY0 m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have d:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have J:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,<-pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) p
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs p k).2;omega)
  have K:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[x,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast o
  rcases ze with ⟨rfl,s⟩
  have u:(V:ℝ)+t+r=3*c+2*v+k:=by exact_mod_cast y
  have vl:(V:ℝ)<=3*c+2*v:=by exact_mod_cast (by unfold V;omega:V<=3*c+2*v)
  have tp:0<=(t:ℝ):=by positivity
  have A:0<=(v:ℝ):=by positivity
  rcases s with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  ·have h:6*(4/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
     6*(4/n)*(∑i,(a i:ℝ))-24*c+8*V:=by rw[K];field_simp;ring
   rw[h] at q
   norm_num at q d ⊢
   linarith only[q,d,u,vl,tp,A]
  have h:6*((13/3)/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*((13/3)/n)*(∑i,(a i:ℝ))-26*c+26/3*V:=by rw[K];field_simp;ring
  rw[h] at q
  norm_num at q d
  norm_num at ⊢
  linarith only[q,d,u]
lemma ljh[Fintype I] [Infinite L]{z bound rate:ℝ}(b:0< Fintype.card I)
  (ze:(((z=UT e/\bound=(if e=13 then 24 else 28)) \/
      (z=uzk e/\bound=(if e=13 then 1/2 else 31/2)))/\rate=uhc e)\/(e=14/\z=14/3/\bound=2/\rate=28/3))(p:13<=e)(m:e<=15)(l:(C (X^c)*h).natDegree=4)(bd:B.natDegree<=e)
  (s:resultant (C (X^c)*h) B 4 e≠0)(o:h.map (evalRingHom 0)≠0)
  (u:0< v->B.map (evalRingHom 0)≠0)(r:∀i,Q i≠0)
  (q:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (g:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=aoi a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+rate*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    <=bound*c+(if e=13 then 10 else 19)*t:=by
  apply le_trans _ (le_of_eq (add_zero _))
  have k:=hFi b (le_refl (0:ℝ)) (ze.imp_left (fun h=>⟨h.1.imp_right Or.inr,h.2⟩)) p m l bd s o u r q g raw
  have d:¬(e=13/\bound=19):=by
   rcases ze with ⟨⟨_,rfl⟩|⟨_,rfl⟩,_⟩|⟨rfl,_⟩<;>intro h<;>norm_num[h.1] at h
  have f:¬(e=14/\bound=68/5/\t=0):=by
   rcases ze with ⟨⟨_,rfl⟩|⟨_,rfl⟩,_⟩|⟨rfl,_,rfl,_⟩<;>intro h<;>norm_num[h.1] at h
  simpa only[if_neg d,if_neg f,zero_mul,add_zero] using k
lemma ljg[Fintype I] [Infinite L]{z bound:ℝ}(b:0< Fintype.card I)
  (ze:(z=UT e/\bound=(if e=13 then 24 else 28)) \/
      (z=uzk e/\bound=(if e=13 then 1/2 else 31/2)))(l:13<=e)(g:e<=15)(f:(C (X^c)*h).natDegree=4)(bd:B.natDegree<=e)
  (p:resultant (C (X^c)*h) B 4 e≠0)(k:h.map (evalRingHom 0)≠0)
  (q:0< v->B.map (evalRingHom 0)≠0)(o:∀i,Q i≠0)
  (m:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (d:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=aoi a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    <=bound*c+(if e=13 then 10 else 19)*t:=by
  exact ljh b (.inl ⟨ze,rfl⟩) l g f bd p k q o m d raw
