import ProximityPrize.SubmissionBinaryLower.AuxTangent64
set_option Elab.async false

set_option linter.all false
section
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
def zShared60 (e:ℕ):ℝ:=if e=13 then 17/4 else if e=14 then 659/100 else 172/25
namespace Outside
-- surcharge70 applies only to the unmarked-site estimate.
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
/-- The net order after removing both vertical factors is V-k.
The opposite shifts in the resultant account for the factor on the right. -/
theorem fee68 {n z bound credit:ℝ} (pos:0<n) (r:ℕ) (nc:0≤credit)
  (ze:(z=zFlex60 e ∧ bound=(if e=13 then 24 else 28)) ∨
      (z=zFlex60 e ∧ bound=(if e=13 then 19 else if e=14 then 14 else 27) ∧ (e=14 → (r:ℝ)≤(100000/441009)*credit)) ∨
      (z=zShared60 e ∧ bound=(if e=13 then 1/2 else 31/2)))
  (lo:13≤e) (hi:e≤15) {a b K R S:ℝ} (V k:ℕ)
  (te:a=b+n*c) (sp:v=0∨r=0)
  (net:V+2*t+r=3*c+2*v+k)
  (rt:S+(c:ℝ)*e+4*r=R+4*k)
  (p:6*(z/n)*(b+n*((V:ℝ)/3))≤ S+(V:ℝ)/3*e+3*(z/n)^2*K):
  6*(z/n)*a+recovery60 e*v-R-3*(z/n)^2*K+(if e=13∧bound=19 then 8 else if e=14∧bound=14∧t=0 then 8 else 0)*(v:ℝ)≤bound*c+(if e=13∧bound=19 then 17 else (if e=13 then 16 else 19))*t+credit:=by
 have h:6*(z/n)*(b+n*((V:ℝ)/3))=6*(z/n)*a-6*z*c+2*z*V:=by
  rw[te];field_simp;ring
 rw[h] at p
 have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
 have vp:0≤(v:ℝ):=by positivity
 have tp:0≤(t:ℝ):=by positivity
 have cp:0≤(c:ℝ):=by positivity
 have vp':0≤(V:ℝ):=by positivity
 have kp:0≤(k:ℝ):=by positivity
 rcases ze with ⟨rfl,rfl⟩|⟨rfl,rfl,lead⟩|⟨rfl,rfl⟩
 all_goals
  first
  | have ok14:(if e=14 then (r:ℝ) else 0)≤(100000/441009)*credit:=by
     split
     ·rename_i eq; exact lead eq
     linarith only[nc]
  | have ok14:0≤(100000/441009)*credit:=by linarith only[nc]
 all_goals
  rcases sp with sp|sp
  ·have h0:(v:ℝ)=0:=by exact_mod_cast sp
   interval_cases e <;>norm_num[recovery60,zFlex60,zShared60] at p rt ok14 ⊢<;>
     (try split)<;>(try have xt : (t:ℝ)=0 := by exact_mod_cast (by assumption:t=0))<;>
     linarith
  have h0:(r:ℝ)=0:=by exact_mod_cast sp
  interval_cases e <;>norm_num[recovery60,zFlex60,zShared60] at p rt ok14 ⊢<;>
     (try split)<;>(try have xt : (t:ℝ)=0 := by exact_mod_cast (by assumption:t=0))<;>
    linarith

theorem billed68 [Fintype I] [Infinite L] {z bound rate credit:ℝ} (pos:0< Fintype.card I) (nc:0≤credit)
  (ze:(((z=zFlex60 e ∧ bound=(if e=13 then 24 else 28)) ∨
      (z=zFlex60 e ∧ bound=(if e=13 then 19 else if e=14 then 14 else 27) ∧ (e=14 → ∀r:ℕ, C (X^r)∣B → (r:ℝ)≤(100000/441009)*credit)) ∨
      (z=zShared60 e ∧ bound=(if e=13 then 1/2 else 31/2))) ∧ rate=recovery60 e) ∨ (e=14 ∧ z=14/3 ∧ bound=2 ∧ rate=28/3)) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+rate*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13∧bound=19 then 8 else if e=14∧bound=14∧t=0 then 8 else 0)*(v:ℝ)≤bound*c+(if e=13∧bound=19 then 17 else (if e=13 then 16 else 19))*t+credit:=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  have bn:B≠0:=by intro e0;rw[e0] at rn;simp at rn
  obtain ⟨r,G,fac,pr⟩:=primitiveFactor bn
  have sp:v=0∨r=0:=by
   by_cases hv:v=0
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree≤e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have rn0:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  let V:=3*c+2*v-(2*t+r)
  let k:=2*t+r-(3*c+2*v)
  have net:V+2*t+r=3*c+2*v+k:=by unfold V k;omega
  have re:Repair h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   ·intro pos
    rw[show k=0 by unfold V at pos;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,formC G e (P i) (Q i) (X^r),←mul_assoc,←pow_add] at g
   rw[formC]
   have cancel:X^(2*t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left cancel).mp
   rw[←pow_add,mul_left_comm]
   change X^(2*t+r+(3*b i+V))∣X^k*(X^(2*t+r)*form G e (P i) (Q i))
   have ii:2*t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[eq];omega
   rw[ii,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,←pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) rn0
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs rn0 k).2;omega)
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast pos
  rcases ze with ⟨ze,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  ·apply fee68 (n:=n) (b:=∑i,(b i:ℝ)) np r nc _ lo hi V k te sp net cost q
   rcases ze with z0|⟨z0,bd0,pay⟩|z0
   ·exact .inl z0
   ·exact .inr (.inl ⟨z0,bd0,fun eq=>pay eq r ⟨G,fac⟩⟩)
   exact .inr (.inr z0)
  rw[if_neg (by norm_num : ¬((14:ℕ)=13 ∧ (2:ℝ)=19)),
     if_neg (by norm_num : ¬((14:ℕ)=14 ∧ (2:ℝ)=14 ∧ t=0)),zero_mul,add_zero]
  apply le_trans _ (le_add_of_nonneg_right nc)
  rw[if_neg (by decide:¬(14:ℕ)=13)]
  have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
  have h:6*((14/3)/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*((14/3)/n)*(∑i,(a i:ℝ))-28*c+28/3*V:=by rw[te];field_simp;ring
  rw[h] at q
  norm_num at q cost
  rcases sp with sp|sp
  ·subst v
   norm_num at q sum ⊢
   linarith only[q,cost,sum,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) V]
  subst r
  norm_num at cost sum ⊢
  linarith only[Nat.cast_nonneg (α:=ℝ) t,q,cost,sum,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) k]
theorem billed70 [Fintype I] [Infinite L] {z bound rate:ℝ} (pos:0< Fintype.card I)
  (ze:e=14 ∧ ((z=4 ∧ bound=0 ∧ rate=20/3) ∨ (z=14/3 ∧ bound=2 ∧ rate=28/3))) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+rate*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤bound*c+28/3*t:=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  have bn:B≠0:=by intro e0;rw[e0] at rn;simp at rn
  obtain ⟨r,G,fac,pr⟩:=primitiveFactor bn
  have sp:v=0∨r=0:=by
   by_cases hv:v=0
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree≤e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have rn0:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  let V:=3*c+2*v-(2*t+r)
  let k:=2*t+r-(3*c+2*v)
  have net:V+2*t+r=3*c+2*v+k:=by unfold V k;omega
  have re:Repair h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   ·intro pos
    rw[show k=0 by unfold V at pos;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,formC G e (P i) (Q i) (X^r),←mul_assoc,←pow_add] at g
   rw[formC]
   have cancel:X^(2*t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left cancel).mp
   rw[←pow_add,mul_left_comm]
   change X^(2*t+r+(3*b i+V))∣X^k*(X^(2*t+r)*form G e (P i) (Q i))
   have ii:2*t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[eq];omega
   rw[ii,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,←pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) rn0
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs rn0 k).2;omega)
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast pos
  rcases ze with ⟨rfl,mode⟩
  have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
  have vl:(V:ℝ)≤3*c+2*v:=by exact_mod_cast (by unfold V;omega:V≤3*c+2*v)
  have tp:0≤(t:ℝ):=by positivity
  have vp:0≤(v:ℝ):=by positivity
  rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  ·have h:6*(4/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
     6*(4/n)*(∑i,(a i:ℝ))-24*c+8*V:=by rw[te];field_simp;ring
   rw[h] at q
   norm_num at q cost ⊢
   linarith only[q,cost,sum,vl,tp,vp]
  have h:6*((14/3)/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*((14/3)/n)*(∑i,(a i:ℝ))-28*c+28/3*V:=by rw[te];field_simp;ring
  rw[h] at q
  norm_num at q cost
  rcases sp with sp|sp
  ·subst v
   norm_num at q sum ⊢
   linarith only[q,cost,sum,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) V]
  subst r
  norm_num at cost sum ⊢
  linarith only[Nat.cast_nonneg (α:=ℝ) t,q,cost,sum,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) k]
theorem billed65 [Fintype I] [Infinite L] {z bound rate:ℝ} (pos:0< Fintype.card I)
  (ze:(((z=zFlex60 e ∧ bound=(if e=13 then 24 else 28)) ∨
      (z=zShared60 e ∧ bound=(if e=13 then 1/2 else 31/2))) ∧ rate=recovery60 e) ∨ (e=14 ∧ z=14/3 ∧ bound=2 ∧ rate=28/3)) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+rate*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤bound*c+(if e=13 then 16 else 19)*t:=by
  apply le_trans _ (le_of_eq (add_zero _))
  have k:=billed68 pos (le_refl (0:ℝ)) (ze.imp_left (fun h=>⟨h.1.imp_right Or.inr,h.2⟩)) lo hi hd bd rn hn vp qn pq fn raw
  have eb:¬(e=13∧bound=19):=by
   rcases ze with ⟨⟨_,rfl⟩|⟨_,rfl⟩,_⟩|⟨rfl,_⟩ <;>intro h <;>norm_num [h.1] at h
  have ef:¬(e=14∧bound=14∧t=0):=by
   rcases ze with ⟨⟨_,rfl⟩|⟨_,rfl⟩,_⟩|⟨rfl,_,rfl,_⟩ <;>intro h <;>norm_num [h.1] at h
  simpa only [if_neg eb,if_neg ef,zero_mul,add_zero] using k
theorem billed63 [Fintype I] [Infinite L] {z bound:ℝ} (pos:0< Fintype.card I)
  (ze:(z=zFlex60 e ∧ bound=(if e=13 then 24 else 28)) ∨
      (z=zShared60 e ∧ bound=(if e=13 then 1/2 else 31/2))) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤bound*c+(if e=13 then 16 else 19)*t:=by
  exact billed65 pos (.inl ⟨ze,rfl⟩) lo hi hd bd rn hn vp qn pq fn raw
end
end Outside
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
