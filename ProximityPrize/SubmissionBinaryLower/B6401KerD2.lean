import ProximityPrize.SubmissionBinaryLower.WeightedDegree67
import Mathlib.FieldTheory.SplittingField.Construction
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb ucn
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section GlobalBounds
variable {F:Type*} [Field F]
lemma u8C (x0 y0:F)(f:BiPoly F)(a m:ℕ)(b:f.natDegree=a)(j:biMultGE x0 y0 f m) :
  (X-C x0) ^ (m-a)∣f.leadingCoeff:=by
 have e:(shiftBi x0 y0 f).coeff a=f.leadingCoeff.comp (C x0+X):=by
  unfold shiftBi
  have c:(f.map (Polynomial.compRingHom (C x0+X))).natDegree<=a :=
   Polynomial.natDegree_map_le.trans (le_of_eq b)
  have d:∀ (p:BiPoly F) (n:ℕ),p.natDegree<=n ->
    (p.comp (C (C y0)+X)).coeff n=p.coeff n:=by
   intro p n hpn
   conv_lhs=>rw[p.as_sum_range' (n+1) (by omega)]
   rw[Polynomial.sum_comp,udi];rw[Finset.sum_eq_single n]
   .rw[monomial_comp,coeff_C_mul,add_comm,add_pow,udi,Finset.sum_eq_single n]
    .simp[coeff_X_pow,Nat.choose_self]
    .intro l hl hne
     have:X ^ l*(C (C y0):BiPoly F) ^ (n-l)*(Nat.choose n l:BiPoly F) =
       C (C (y0 ^ (n-l)*(Nat.choose n l:F)))*X ^ l:=by
      simp only[map_mul,map_pow,map_natCast];ring
     rw[this,coeff_C_mul_X_pow,if_neg hne.symm]
    .intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
   .intro k hk hne
    have r:k<n:=by have:=Finset.mem_range.mp hk;omega
    rw[monomial_comp,coeff_C_mul]
    have o:((C (C y0)+X:BiPoly F) ^ k).natDegree<=k:=by
     refine Polynomial.natDegree_pow_le.trans ?_
     have:(C (C y0)+X:BiPoly F).natDegree<=1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[this]
    rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=(C (C y0)+X:BiPoly F) ^ k) (by omega),mul_zero]
   .intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
  rw[d _ a c,Polynomial.coeff_map,Polynomial.leadingCoeff,b];rfl
 have g:X ^ (m-a)∣f.leadingCoeff.comp (C x0+X):=by
  rw[<- e,X_pow_dvd_iff];intro i hi;exact j i a (by omega)
 rcases g with ⟨q,hq⟩;refine ⟨q.comp (X-C x0),?_⟩;have hcomp:=congrArg (fun p:Polynomial F=>p.comp (X-C x0)) hq
 simp only[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
  Polynomial.mul_comp,Polynomial.pow_comp] at hcomp
 have h1:C x0+(X-C x0)=X:=by ring
 rw[h1,Polynomial.comp_X] at hcomp;exact hcomp
lemma X_sub_C_pow_dvd_of_comp_shift (x0:F)(p:Polynomial F)(m:ℕ)(h:X ^ m∣p.comp (C x0+X)):(X-C x0) ^ m∣p:=by
 rcases h with ⟨q,hq⟩;refine ⟨q.comp (X-C x0),?_⟩;have a:=congrArg (fun r:Polynomial F=>r.comp (X-C x0)) hq
 simp only[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
  Polynomial.mul_comp,Polynomial.pow_comp] at a
 rw[show C x0+(X-C x0)=X by ring,Polynomial.comp_X] at a
 exact a
lemma urX (wY h l b a:ℕ)(f g:BiPoly F)(w:wdegBi wY f<=h)(x:wdegBi wY g<=l)(ab:f.natDegree<=b)(ac:g.natDegree<=a) :
  (Polynomial.resultant f g b a).natDegree<=a*h+b*l-b*a*wY:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _=>?_
 rw[Units.smul_def,zsmul_eq_mul]
 refine (Polynomial.natDegree_mul_le).trans ?_
 have t:((↑(Equiv.Perm.sign σ):ℤ):Polynomial F).natDegree=0:=by
  rw[<- Polynomial.C_eq_intCast];exact Polynomial.natDegree_C _
 rw[t,zero_add]
 by_cases n:∃ j:Fin (b+a),Polynomial.sylvester f g b a (σ j) j=0
 .obtain ⟨j,hj⟩:=n
  rw[Finset.prod_eq_zero (f:=fun i=>Polynomial.sylvester f g b a (σ i) i) (Finset.mem_univ j) hj,
   Polynomial.natDegree_zero];exact Nat.zero_le _
 .push Not at n
  let e:Fin b -> ℕ:=fun r'=>(σ (Fin.castAdd a r')).val-r'.val
  let d:Fin a -> ℕ:=fun r=>(σ (Fin.natAdd b r)).val-r.val
  have m :
   (∀ r':Fin b,r'.val<=(σ (Fin.castAdd a r')).val /\
    (σ (Fin.castAdd a r')).val <= r'.val+a /\
    Polynomial.sylvester f g b a (σ (Fin.castAdd a r')) (Fin.castAdd a r')=g.coeff (e r')) /\
   (∀ r:Fin a,r.val<=(σ (Fin.natAdd b r)).val /\
    (σ (Fin.natAdd b r)).val <= r.val+b /\
    Polynomial.sylvester f g b a (σ (Fin.natAdd b r)) (Fin.natAdd b r)=f.coeff (d r)):=by
   constructor
   .intro r';have c:=n (Fin.castAdd a r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at c ⊢
    split_ifs at c ⊢ with hc;· exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl c
   .intro r;have c:=n (Fin.natAdd b r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at c ⊢
    split_ifs at c ⊢ with hc;· exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl c
  have v:(∑ r:Fin a,d r)+(∑ r':Fin b,e r')=b*a:=by
   have p : ∑ k:Fin (b+a),(σ k).val = ∑ k:Fin (b+a),k.val :=
    Equiv.sum_comp σ (fun k:Fin (b+a)=>k.val)
   rw[Fin.sum_univ_add,Fin.sum_univ_add] at p
   have hG:(∑ r':Fin b,e r')+(∑ r':Fin b,r'.val) = ∑ r':Fin b,(σ (Fin.castAdd a r')).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r' _
    have:=(m.1 r').1;dsimp[e];omega
   have hF:(∑ r:Fin a,d r)+(∑ r:Fin a,r.val) = ∑ r:Fin a,(σ (Fin.natAdd b r)).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have:=(m.2 r).1;dsimp[d];omega
   have aa : ∑ r:Fin a,(Fin.natAdd b r).val=a*b + ∑ r:Fin a,r.val:=by
    simp only[Fin.val_natAdd,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,smul_eq_mul]
   have y:a*b=b*a:=mul_comm a b
   simp only[Fin.val_castAdd] at p
   omega
  have s:∀ r':Fin b,(g.coeff (e r')).natDegree+e r' * wY<=l:=fun r'=>by
   have c:g.coeff (e r')≠0:=by rw[<- (m.1 r').2.2];exact n (Fin.castAdd a r')
   have o:=Polynomial.leadingCoeff_ne_zero.mpr c
   exact (uoe wY l g).mp x (e r') _ o
  have q:∀ r:Fin a,(f.coeff (d r)).natDegree+d r*wY<=h:=fun r=>by
   have c:f.coeff (d r)≠0:=by rw[<- (m.2 r).2.2];exact n (Fin.natAdd b r)
   have o:=Polynomial.leadingCoeff_ne_zero.mpr c
   exact (uoe wY h f).mp w (d r) _ o
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw[Fin.sum_univ_add]
  have ad:(∑ r':Fin b,(Polynomial.sylvester f g b a (σ (Fin.castAdd a r')) (Fin.castAdd a r')).natDegree) +
    (∑ r':Fin b,e r')*wY<=b*l:=by
   rw[Finset.sum_mul,<- Finset.sum_add_distrib]
   calc
    ∑ r':Fin b,((Polynomial.sylvester f g b a (σ (Fin.castAdd a r')) (Fin.castAdd a r')).natDegree+e r' * wY)
     <= ∑ _:Fin b,l:=Finset.sum_le_sum fun r' _=>by rw[(m.1 r').2.2];exact s r'
    _=b*l:=by simp
  have ae:(∑ r:Fin a,(Polynomial.sylvester f g b a (σ (Fin.natAdd b r)) (Fin.natAdd b r)).natDegree) +
    (∑ r:Fin a,d r)*wY<=a*h:=by
   rw[Finset.sum_mul,<- Finset.sum_add_distrib]
   calc
    ∑ r:Fin a,((Polynomial.sylvester f g b a (σ (Fin.natAdd b r)) (Fin.natAdd b r)).natDegree+d r*wY)
     <= ∑ _:Fin a,h:=Finset.sum_le_sum fun r _=>by rw[(m.2 r).2.2];exact q r
    _=a*h:=by simp
  have z:(∑ r:Fin a,d r)*wY+(∑ r':Fin b,e r')*wY=b*a*wY:=by
   rw[<- add_mul,v]
  omega
lemma uxL {ι:Type*} [DecidableEq ι](x:ι ↪ F)(S:Finset ι)(R:Polynomial F)(e:R≠0)(m:ι -> ℕ)(c:∀ i∈S,(X-C (x i)) ^ m i∣R) :
  ∑ i∈S,m i<=R.natDegree:=by
 have a:(∏ i∈S,(X-C (x i)) ^ m i)∣R:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ hij
   apply IsCoprime.pow
   have d:x j-x i≠0:=sub_ne_zero.mpr (fun h=>hij (x.injective h.symm))
   refine ⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹,?_⟩
   calc
    C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
     = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
    _=1:=by rw[<- map_mul,inv_mul_cancel₀ d,map_one]
  .exact c
 have b:(∏ i∈S,(X-C (x i)) ^ m i).natDegree = ∑ i∈S,m i:=by
  rw[Polynomial.natDegree_prod _ _ (fun i _=>pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  simp[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C]
 rw[<- b]
 exact Polynomial.natDegree_le_of_dvd a e
lemma u8v {ι:Type*} [DecidableEq ι](x:ι ↪ F)(Az:Finset ι)(wY a:ℕ)(h:BiPoly F)(P:Polynomial F)(m:ι -> ℕ)(q:P.natDegree<=wY)(k:wdegBi wY h<=a)(n:h.eval P≠0)(r:∀ i∈Az,biMultGE (x i) (P.eval (x i)) h (m i)) :
  ∑ i∈Az,m i<=a:=by
 have g:∀ i∈Az,(X-C (x i)) ^ m i∣h.eval P:=by
  intro i hi;apply X_sub_C_pow_dvd_of_comp_shift (x i) (h.eval P) (m i)
  set Q:Polynomial F:=P.comp (C (x i)+X)-C (P.eval (x i))
  have l:X∣Q:=by
   rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,
    Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X,add_zero,sub_self]
  have c:(h.eval P).comp (C (x i)+X)=(shiftBi (x i) (P.eval (x i)) h).eval Q:=by
   unfold shiftBi;rw[Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X];have d:C (P.eval (x i))+Q=P.comp (C (x i)+X):=by dsimp[Q];ring
   rw[d];exact (Polynomial.eval_map_apply (f:=Polynomial.compRingHom (C (x i)+X)) (x:=P) (p:=h)).symm
  rw[c,Polynomial.eval_eq_sum_range];apply Finset.dvd_sum;intro j _
  have h1:X ^ (m i-j)∣(shiftBi (x i) (P.eval (x i)) h).coeff j:=by
   simpa only [one_mul] using (u6K (x i) (P.eval (x i)) h (m i)).mp (r i hi) j
  have h2:X ^ j∣Q ^ j:=pow_dvd_pow_of_dvd l j
  have h3:X ^ ((m i-j)+j)∣(shiftBi (x i) (P.eval (x i)) h).coeff j*Q ^ j:=by
   rw[pow_add];exact mul_dvd_mul h1 h2
  exact (pow_dvd_pow X (by omega:m i<=(m i-j)+j)).trans h3
 have e:(h.eval P).natDegree<=a:=by
  rw[Polynomial.eval_eq_sum_range];refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _=>?_
  by_cases b:h.coeff j=0
  .simp[b]
  .refine Polynomial.natDegree_mul_le.trans ?_
   have o:=Polynomial.leadingCoeff_ne_zero.mpr b;have s:=(uoe wY a h).mp k j _ o;have t:(P ^ j).natDegree<=j*wY:=Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j q);omega
 exact (uxL x Az (h.eval P) n m g).trans e
