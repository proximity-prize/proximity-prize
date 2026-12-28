import ProximityPrize.SubmissionBinaryLower.WeightedDegree67
import Mathlib.FieldTheory.SplittingField.Construction
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb ucn
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
section GlobalBounds
variable {F:Type*} [Field F]
theorem u8C (x0 y0:F) (f:Jas F) (df m:ℕ)
  (hd:f.natDegree=df) (hm:YL2 x0 y0 f m) :
  (X-C x0) ^ (m-df)∣f.leadingCoeff:=by
 have ab:(YKV x0 y0 f).coeff df=f.leadingCoeff.comp (C x0+X):=by
  unfold YKV
  have a8:(f.map (Polynomial.compRingHom (C x0+X))).natDegree<=df:=
   Polynomial.natDegree_map_le.trans (le_of_eq hd)
  have a9:∀ (p:Jas F) (n:ℕ),p.natDegree<=n →
    (p.comp (C (C y0)+X)).coeff n=p.coeff n:=by
   intro p n hpn
   conv_lhs => rw[p.as_sum_range' (n+1) (by omega)]
   rw[Polynomial.sum_comp,udi]
   rw[Finset.sum_eq_single n]
   ·rw[monomial_comp,coeff_C_mul,add_comm,add_pow,udi,Finset.sum_eq_single n]
    ·simp[coeff_X_pow,Nat.choose_self]
    ·intro l hl hne
     have:X ^ l*(C (C y0):Jas F) ^ (n-l)*(Nat.choose n l:Jas F) =
       C (C (y0 ^ (n-l)*(Nat.choose n l:F)))*X ^ l:=by
      simp only[map_mul,map_pow,map_natCast];ring
     rw[this,coeff_C_mul_X_pow,if_neg hne.symm]
    ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
   ·intro k hk hne
    have hlt:k<n:=by have:=Finset.mem_range.mp hk;omega
    rw[monomial_comp,coeff_C_mul]
    have hdeg:((C (C y0)+X:Jas F) ^ k).natDegree<=k:=by
     refine Polynomial.natDegree_pow_le.trans ?_
     have:(C (C y0)+X:Jas F).natDegree<=1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[this]
    rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=(C (C y0)+X:Jas F) ^ k) (by omega),mul_zero]
   ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
  rw[a9 _ df a8,Polynomial.coeff_map,Polynomial.leadingCoeff,hd];rfl
 have ai:X ^ (m-df)∣f.leadingCoeff.comp (C x0+X):=by
  rw[← ab,X_pow_dvd_iff];intro i hi;exact hm i df (by omega)
 rcases ai with ⟨q,hq⟩
 refine ⟨q.comp (X-C x0),?_⟩
 have a7:=congrArg (fun p:Polynomial F => p.comp (X-C x0)) hq
 simp only[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
  Polynomial.mul_comp,Polynomial.pow_comp] at a7
 have h1:C x0+(X-C x0)=X:=by ring
 rw[h1,Polynomial.comp_X] at a7
 exact a7
lemma kGI (x0:F) (p:Polynomial F) (m:ℕ)
  (h:X ^ m∣p.comp (C x0+X)):(X-C x0) ^ m∣p:=by
 rcases h with ⟨q,hq⟩
 refine ⟨q.comp (X-C x0),?_⟩
 have hc:=congrArg (fun r:Polynomial F => r.comp (X-C x0)) hq
 simp only[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
  Polynomial.mul_comp,Polynomial.pow_comp] at hc
 rw[show C x0+(X-C x0)=X by ring,Polynomial.comp_X] at hc
 exact hc
theorem urX (wY W_f W_g df dg:ℕ) (f g:Jas F)
  (ap:wdegBi wY f<=W_f) (am:wdegBi wY g<=W_g)
  (hdf:f.natDegree<=df) (hdg:g.natDegree<=dg) :
  (Polynomial.resultant f g df dg).natDegree<=dg*W_f+df*W_g-df*dg*wY:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
 rw[Units.smul_def,zsmul_eq_mul]
 refine (Polynomial.natDegree_mul_le).trans ?_
 have aj:((↑(Equiv.Perm.sign σ):ℤ):Polynomial F).natDegree=0:=by
  rw[← Polynomial.C_eq_intCast];exact Polynomial.natDegree_C _
 rw[aj,zero_add]
 by_cases hzero:∃ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j=0
 ·obtain ⟨j,hj⟩:=hzero
  rw[Finset.prod_eq_zero (f:=fun i => Polynomial.sylvester f g df dg (σ i) i) (Finset.mem_univ j) hj,
   Polynomial.natDegree_zero];exact Nat.zero_le _
 ·push Not at hzero
  let jr:Fin df-> ℕ:=fun r' => (σ (Fin.castAdd dg r')).val-r'.val
  let ir:Fin dg-> ℕ:=fun r => (σ (Fin.natAdd df r)).val-r.val
  have a7 :
   (∀ r':Fin df,r'.val<=(σ (Fin.castAdd dg r')).val/\
    (σ (Fin.castAdd dg r')).val<=r'.val+dg/\
    Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')=g.coeff (jr r'))/\
   (∀ r:Fin dg,r.val<=(σ (Fin.natAdd df r)).val/\
    (σ (Fin.natAdd df r)).val<=r.val+df/\
    Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)=f.coeff (ir r)):=by
   constructor
   ·intro r';have a8:=hzero (Fin.castAdd dg r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at a8 ⊢
    split_ifs at a8 ⊢ with hc;· exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl a8
   ·intro r;have a8:=hzero (Fin.natAdd df r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at a8 ⊢
    split_ifs at a8 ⊢ with hc;· exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl a8
  have al:(∑ r:Fin dg,ir r)+(∑ r':Fin df,jr r')=df*dg:=by
   have a9 : ∑ k:Fin (df+dg),(σ k).val = ∑ k:Fin (df+dg),k.val:=
    Equiv.sum_comp σ (fun k:Fin (df+dg) => k.val)
   rw[Fin.sum_univ_add,Fin.sum_univ_add] at a9
   have hG:(∑ r':Fin df,jr r')+(∑ r':Fin df,r'.val) = ∑ r':Fin df,(σ (Fin.castAdd dg r')).val:=by
    rw[← Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r' _
    have:=(a7.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin dg,ir r)+(∑ r:Fin dg,r.val) = ∑ r:Fin dg,(σ (Fin.natAdd df r)).val:=by
    rw[← Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have:=(a7.2 r).1;dsimp[ir];omega
   have hadd : ∑ r:Fin dg,(Fin.natAdd df r).val=dg*df + ∑ r:Fin dg,r.val:=by
    simp only[Fin.val_natAdd,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,smul_eq_mul]
   have hcomm:dg*df=df*dg:=mul_comm dg df
   simp only[Fin.val_castAdd] at a9
   omega
  have ai:∀ r':Fin df,(g.coeff (jr r')).natDegree+jr r'*wY<=W_g:=fun r' => by
   have a8:g.coeff (jr r')≠0:=by rw[← (a7.1 r').2.2];exact hzero (Fin.castAdd dg r')
   have ak:=Polynomial.leadingCoeff_ne_zero.mpr a8
   exact (uoe wY W_g g).mp am (jr r') _ ak
  have ab:∀ r:Fin dg,(f.coeff (ir r)).natDegree+ir r*wY<=W_f:=fun r => by
   have a8:f.coeff (ir r)≠0:=by rw[← (a7.2 r).2.2];exact hzero (Fin.natAdd df r)
   have ak:=Polynomial.leadingCoeff_ne_zero.mpr a8
   exact (uoe wY W_f f).mp ap (ir r) _ ak
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw[Fin.sum_univ_add]
  have hs1:(∑ r':Fin df,(Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')).natDegree) +
    (∑ r':Fin df,jr r')*wY<=df*W_g:=by
   rw[Finset.sum_mul,← Finset.sum_add_distrib]
   calc
    ∑ r':Fin df,((Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')).natDegree+jr r'*wY)
     <= ∑ _:Fin df,W_g:=Finset.sum_le_sum fun r' _ => by rw[(a7.1 r').2.2];exact ai r'
    _=df*W_g:=by simp
  have hs2:(∑ r:Fin dg,(Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)).natDegree) +
    (∑ r:Fin dg,ir r)*wY<=dg*W_f:=by
   rw[Finset.sum_mul,← Finset.sum_add_distrib]
   calc
    ∑ r:Fin dg,((Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)).natDegree+ir r*wY)
     <= ∑ _:Fin dg,W_f:=Finset.sum_le_sum fun r _ => by rw[(a7.2 r).2.2];exact ab r
    _=dg*W_f:=by simp
  have hsumW:(∑ r:Fin dg,ir r)*wY+(∑ r':Fin df,jr r')*wY=df*dg*wY:=by
   rw[← add_mul,al]
  omega
theorem uxL {ι:Type*} [DecidableEq ι] (x:ι ↪ F) (S:Finset ι)
  (R:Polynomial F) (hR:R≠0) (m:ι -> ℕ)
  (a8:∀ i∈S,(X-C (x i)) ^ m i∣R) :
  ∑ i∈S,m i<=R.natDegree:=by
 have a7:(∏ i∈S,(X-C (x i)) ^ m i)∣R:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ hij
   apply IsCoprime.pow
   have a9:x j-x i≠0:=sub_ne_zero.mpr (fun h => hij (x.injective h.symm))
   refine ⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹,?_⟩
   calc
    C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
     = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
    _=1:=by rw[← map_mul,inv_mul_cancel₀ a9,map_one]
  ·exact a8
 have hdeg:(∏ i∈S,(X-C (x i)) ^ m i).natDegree = ∑ i∈S,m i:=by
  rw[Polynomial.natDegree_prod _ _ (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  simp[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C]
 rw[← hdeg]
 exact Polynomial.natDegree_le_of_dvd a7 hR
theorem u8v {ι:Type*} [DecidableEq ι] (x:ι ↪ F) (Az:Finset ι)
  (wY W_h:ℕ) (h:Jas F) (P:Polynomial F) (m:ι -> ℕ)
  (hP:P.natDegree<=wY) (ai:wdegBi wY h<=W_h)
  (aj:h.eval P≠0)
  (hm:∀ i∈Az,YL2 (x i) (P.eval (x i)) h (m i)) :
  ∑ i∈Az,m i<=W_h:=by
 have a9:∀ i∈Az,(X-C (x i)) ^ m i∣h.eval P:=by
  intro i hi
  apply kGI (x i) (h.eval P) (m i)
  set Q:Polynomial F:=P.comp (C (x i)+X)-C (P.eval (x i))
  have ab:X∣Q:=by
   rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,
    Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X,add_zero,sub_self]
  have a7:(h.eval P).comp (C (x i)+X)=(YKV (x i) (P.eval (x i)) h).eval Q:=by
   unfold YKV
   rw[Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
   have a8:C (P.eval (x i))+Q=P.comp (C (x i)+X):=by dsimp[Q];ring
   rw[a8]
   exact (Polynomial.eval_map_apply (f:=Polynomial.compRingHom (C (x i)+X)) (x:=P) (p:=h)).symm
  rw[a7,Polynomial.eval_eq_sum_range]
  apply Finset.dvd_sum;intro j _
  have h1:X ^ (m i-j)∣(YKV (x i) (P.eval (x i)) h).coeff j:=by
   simpa only [one_mul] using (u6K (x i) (P.eval (x i)) h (m i)).mp (hm i hi) j
  have h2:X ^ j∣Q ^ j:=pow_dvd_pow_of_dvd ab j
  have h3:X ^ ((m i-j)+j)∣(YKV (x i) (P.eval (x i)) h).coeff j*Q ^ j:=by
   rw[pow_add];exact mul_dvd_mul h1 h2
  exact (pow_dvd_pow X (by omega:m i<=(m i-j)+j)).trans h3
 have hdeg:(h.eval P).natDegree<=W_h:=by
  rw[Polynomial.eval_eq_sum_range]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases hc:h.coeff j=0
  ·simp[hc]
  ·refine Polynomial.natDegree_mul_le.trans ?_
   have ak:=Polynomial.leadingCoeff_ne_zero.mpr hc
   have hle:=(uoe wY W_h h).mp ai j _ ak
   have hpj:(P ^ j).natDegree<=j*wY:=Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hP)
   omega
 exact (uxL x Az (h.eval P) aj m a9).trans hdeg
