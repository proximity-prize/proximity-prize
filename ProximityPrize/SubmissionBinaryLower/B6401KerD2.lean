import ProximityPrize.SubmissionBinaryLower.WeightedDegree67
import Mathlib.FieldTheory.SplittingField.Construction
set_option Elab.async false

set_option linter.all false

set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace B6401KerD2
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd B6401KerDOrders
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section GlobalBounds
variable {F:Type*} [Field F]
theorem pow_dvd_leadingCoeff_of_biMultGE (x0 y0:F) (f:BiPoly F) (df m:ℕ)
  (hd:f.natDegree=df) (hm:biMultGE x0 y0 f m) :
  (X-C x0) ^ (m-df)∣f.leadingCoeff:=by
 have hcoeff:(shiftBi x0 y0 f).coeff df=f.leadingCoeff.comp (C x0+X):=by
  unfold shiftBi
  have hmap_deg:(f.map (Polynomial.compRingHom (C x0+X))).natDegree≤df :=
   Polynomial.natDegree_map_le.trans (le_of_eq hd)
  have hcomp_c:∀ (p:BiPoly F) (n:ℕ),p.natDegree≤n →
    (p.comp (C (C y0)+X)).coeff n=p.coeff n:=by
   intro p n hpn
   conv_lhs => rw[p.as_sum_range' (n+1) (by omega)]
   rw[Polynomial.sum_comp,finset_sum_coeff]
   rw[Finset.sum_eq_single n]
   ·rw[monomial_comp,coeff_C_mul,add_comm,add_pow,finset_sum_coeff,Finset.sum_eq_single n]
    ·simp[coeff_X_pow,Nat.choose_self]
    ·intro l hl hne
     have:X ^ l*(C (C y0):BiPoly F) ^ (n-l)*(Nat.choose n l:BiPoly F) =
       C (C (y0 ^ (n-l)*(Nat.choose n l:F)))*X ^ l:=by
      simp only[map_mul,map_pow,map_natCast]; ring
     rw[this,coeff_C_mul_X_pow,if_neg hne.symm]
    ·intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
   ·intro k hk hne
    have hlt:k<n:=by have:=Finset.mem_range.mp hk; omega
    rw[monomial_comp,coeff_C_mul]
    have hdeg:((C (C y0)+X:BiPoly F) ^ k).natDegree≤k:=by
     refine Polynomial.natDegree_pow_le.trans ?_
     have:(C (C y0)+X:BiPoly F).natDegree≤1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[this]
    rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=(C (C y0)+X:BiPoly F) ^ k) (by omega),mul_zero]
   ·intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw[hcomp_c _ df hmap_deg,Polynomial.coeff_map,Polynomial.leadingCoeff,hd]; rfl
 have hdvd_X:X ^ (m-df)∣f.leadingCoeff.comp (C x0+X):=by
  rw[← hcoeff,X_pow_dvd_iff]; intro i hi; exact hm i df (by omega)
 rcases hdvd_X with ⟨q,hq⟩
 refine ⟨q.comp (X-C x0), ?_⟩
 have hcomp:=congrArg (fun p:Polynomial F => p.comp (X-C x0)) hq
 simp only[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
  Polynomial.mul_comp,Polynomial.pow_comp] at hcomp
 have h1:C x0+(X-C x0)=X:=by ring
 rw[h1,Polynomial.comp_X] at hcomp
 exact hcomp
lemma X_sub_C_pow_dvd_of_comp_shift (x0:F) (p:Polynomial F) (m:ℕ)
  (h:X ^ m∣p.comp (C x0+X)):(X-C x0) ^ m∣p:=by
 rcases h with ⟨q,hq⟩
 refine ⟨q.comp (X-C x0), ?_⟩
 have hc:=congrArg (fun r:Polynomial F => r.comp (X-C x0)) hq
 simp only[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
  Polynomial.mul_comp,Polynomial.pow_comp] at hc
 rw[show C x0+(X-C x0)=X by ring,Polynomial.comp_X] at hc
 exact hc
theorem natDegree_resultant_le_wdegBi (wY W_f W_g df dg:ℕ) (f g:BiPoly F)
  (hWf:wdegBi wY f≤W_f) (hWg:wdegBi wY g≤W_g)
  (hdf:f.natDegree≤df) (hdg:g.natDegree≤dg) :
  (Polynomial.resultant f g df dg).natDegree≤dg*W_f+df*W_g-df*dg*wY:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
 rw[Units.smul_def,zsmul_eq_mul]
 refine (Polynomial.natDegree_mul_le).trans ?_
 have hunit:((↑(Equiv.Perm.sign σ):ℤ):Polynomial F).natDegree=0:=by
  rw[← Polynomial.C_eq_intCast]; exact Polynomial.natDegree_C _
 rw[hunit,zero_add]
 by_cases hzero:∃ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j=0
 ·obtain ⟨j,hj⟩:=hzero
  rw[Finset.prod_eq_zero (f:=fun i => Polynomial.sylvester f g df dg (σ i) i) (Finset.mem_univ j) hj,
   Polynomial.natDegree_zero]; exact Nat.zero_le _
 ·push Not at hzero
  let jr:Fin df → ℕ:=fun r' => (σ (Fin.castAdd dg r')).val-r'.val
  let ir:Fin dg → ℕ:=fun r => (σ (Fin.natAdd df r)).val-r.val
  have hbounds :
   (∀ r':Fin df,r'.val≤(σ (Fin.castAdd dg r')).val ∧
    (σ (Fin.castAdd dg r')).val ≤ r'.val+dg ∧
    Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')=g.coeff (jr r')) ∧
   (∀ r:Fin dg,r.val≤(σ (Fin.natAdd df r)).val ∧
    (σ (Fin.natAdd df r)).val ≤ r.val+df ∧
    Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)=f.coeff (ir r)):=by
   constructor
   ·intro r'; have hne:=hzero (Fin.castAdd dg r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at hne ⊢
    split_ifs at hne ⊢ with hc; · exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl hne
   ·intro r; have hne:=hzero (Fin.natAdd df r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at hne ⊢
    split_ifs at hne ⊢ with hc; · exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl hne
  have hsum:(∑ r:Fin dg,ir r)+(∑ r':Fin df,jr r')=df*dg:=by
   have hperm : ∑ k:Fin (df+dg),(σ k).val = ∑ k:Fin (df+dg),k.val :=
    Equiv.sum_comp σ (fun k:Fin (df+dg) => k.val)
   rw[Fin.sum_univ_add,Fin.sum_univ_add] at hperm
   have hG:(∑ r':Fin df,jr r')+(∑ r':Fin df,r'.val) = ∑ r':Fin df,(σ (Fin.castAdd dg r')).val:=by
    rw[← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r' _
    have:=(hbounds.1 r').1; dsimp[jr]; omega
   have hF:(∑ r:Fin dg,ir r)+(∑ r:Fin dg,r.val) = ∑ r:Fin dg,(σ (Fin.natAdd df r)).val:=by
    rw[← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
    have:=(hbounds.2 r).1; dsimp[ir]; omega
   have hadd : ∑ r:Fin dg,(Fin.natAdd df r).val=dg*df + ∑ r:Fin dg,r.val:=by
    simp only[Fin.val_natAdd,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,smul_eq_mul]
   have hcomm:dg*df=df*dg:=mul_comm dg df
   simp only[Fin.val_castAdd] at hperm
   omega
  have hdeg_g:∀ r':Fin df,(g.coeff (jr r')).natDegree+jr r' * wY≤W_g:=fun r' => by
   have hne:g.coeff (jr r')≠0:=by rw[← (hbounds.1 r').2.2]; exact hzero (Fin.castAdd dg r')
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr hne
   exact (wdegBi_le_iff wY W_g g).mp hWg (jr r') _ hnz
  have hdeg_f:∀ r:Fin dg,(f.coeff (ir r)).natDegree+ir r*wY≤W_f:=fun r => by
   have hne:f.coeff (ir r)≠0:=by rw[← (hbounds.2 r).2.2]; exact hzero (Fin.natAdd df r)
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr hne
   exact (wdegBi_le_iff wY W_f f).mp hWf (ir r) _ hnz
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw[Fin.sum_univ_add]
  have hs1:(∑ r':Fin df,(Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')).natDegree) +
    (∑ r':Fin df,jr r')*wY≤df*W_g:=by
   rw[Finset.sum_mul,← Finset.sum_add_distrib]
   calc
    ∑ r':Fin df,((Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')).natDegree+jr r' * wY)
     ≤ ∑ _:Fin df,W_g:=Finset.sum_le_sum fun r' _ => by rw[(hbounds.1 r').2.2]; exact hdeg_g r'
    _=df*W_g:=by simp
  have hs2:(∑ r:Fin dg,(Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)).natDegree) +
    (∑ r:Fin dg,ir r)*wY≤dg*W_f:=by
   rw[Finset.sum_mul,← Finset.sum_add_distrib]
   calc
    ∑ r:Fin dg,((Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)).natDegree+ir r*wY)
     ≤ ∑ _:Fin dg,W_f:=Finset.sum_le_sum fun r _ => by rw[(hbounds.2 r).2.2]; exact hdeg_f r
    _=dg*W_f:=by simp
  have hsumW:(∑ r:Fin dg,ir r)*wY+(∑ r':Fin df,jr r')*wY=df*dg*wY:=by
   rw[← add_mul,hsum]
  omega
theorem sum_ord_univariate_le {ι:Type*} [DecidableEq ι] (x:ι ↪ F) (S:Finset ι)
  (R:Polynomial F) (hR:R≠0) (m:ι → ℕ)
  (hdvd:∀ i∈S,(X-C (x i)) ^ m i∣R) :
  ∑ i∈S,m i≤R.natDegree:=by
 have hprod:(∏ i∈S,(X-C (x i)) ^ m i)∣R:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ hij
   apply IsCoprime.pow
   have hne:x j-x i≠0:=sub_ne_zero.mpr (fun h => hij (x.injective h.symm))
   refine ⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹, ?_⟩
   calc
    C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
     = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub]; ring
    _=1:=by rw[← map_mul,inv_mul_cancel₀ hne,map_one]
  ·exact hdvd
 have hdeg:(∏ i∈S,(X-C (x i)) ^ m i).natDegree = ∑ i∈S,m i:=by
  rw[Polynomial.natDegree_prod _ _ (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  simp[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C]
 rw[← hdeg]
 exact Polynomial.natDegree_le_of_dvd hprod hR
theorem sum_biMultGE_eval_le {ι:Type*} [DecidableEq ι] (x:ι ↪ F) (Az:Finset ι)
  (wY W_h:ℕ) (h:BiPoly F) (P:Polynomial F) (m:ι → ℕ)
  (hP:P.natDegree≤wY) (hWh:wdegBi wY h≤W_h)
  (hne:h.eval P≠0)
  (hm:∀ i∈Az,biMultGE (x i) (P.eval (x i)) h (m i)) :
  ∑ i∈Az,m i≤W_h:=by
 have hdvd:∀ i∈Az,(X-C (x i)) ^ m i∣h.eval P:=by
  intro i hi
  apply X_sub_C_pow_dvd_of_comp_shift (x i) (h.eval P) (m i)
  set Q:Polynomial F:=P.comp (C (x i)+X)-C (P.eval (x i))
  have hXQ:X∣Q:=by
   rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,
    Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X,add_zero,sub_self]
  have heval_eq:(h.eval P).comp (C (x i)+X)=(shiftBi (x i) (P.eval (x i)) h).eval Q:=by
   unfold shiftBi
   rw[Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
   have hQadd:C (P.eval (x i))+Q=P.comp (C (x i)+X):=by dsimp[Q]; ring
   rw[hQadd]
   exact (Polynomial.eval_map_apply (f:=Polynomial.compRingHom (C (x i)+X)) (x:=P) (p:=h)).symm
  rw[heval_eq,Polynomial.eval_eq_sum_range]
  apply Finset.dvd_sum; intro j _
  have h1:X ^ (m i-j)∣(shiftBi (x i) (P.eval (x i)) h).coeff j:=by
   simpa only [one_mul] using (biMultGE_iff_weightedOrdGE_one (x i) (P.eval (x i)) h (m i)).mp (hm i hi) j
  have h2:X ^ j∣Q ^ j:=pow_dvd_pow_of_dvd hXQ j
  have h3:X ^ ((m i-j)+j)∣(shiftBi (x i) (P.eval (x i)) h).coeff j*Q ^ j:=by
   rw[pow_add]; exact mul_dvd_mul h1 h2
  exact (pow_dvd_pow X (by omega:m i≤(m i-j)+j)).trans h3
 have hdeg:(h.eval P).natDegree≤W_h:=by
  rw[Polynomial.eval_eq_sum_range]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases hc:h.coeff j=0
  ·simp[hc]
  ·refine Polynomial.natDegree_mul_le.trans ?_
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr hc
   have hle:=(wdegBi_le_iff wY W_h h).mp hWh j _ hnz
   have hpj:(P ^ j).natDegree≤j*wY:=Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hP)
   omega
 exact (sum_ord_univariate_le x Az (h.eval P) hne m hdvd).trans hdeg
