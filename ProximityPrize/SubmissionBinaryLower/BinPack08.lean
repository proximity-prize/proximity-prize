import ProximityPrize.SubmissionBinaryLower.BinPack02
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7All
import ProximityPrize.SubmissionBinaryLower.BinPack06
import Mathlib.FieldTheory.SplittingField.Construction
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uADS
open Polynomial BCHKSSubstitutionVanish ucV uiw P64GS u3e
lemma uDzH (φ:ℕ):2 * ∑ t∈Finset.range φ,(φ-t)=φ*(φ+1):=by
 induction φ with
 | zero=> simp
 | succ φ ih=>
   rw[Finset.sum_range_succ,Finset.sum_congr rfl (g:=fun t=> (φ-t)+1)
    (fun t ht=> by rw[Finset.mem_range] at ht;omega),Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one,Nat.add_sub_cancel_left]
   nlinarith [ih]
lemma uDg8 (φ:ℕ): ∑ t∈Finset.range φ,(φ-t)=φ*(φ+1)/2:=by
 rw[← uDzH,Nat.mul_div_cancel_left _ (by norm_num)]
lemma uBXR (p:GSParams):
  Fintype.card (ConIndex p)≤p.DZ * ∑ i:Fin p.n,p.m i*(p.m i+1)/2:=by
 rw[uBXQ,Finset.mul_sum]
 refine Finset.sum_le_sum fun i _=> ?_
 rw[← uDg8,Finset.mul_sum]
 refine Finset.sum_le_sum fun t _=> ?_
 rw[mul_comm p.DZ]
 exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
def auxParams (φ:Fin 2097152→ℕ) (W q:ℕ) (hφ: ∀ i,φ i≤q+W/1048575)
  (hq:1≤q):GSParams where
 n:=2097152
 k:=1048575
 m:=φ
 DX:=W+1
 DY:=W/1048575+1
 DZ:=q+W/1048575
 hmDZ:=hφ
 hDYDZ:=by omega
 hDZpos:=by omega
lemma uBXc (φ:Fin 2097152→ℕ) (W q:ℕ) (hφ: ∀ i,φ i≤q+W/1048575)
  (hq:1≤q):q*unz.Mbox W≤Fintype.card (VarIndex (auxParams φ W q hφ hq)):=by
 rw[uBXb]
 change q*unz.Mbox W ≤ ∑ j∈Finset.range (W/1048575+1),
  (W+1-1048575*j)*(q+W/1048575-j)
 unfold unz.Mbox
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun j hj=> ?_
 rw[Finset.mem_range] at hj
 have hjW:j*1048575≤W:=(Nat.le_div_iff_mul_le (by norm_num)).mp (by omega)
 rw[show W-1048575*j+1=W+1-1048575*j by omega,mul_comm]
 exact Nat.mul_le_mul_left _ (by omega)
lemma uDgv (x y:ℕ):(x:ℤ)-1-y≤((x-1-y:ℕ):ℤ):=by omega
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
end uADS
namespace uAY5
theorem twice_mbox (W:ℕ):
  2*(unz.Mbox W:ℤ) =
   ((W/1048575:ℕ)+1:ℤ)*(2*W+2-1048575*(W/1048575:ℕ)):=by
 let J:=W/1048575
 have hj:1048575*J≤W:=by simpa [J,Nat.mul_comm] using Nat.div_mul_le_self W 1048575
 have ht: ∀ j∈Finset.range (J+1),((W-1048575*j+1:ℕ):ℤ) =
   (W:ℤ)+1-1048575*j:=by
  intro j hmem
  have hj':1048575*j≤W:=
   (Nat.mul_le_mul_left _ (by have:=Finset.mem_range.mp hmem;omega)).trans hj
  rw[Nat.cast_add,Nat.cast_sub hj']
  push_cast
  ring
 have he:(unz.Mbox W:ℤ) = ∑ j∈Finset.range (J+1),((W:ℤ)+1-1048575*j):=by
  unfold unz.Mbox
  rw[Nat.cast_sum]
  exact Finset.sum_congr rfl ht
 have hs:=uAY7.uBGQ 1 0 ((W:ℤ)+1) 1048575 (J+1)
 simp only[zero_mul,sub_zero,one_mul,Nat.cast_add,Nat.cast_one] at hs
 change 2*(unz.Mbox W:ℤ)=((J:ℤ)+1)*(2*W+2-1048575*J)
 rw[he]
 nlinarith only[hs]
theorem uA8w (W:ℕ):
  (W:ℤ)^2+1048577*W≤2097150*(unz.Mbox W:ℤ):=by
 let J:=W/1048575
 let r:=W % 1048575
 have he:(W:ℤ)=1048575*J+r:=by
  exact_mod_cast (Nat.div_add_mod W 1048575).symm
 have hr:(r:ℤ)<1048575:=by exact_mod_cast Nat.mod_lt W (by norm_num:0<1048575)
 have hp:(0:ℤ)≤(1048575-r)*(r+2):=mul_nonneg (by omega) (by positivity)
 have hs:=twice_mbox W
 change 2*(unz.Mbox W:ℤ)=((J:ℤ)+1)*(2*W+2-1048575*J) at hs
 rw[he] at hs ⊢
 nlinarith only[hs,hp]
theorem con_term (μ:ℕ):
  (((4*μ-1)*(4*μ-1+1)/2:ℕ):ℤ)=8*(μ:ℤ)^2-2*μ:=by
 by_cases hμ:μ=0
 ·simp[hμ]
 have hsub:1≤4*μ:=by omega
 have he:(4*μ-1)*(4*μ-1+1)/2=2*μ*(4*μ-1):=by
  rw[Nat.sub_add_cancel hsub]
  calc
   _=(2*μ*(4*μ-1))*2/2:=by congr 1;ring
   _=_:=Nat.mul_div_cancel _ (by norm_num)
 rw[he]
 push_cast
 rw[Nat.cast_sub hsub]
 push_cast
 ring
end uAY5
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb ucn
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section GlobalBounds
variable {F:Type*} [Field F]
theorem u8C (x0 y0:F) (f:BiPoly F) (df m:ℕ)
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
   rw[Polynomial.sum_comp,udi]
   rw[Finset.sum_eq_single n]
   ·rw[monomial_comp,coeff_C_mul,add_comm,add_pow,udi,Finset.sum_eq_single n]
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
theorem urX (wY W_f W_g df dg:ℕ) (f g:BiPoly F)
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
   exact (uoe wY W_g g).mp hWg (jr r') _ hnz
  have hdeg_f:∀ r:Fin dg,(f.coeff (ir r)).natDegree+ir r*wY≤W_f:=fun r => by
   have hne:f.coeff (ir r)≠0:=by rw[← (hbounds.2 r).2.2]; exact hzero (Fin.natAdd df r)
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr hne
   exact (uoe wY W_f f).mp hWf (ir r) _ hnz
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
theorem uxL {ι:Type*} [DecidableEq ι] (x:ι ↪ F) (S:Finset ι)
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
theorem u8v {ι:Type*} [DecidableEq ι] (x:ι ↪ F) (Az:Finset ι)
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
   simpa only [one_mul] using (u6K (x i) (P.eval (x i)) h (m i)).mp (hm i hi) j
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
   have hle:=(uoe wY W_h h).mp hWh j _ hnz
   have hpj:(P ^ j).natDegree≤j*wY:=Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hP)
   omega
 exact (uxL x Az (h.eval P) hne m hdvd).trans hdeg
end GlobalBounds
end ukp
end ProximityPrize.SubmissionBinaryLower
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.u9o
section
open Polynomial ufW P64C7 u3d uwY uADV u9n uAY4 Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def flipA (s:ℕ) (u:ℕ × ℕ × ℕ):=(s-1-u.1,u.2)
def strip (s B μ:ℕ) (L:ℕ→ℕ):=
 (box B (fun b=> min s (b+μ)) L).image (flipA s)
theorem mem_strip (s B μ:ℕ) (L:ℕ→ℕ) (a b l:ℕ):
  (a,b,l)∈strip s B μ L↔a< s∧b< B∧l< L b∧s≤ a+b+μ:=by
 rw[strip,Finset.mem_image]
 constructor
 ·rintro ⟨⟨a',b',l'⟩,hp,eq⟩
  simp only[flipA,Prod.mk.injEq] at eq
  rw[mem_box] at hp
  obtain ⟨rfl,rfl,rfl⟩:=eq
  omega
 ·rintro ⟨ha,hb,hl,hh⟩
  refine ⟨(s-1-a,b,l),?_,?_⟩
  ·rw[mem_box]
   omega
  ·simp only[flipA,Prod.mk.injEq]
   exact ⟨by omega,trivial⟩
theorem card_strip (s B μ:ℕ) (L:ℕ→ℕ):
  (strip s B μ L).card = ∑ b∈Finset.range B,min s (b+μ)*L b:=by
 rw[strip,Finset.card_image_of_injOn,card_box]
 rintro ⟨a,b,l⟩ ha ⟨a',b',l'⟩ hb he
 simp only[flipA,Prod.mk.injEq] at he ⊢
 simp only[Finset.mem_coe,mem_box] at ha hb
 omega
def wide (s h q e:ℕ):=strip s (s+h) 0 (fun b=> e+q*s+1-q*b)
def mult (s μ q d e:ℕ):=strip s s μ (fun b=> e+q*s+1-(d+q*b))
theorem mem_wide (s h q e a b l:ℕ):
  (a,b,l)∈wide s h q e↔(a,b,l)∈broadBox s h q e∧s≤ a+b:=by
 rw[wide,mem_strip,mem_broad]
 omega
theorem mem_mult (s μ q d e a b l:ℕ):
  (a,b,l)∈mult s μ q d e↔(a,b,l)∈multiplesBox s q d e∧s≤ a+b+μ:=by
 rw[mult,mem_strip,uAiQ]
 omega
theorem uDCa (S:Tri) (s μ h q d e:ℕ) (hS:OrdAtLeast μ S)
  (h0:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (hY:S.natDegree≤h) (hW:WtLE 0 q 1 d S):
  finrank F (LinearMap.range (phi S s h q e))+(mult s μ q d e).card≤(wide s h q e).card:=by
 let BT:=wide s h q e
 let MT:=mult s μ q d e
 have sub:MT ⊆ multiplesBox s q d e:=by
  rintro ⟨a,b,l⟩ hp
  exact ((mem_mult s μ q d e a b l).mp hp).1
 have hMT: ∀ p∈MT,p.1<s:=by
  rintro ⟨a,b,l⟩ hp
  exact ((uAiQ s q d e a b l).mp (sub hp)).1
 have hcov: ∀ G∈supp (F:=F) MT,∀ a b l,
   a<s→c3 (S*G) a b l≠0→(a,b,l)∈BT:=by
  intro G hG a b l ha hn
  refine (mem_wide s h q e a b l).mpr
   ⟨uDAH S G s h q d e hY hW (supp_mono sub hG) a b l ha hn,?_⟩
  have hg:OrdAtLeast (s-μ) G:=by
   intro i j ij
   ext k
   exact hG i j k (by rw[show MT=mult s μ q d e from rfl,mem_mult];omega)
  by_contra! h
  have zero:=uCcq hS hg a b (by omega)
  exact hn (by simp[c3,zero])
 have hinj:=uCY2 S s BT MT h0 hMT hcov
 have hsub:LinearMap.range (multipleMap S BT MT)≤LinearMap.ker (quotientMap s S BT):=by
  rintro _ ⟨G,rfl⟩
  rw[LinearMap.mem_ker]
  change Ideal.Quotient.mkₐ F _ _=0
  rw[Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (uCY3 S s BT MT hcov G)
 have hk:MT.card≤finrank F (LinearMap.ker (quotientMap s S BT)):=by
  rw[← uAeY (F:=F) MT,← LinearMap.finrank_range_of_inj hinj]
  exact Submodule.finrank_mono hsub
 have hi:LinearMap.range (phi S s h q e)≤LinearMap.range (quotientMap s S BT):=by
  rintro _ ⟨G,rfl⟩
  refine ⟨⟨_,?_⟩,rfl⟩
  intro a b l hn
  by_cases ha:s≤ a+b
  ·exact Vpow_support G.1 s h q e G.2 a b l
    (fun hb=> hn ((mem_wide s h q e a b l).mpr ⟨hb,ha⟩))
  ·have hbs: ¬ s≤b:=by omega
   simp[c3,Polynomial.coeff_X_pow_mul',hbs]
 have hw:=LinearMap.finrank_range_add_finrank_ker (quotientMap s S BT)
 rw[uAeY] at hw
 exact (Nat.add_le_add (Submodule.finrank_mono hi) hk).trans hw.le
theorem split_wide (s h q e:ℕ):
  (wide s h q e).card =
   (∑ b∈Finset.range s,b*(e+q*s+1-q*b))+(inputBox s h q e).card:=by
 rw[wide,card_strip,Finset.sum_range_add,card_input]
 congr 1
 ·apply Finset.sum_congr rfl
  intro b hb
  rw[add_zero,min_eq_right (Finset.mem_range.mp hb).le]
 ·apply Finset.sum_congr rfl
  intro b _
  rw[add_zero,min_eq_left (by omega:s≤ s+b),Nat.mul_add]
  congr 1
  omega
theorem uDgo (s μ h q d e:ℕ) (hm:μ≤ s):
  (wide s h q e).card+(s-μ)*(μ*e) ≤
   (mult s μ q d e).card+(inputBox s h q e).card+s*(μ*d)+(s*s/2)*d:=by
 have bound: ∀ b∈Finset.range s,
   b*(e+q*s+1-q*b)+(if b< s-μ then μ*e else 0) ≤
   min s (b+μ)*(e+q*s+1-(d+q*b))+(μ*d+b*d):=by
  intro b hb
  have le:=Nat.mul_le_mul_left q (Finset.mem_range.mp hb).le
  have hu:e+q*s+1-q*b≤(e+q*s+1-(d+q*b))+d:=by omega
  have he:e≤(e+q*s+1-(d+q*b))+d:=by omega
  have h1:=Nat.mul_le_mul_left b hu
  split_ifs with h
  ·rw[min_eq_right (by omega:b+μ≤ s)]
   have h2:=Nat.mul_le_mul_left μ he
   nlinarith only[h1,h2]
  ·have h2:=Nat.mul_le_mul_right (e+q*s+1-(d+q*b)) (show b≤min s (b+μ) by
    have:=Finset.mem_range.mp hb
    omega)
   nlinarith only[h1,h2,Nat.zero_le (μ*d)]
 have hs:=Finset.sum_le_sum bound
 have cut:(Finset.range s).filter (fun b=> b< s-μ)=Finset.range (s-μ):=by
  ext b;simp only[Finset.mem_filter,Finset.mem_range];omega
 have hd:(∑ b∈Finset.range s,b)≤s*s/2:=by
  rw[Finset.sum_range_id]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
 have hd':=Nat.mul_le_mul_right d hd
 rw[Finset.sum_add_distrib,← Finset.sum_filter,cut,Finset.sum_add_distrib,Finset.sum_add_distrib,
  ← Finset.sum_mul] at hs
 simp only[Finset.sum_const,Finset.card_range,smul_eq_mul] at hs
 rw[← Finset.sum_mul] at hs
 rw[split_wide,mult,card_strip,← Nat.mul_assoc (s-μ)]
 omega
def upper (s h d μ e:ℕ):=
 s*(h-μ)*e+s*(h+μ*d)+μ*μ*e+(s*s/2)*d
theorem rank_upper (S:Tri) (s μ h q d e:ℕ) (hS:OrdAtLeast μ S)
  (h0:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (hY:S.natDegree≤h) (hW:WtLE 0 q 1 d S) (hμh:μ≤h) (hμs:μ≤ s):
  finrank F (LinearMap.range (phi S s h q e))≤upper s h d μ e:=by
 have hr:=uDCa S s μ h q d e hS h0 hY hW
 have hc:=uDgo s μ h q d e hμs
 have hi:=uAoM.uCOX s h q e
 have he:upper s h d μ e+(s-μ)*(μ*e) =
   s*h*(e+1)+s*(μ*d)+(s*s/2)*d:=by
  unfold upper
  have hh:=congrArg (fun x=> s*x*e) (Nat.sub_add_cancel hμh)
  have hs:=congrArg (fun x=> x*μ*e) (Nat.sub_add_cancel hμs)
  nlinarith only[hh,hs]
 omega
end
section
open Polynomial ufW ucV ukO uAQ2 uAQ3
 upF uwY u9l uAY6 BCHKSSubstitutionVanish
 u9n u3d uADV Module ut7 umQ
variable {F ι:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
theorem uAd7 (R:Tri) (x:F) (y:F[X]) (D W q e h d s μ ν:ℕ)
  (R'':Polynomial (Polynomial F)) (hy:y.natDegree≤q)
  (hRμ:OrdGE R x y μ)
  (hR0:(lineShift R x y).map (Polynomial.constantCoeff (R:=Polynomial F)) =
   Polynomial.X^ν*R'')
  (hu:R''.coeff 0≠0) (hY:R.natDegree≤h) (hW:WtLE 0 q 1 d R)
  (hμh:μ≤h) (hμs:μ≤s) (_hνs:ν≤s) (_hqd:q*μ≤d)
  (hdim:upper s h d μ e<(auxiliary D W q e h).card):
  ∃ H:Tri,H≠0∧ucT.Weighted.ubm H D≤W ∧
   H.natDegree<h∧WtLE 0 q 1 e H∧Residual R H x y s:=by
 classical
 let S:=lineShift R x y
 let f:=(phi S s h q e).comp (restriction x y D W q e h s)
 have hr:=rank_upper S s μ h q d e hRμ (by rw[hR0];exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (by intro h;simp[h] at hu))
  ((uAUj R x y).trans hY) (uw4 R x y q d hW hy)
  hμh hμs
 have hf:finrank F (LinearMap.range f)≤upper s h d μ e:=
  (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hr
 have hk:LinearMap.ker f ≠ ⊥ :=by
  intro hz
  have he:=f.finrank_range_add_finrank_ker
  rw[hz,finrank_bot,add_zero,uAeY] at he
  omega
 obtain ⟨H,hH,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
 have hn':H.1≠0:=fun hz=> hn (Subtype.ext hz)
 have hc:=uAZr D W q e h hn' H.2
 refine ⟨H.1,hn',hc.1,hc.2.1,hc.2.2,uDHf R H.1 x y s ?_⟩
 have hm:(Polynomial.X:Tri)^s*cut (inputBox s h q e) (lineShift H.1 x y) ∈
   residualIdeal s S:=by
  change Ideal.Quotient.mkₐ F _ _=0 at hH
  rw[Ideal.Quotient.mkₐ_eq_mk] at hH
  exact Ideal.Quotient.eq_zero_iff_mem.mp hH
 obtain ⟨A,hA⟩:=U_pow_dvd_sub_cut s (inputBox s h q e) (lineShift H.1 x y)
  (uDLU x y D W q e h s hy H.1 H.2)
 have hd:lineShift H.1 x y-cut (inputBox s h q e) (lineShift H.1 x y) ∈
   residualIdeal s S:=by
  rw[hA]
  exact Ideal.mul_mem_right _ _ (uBEn s S)
 have ht:=add_mem (Ideal.mul_mem_left _ ((Polynomial.X:Tri)^s) hd) hm
 simpa only [mul_sub,sub_add_cancel] using ht
theorem uAeo (R:Tri) (hirr:Irreducible R)
  (D w W q e d m s ν:ℕ) (hRw:wd R D≤w) (hRyz:WtLE 0 q 1 d R)
  (ω:ι ↪ F) (y:ι→F[X]) (i:ι) (hy:(y i).natDegree≤q)
  (R'':Polynomial (Polynomial F))
  (hR0:(lineShift R (ω i) (y i)).map (Polynomial.constantCoeff (R:=Polynomial F)) =
   Polynomial.X^ν*R'')
  (hu:R''.coeff 0≠0) (hμh:lineOrd R (ω i) (y i)≤R.natDegree)
  (hμs:lineOrd R (ω i) (y i)≤s) (hνs:ν≤s)
  (hqd:q*lineOrd R (ω i) (y i)≤d)
  (hdim:upper s R.natDegree d (lineOrd R (ω i) (y i)) e <
   (auxiliary D W q e R.natDegree).card)
  (S:Finset F) (P:F→F[X]) (A:F→Finset ι) (r:F→ℕ)
  (hP: ∀ z∈S,(P z).natDegree≤D)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hderiv: ∀ z∈S,derivativeAlong R (P z) z≠0)
  (hr: ∀ z∈S,r z≤m+1)
  (hμ: ∀ z∈S,∀ j∈A z,1≤lineOrd R (ω j) (y j))
  (hmatch: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (hmiss: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (hb: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ j∈A z,((lineOrd R (ω j) (y j)-1:ℕ):ℤ)) <
    (s:ℤ)-W):
  ∑ z∈S,r z≤(R.natDegree-1)*d+R.natDegree*e:=by
 obtain ⟨H,hH,hHw,hHdeg,hHyz,hflat⟩:=u9o.uAd7
  R (ω i) (y i) D W q e R.natDegree d s (lineOrd R (ω i) (y i)) ν R'' hy
  (uAGv R (ω i) (y i)) hR0 hu le_rfl hRyz hμh hμs hνs hqd hdim
 have hc:=uAoR.uAmZ R H hirr hH hHdeg D w W d e m s hRw hHw
  (uwg R q d hRyz) (uwg H q e hHyz)
  ω y (fun j=> lineOrd R (ω j) (y j)) i hflat S P A r hP hcurve hderiv hr hμ
  (fun _ _ j _=> uAGv R (ω j) (y j)) hmatch hmiss hb
 exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)
def quad (h d μ E σ:ℕ):=2*σ*(h-μ)*E+d*σ*σ
def linear (h d μ E σ:ℕ):=2*(σ*(h+μ*d)+μ*μ*E)
theorem uD0Z (T h d μ E σ:ℕ):
  2*upper (T*σ) h d μ (T*E)≤T^2*quad h d μ E σ+T*linear h d μ E σ:=by
 have he:=Nat.mul_le_mul_right d (Nat.mul_div_le ((T*σ)*(T*σ)) 2)
 unfold upper quad linear
 nlinarith only[he]
theorem uAd8 (D q d h μ ν U E σ T₀:ℕ)
  (hU:0<U) (hE:0<E) (hσ:0<σ)
  (hlead:quad h d μ E σ<2*h*U*E):
  ∃ T:ℕ,T₀≤T∧0<T∧μ≤T*σ∧ν≤T*σ ∧
   upper (T*σ) h d μ (T*E) <
    (auxiliary D (T*U) q (T*E) h).card:=by
 let A:=quad h d μ E σ
 let B:=linear h d μ E σ
 let L:=2*h*U*E
 let K:=2*h*h*(D*E+q*U)
 have hAL:(A:ℤ)<L:=by exact_mod_cast hlead
 obtain ⟨T,hT,hTpos,hgap⟩:=urO.uAuZ A L (B+K) 0
  (T₀+h*D+q*h+μ+ν+1) hAL
 have hTU:h*D≤T*U:=by
  have hm:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt hU)
  omega
 have hTE:q*h≤T*E:=by
  have hm:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt hE)
  omega
 have hTs:T≤T*σ:=by simpa using Nat.mul_le_mul_left T (Nat.succ_le_of_lt hσ)
 have hrect:2*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ) =
   (T:ℤ)^2*L-T*K+2*q*(h:ℤ)^3*D:=by
  rw[Nat.cast_sub hTU,Nat.cast_sub hTE]
  dsimp[L,K]
  push_cast
  ring
 have hnum:(upper (T*σ) h d μ (T*E):ℤ) <
   (h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ):=by
  have hu:=uD0Z T h d μ E σ
  have hw:(2:ℤ)*upper (T*σ) h d μ (T*E)≤(T:ℤ)^2*A+T*B:=by exact_mod_cast hu
  have hp:(0:ℤ)≤q*(h:ℤ)^3*D:=by positivity
  push_cast at hgap
  nlinarith only[hw,hrect,hgap,hp]
 refine ⟨T,by omega,hTpos,by omega,by omega, ?_⟩
 have hl:(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ) ≤
   (auxiliary D (T*U) q (T*E) h).card:=by
  exact_mod_cast uAph D (T*U) q (T*E) h
 exact_mod_cast hnum.trans_le hl
theorem uAQD (R:Tri) (hirr:Irreducible R)
  (D w q d U E σ C ν:ℕ) (hRw:wd R D≤w) (hRyz:WtLE 0 q 1 d R)
  (ω:ι ↪ F) (y:ι→F[X]) (i:ι) (hy:(y i).natDegree≤q)
  (R'':Polynomial (Polynomial F))
  (hR0:(lineShift R (ω i) (y i)).map (Polynomial.constantCoeff (R:=Polynomial F)) =
   Polynomial.X^ν*R'')
  (hu:R''.coeff 0≠0) (hμh:lineOrd R (ω i) (y i)≤R.natDegree)
  (hqd:q*lineOrd R (ω i) (y i)≤d)
  (hU:0<U) (hE:0<E) (hC:0<C) (hσU:U<σ)
  (hlead:quad R.natDegree d (lineOrd R (ω i) (y i)) E σ <
   2*R.natDegree*U*E)
  (S:Finset F) (P:F→F[X]) (A:F→Finset ι) (a:F→ℕ)
  (hP: ∀ z∈S,(P z).natDegree≤D)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hderiv: ∀ z∈S,derivativeAlong R (P z) z≠0)
  (hμ: ∀ z∈S,∀ j∈A z,1≤lineOrd R (ω j) (y j))
  (hmatch: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (hmiss: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (hslope: ∀ z∈S,2*(a z:ℤ)*normalDefect R ω y (A z) w D≤C*((σ:ℤ)-U)):
  ∑ z∈S,a z≤R.natDegree*C*E:=by
 classical
 let μ:=lineOrd R (ω i) (y i)
 have hscaled:quad R.natDegree d μ (C*E) (C*σ) <
   2*R.natDegree*(C*U)*(C*E):=by
  have he:quad R.natDegree d μ (C*E) (C*σ) =
    C^2*quad R.natDegree d μ E σ:=by
   unfold quad
   ring
  rw[he]
  have hh:=Nat.mul_lt_mul_of_pos_left hlead (show 0<C^2 by positivity)
  convert hh using 1<;>ring
 let B:=(R.natDegree-1)*d
 obtain ⟨T,hTB,hT,hμs,hνs,hdim⟩:=uAd8 D q d R.natDegree μ ν
  (C*U) (C*E) (C*σ) (B+1) (Nat.mul_pos hC hU) (Nat.mul_pos hC hE)
  (Nat.mul_pos hC (by omega)) hscaled
 let m:=T * ∑ z∈S,a z
 have hN: ∀ z∈S,0≤normalDefect R ω y (A z) w D:=by
  intro z hz
  exact uBAE R (P z) z D w hRw (hP z hz) (hderiv z hz) ω y (A z)
   (fun j=> lineOrd R (ω j) (y j)) (fun j _=> uAGv R (ω j) (y j)) (hmatch z hz)
 have hc:=u9o.uAeo R hirr D w (T*(C*U)) q (T*(C*E)) d m
  (T*(C*σ)) ν hRw hRyz ω y i hy R'' hR0 hu hμh hμs hνs hqd hdim S P A
  (fun z=> T*a z) hP hcurve hderiv (fun z hz=> ?_) hμ hmatch hmiss (fun z hz ρ hρ=> ?_)
 ·rw[← Finset.mul_sum] at hc
  change T*(∑ z∈S,a z)≤B+R.natDegree*(T*(C*E)) at hc
  rw[show R.natDegree*(T*(C*E))=T*(R.natDegree*C*E) by ring] at hc
  by_contra hn
  have hstep:R.natDegree*C*E+1 ≤ ∑ z∈S,a z:=by omega
  have hmul:=Nat.mul_le_mul_left T hstep
  rw[Nat.mul_add,Nat.mul_one] at hmul
  omega
 ·have hsingle:a z ≤ ∑ z∈S,a z:=Finset.single_le_sum (fun _ _=> Nat.zero_le _) hz
  have hh:=Nat.mul_le_mul_left T hsingle
  dsimp[m]
  omega
 ·have he:((T*(C*σ):ℕ):ℤ)-(T*(C*U):ℕ) =
    (T:ℤ)*C*((σ:ℤ)-U):=by push_cast;ring
  rw[he]
  exact uBFb (normalDefect R ω y (A z) w D) ((σ:ℤ)-U)
   C T (a z) ρ (hN z hz) (sub_pos.mpr (by exact_mod_cast hσU))
   hC hT (hslope z hz) hρ
def missingE (h d μ:ℕ):=2*h*d/μ+1
theorem leading (h d μ:ℕ) (hh:0<h) (hμ:0<μ) (hμh:μ≤h):
  quad h d μ (missingE h d μ) (2*h)<2*h*(2*h-μ)*missingE h d μ:=by
 have he:2*h*d<μ*missingE h d μ:=Nat.lt_mul_div_succ _ hμ
 have hm:=Nat.mul_lt_mul_of_pos_left he hh
 have ht:=congrArg (fun x=> h*x*missingE h d μ) (Nat.sub_add_cancel hμh)
 have hu:=congrArg (fun x=> h*x*missingE h d μ) (Nat.sub_add_cancel (by omega:μ≤2*h))
 unfold quad
 nlinarith only[hm,ht,hu]
end
end ProximityPrize.SubmissionBinaryLower.u9o
end
end
