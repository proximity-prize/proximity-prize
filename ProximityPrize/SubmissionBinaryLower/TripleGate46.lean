import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
open Polynomial B6407ExteriorHasse
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem operator_zero_on {I:Type*} (x:I↪K) (y:I→ K) (high:Finset I)
  (a c M κ:K[X]) (hκ:hasseDeriv 2 M=κ*M.derivative) (kd:κ.natDegree≤0)
  (cube: ∀ i∈high,(X-C (x i))^3∣a*(C (y i))^4+c)
  (dom: ∀ i∈high,M.eval (x i)=0)
  (degree:2*a.natDegree+M.natDegree+c.natDegree<4*high.card):
  op a κ (M*c)=0:=by
 let x': ↥high ↪ K:=⟨fun i=> x i.val,x.injective.comp Subtype.val_injective⟩
 apply operator_zero x' (fun i=> y i.val) a c M κ hκ kd
  (fun i=> cube i.val i.property) (fun i=> dom i.val i.property)
 simpa only [Fintype.card_coe] using degree
theorem op_common_factor (g a κ J:K[X]):
  op (g*a) κ (g*J)=g^3*op a κ J:=by
 unfold op
 simp only[hasse2_mul,derivative_mul]
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination two*(g^2*a^2*g.derivative*J.derivative+
  (g^2*a^2*hasseDeriv 2 g+g*a^2*g.derivative^2+
   2*g^2*a*a.derivative*g.derivative+κ*g^2*a^2*g.derivative)*J)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
namespace ProximityPrize.SubmissionBinaryLower.B6407P0Profile
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
section
private theorem count_mixed_orders {F:Type*} [Field F] (j:K→+*F) (inj:Function.Injective j)
  (R:F[X]) (rn:R≠0) (inside:I→ℕ) (outside:Finset F) (r:F→ℕ)
  (apart: ∀ x∈outside,∀ i:I,j (BinaryIRSProfile.domain i)≠x)
  (original: ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
  (exterior: ∀ x∈outside,(X-C x)^(r x)∣R):
  (∑ i,inside i)+(∑ x∈outside,r x)≤ R.natDegree:=by
 classical
 let Nodes:=I ⊕ (↥outside)
 let point:Nodes→ F:=Sum.elim (fun i=> j (BinaryIRSProfile.domain i)) Subtype.val
 let ord:Nodes→ℕ:=Sum.elim inside (fun x=> r x.val)
 have distinct:Function.Injective point:=by
  intro a b e
  rcases a with i|x<;>rcases b with k|y
  ·exact congrArg Sum.inl (BinaryIRSProfile.domain.injective (inj e))
  ·exact (apart y.val y.property i e).elim
  ·exact (apart x.val x.property k e.symm).elim
  ·exact congrArg Sum.inr (Subtype.ext e)
 have dvd (i:Nodes) (_:i∈(Finset.univ:Finset Nodes)):(X-C (point i))^(ord i)∣R:=by
  rcases i with i|x
  ·exact original i
  ·exact exterior x.val x.property
 have b:=B6407Table4Common.sum_ord_le_natDegree_of_dvd Finset.univ point distinct R rn ord dvd
 change (∑ i:Nodes,ord i)≤ R.natDegree at b
 rw[Fintype.sum_sum_type] at b
 simp only[Nodes,ord,Sum.elim_inl,Sum.elim_inr,Finset.sum_coe_sort] at b
 exact b
private theorem count_orders {F:Type*} [Field F] (j:K→+*F) (inj:Function.Injective j)
  (R:F[X]) (rn:R≠0) (inside:I→ℕ) (outside:Finset F) (r:ℕ)
  (apart: ∀ x∈outside,∀ i:I,j (BinaryIRSProfile.domain i)≠x)
  (original: ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
  (exterior: ∀ x∈outside,(X-C x)^r∣R):
  (∑ i,inside i)+r*outside.card≤ R.natDegree:=by
 have b:=count_mixed_orders j inj R rn inside outside (fun _=> r) apart original exterior
 simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm r] using b
noncomputable def fitLoad (D:KerD45Data):ℕ:=
 ∑ i∈D.Az,(2*D.k i-1)
theorem exterior_content_card_le {D:KerD45Data} (T:Finset L)
  (away: ∀ x∈T,∀ i:I,ι (BinaryIRSProfile.domain i)≠x)
  (roots: ∀ x∈T,((spatialContent D).map ι).eval x=0):
  T.card≤ D.W_F-wY+1-fitLoad D:=by
 let f:=D.f1.eval D.P
 let F:=f.map ι
 have fn:F≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.f1_eval_P_ne_zero
 have dv:spatialContent D∣f:=by
  have d10:spatialContent D∣EuclideanDomain.gcd (D.gj 1) (D.gj 0):=EuclideanDomain.gcd_dvd_right _ _
  have dj: ∀ j:Fin 3,spatialContent D∣D.gj j:=by
   intro j
   fin_cases j
   ·exact d10.trans (EuclideanDomain.gcd_dvd_right _ _)
   ·exact d10.trans (EuclideanDomain.gcd_dvd_left _ _)
   ·exact content_dvd_g2 D
  unfold f
  rw[D.f1_eq_sum,←coe_evalRingHom,map_sum]
  apply Finset.dvd_sum
  intro j _
  simp only[coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
  exact dvd_mul_of_dvd_left (dj j) _
 let inside (i:I):=if i∈D.Az then 2*D.k i-1 else 0
 have original (i:I):(X-C (ι (BinaryIRSProfile.domain i)))^(inside i)∣F:=by
  unfold inside
  split_ifs with h
  ·have d:=_root_.map_dvd (Polynomial.mapRingHom ι) (D.pow_dvd_f1_eval_P i h)
   simpa only [F,f,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C] using d
  ·rw[pow_zero]
   exact one_dvd _
 have extra (x:L) (hx:x∈T):(X-C x)^1∣F:=by
  rw[pow_one]
  exact (dvd_iff_isRoot.mpr (roots x hx)).trans (_root_.map_dvd (mapRingHom ι) dv)
 have q:=count_orders ι ι.injective F fn inside T 1 away original extra
 have sum_eq:(∑ i,inside i)=fitLoad D:=by
  unfold inside fitLoad
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
 rw[sum_eq,one_mul,natDegree_map_eq_of_injective ι.injective] at q
 have d:=q.trans D.natDegree_f1_eval_P_le
 omega
noncomputable def highPlaneSites {D:KerD45Data} (S:KerD45Syzygy D):Finset I:=
 (planeIndices S).filter (fun i=> 2≤ D.k i)
end
section
private theorem receiverOrder46 (D:KerD45Data) (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣
   D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have f1_at:D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
  rw[D.f1_eq_sum,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring
 have shift:(D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0:=by
  rw[coeff_zero_eq_eval_zero]
  unfold shiftBi
  rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
  simpa only [coe_compRingHom,C_comp] using e
 rw[←f1_at]
 apply pow_dvd_of_shift_coeff_zero _ x _
 intro j hj
 rw[shift]
 exact (D.local_biMult_f0_f1 i).2 j 0 (by omega)
private theorem order46 (a b c δ R M κ:K[X]) (x y:K)
  (hκ:hasseDeriv 2 M=κ*M.derivative) (flat:δ.derivative=0)
  (dom:M.eval x=0) (lead:(X-C x)∣a) (mid:(X-C x)^2∣b)
  (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) ∧
  (R.eval x=δ.eval x*y→(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have mid1:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans mid
 have low:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans root)
   (dvd_add (dvd_mul_of_dvd_left lead ((C y)^4)) (dvd_mul_of_dvd_left mid1 ((C y)^2)))
  rwa [add_sub_cancel_left] at d
 obtain ⟨A,ha⟩: ∃ A,a=ℓ*A:=lead
 obtain ⟨B,hb⟩: ∃ B,b=ℓ*B:=mid1
 obtain ⟨G,hc⟩: ∃ G,c=ℓ*G:=low
 have mb:ℓ∣B:=by
  rw[hb,pow_two] at mid
  exact (mul_dvd_mul_iff_left ln).mp mid
 have rc:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply (mul_dvd_mul_iff_left ln).mp
  rw[mul_add,mul_add,← mul_assoc,← mul_assoc ℓ B,← ha,← hb,← hc,← pow_succ']
  exact root
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  B6407ZeroMiddle.op_common_factor]
 refine ⟨dvd_mul_right _ _,fun on=> ?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (op_local_dvd A B G δ R M κ hκ flat x y dom on
  (dvd_iff_isRoot.mp mb) rc)
private theorem weight_sum46 {J:Type*} [Fintype J] [DecidableEq J] (G:Finset J) (k:J→ℕ):
  (∑ i,((if i∈G then 4 else 0)+(if 3≤ k i then 3 else 0))) =
   4*G.card+3*(Finset.univ.filter fun i=> 3≤k i).card:=by
 have ge:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
 rw[Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,ge,
  Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
 ring
theorem order46_profile {D:KerD45Data} (S:KerD45Syzygy D)
  (budget:2*(D.gj 2).natDegree+
   (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree <
    4*(highPlaneSites S).card+3*D.n3):
  ∃ κ:K[X],κ.natDegree≤0∧hasseDeriv 2 Ndom=κ*Ndom.derivative ∧
   op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0:=by
 obtain ⟨κ,kd,hκ⟩:=locator_operator_coefficient
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let G:=highPlaneSites S
 let H:=Ndom*(b*S.R^2+c*δ^2)
 let P:=op a κ H
 refine ⟨κ,kd,hκ,?_⟩
 change P=0
 by_contra pn
 let w (i:I):=(if i∈G then 4 else 0)+(if 3≤ D.k i then 3 else 0)
 have dv (i:I) (_:i∈(Finset.univ:Finset I)):
   (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have rb:=receiverOrder46 D i
  have md:=B6407HighThreeProfile.native_middle_contact (D:=D) i
  by_cases three:3≤ D.k i
  ·have ad:(X-C (BinaryIRSProfile.domain i))∣a:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1≤2*D.k i-5)).trans (D.pow_dvd_g2_of_k i)
   have dd:=order46 a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
    (derivative_comp_square _) (locator_root i) ad
    ((pow_dvd_pow _ (by omega:2≤2*D.k i-3)).trans md)
    ((pow_dvd_pow _ (by omega:4≤2*D.k i-1)).trans rb)
   by_cases good:i∈G
   ·simp only[w,if_pos good,if_pos three]
    exact dd.2 (in_plane_value S (Finset.mem_filter.mp good).1)
   ·simp only[w,if_neg good,if_pos three]
    exact dd.1
  by_cases good:i∈G
  ·obtain ⟨on,high⟩:=Finset.mem_filter.mp good
   have bd:(X-C (BinaryIRSProfile.domain i))∣b:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1≤2*D.k i-3)).trans md
   simp only[w,if_pos good,if_neg three]
   exact op_local_dvd a b c δ S.R Ndom κ hκ (derivative_comp_square _)
    (BinaryIRSProfile.domain i) (D.y i) (locator_root i) (in_plane_value S on)
    (dvd_iff_isRoot.mp bd) ((pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans rb)
  ·simp[w,good,three]
 have low:=sum_ord_le_natDegree_of_dvd Finset.univ BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective P pn w dv
 have eq: ∑ i,w i=4*G.card+3*D.n3:=by
  unfold KerD45Data.n3
  exact weight_sum46 G D.k
 rw[eq] at low
 exact (not_le_of_gt ((op_degree a κ H a.natDegree H.natDegree le_rfl kd le_rfl).trans_lt budget)) low
