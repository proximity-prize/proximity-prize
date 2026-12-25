import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407

section Batch68TripleGate46
set_option linter.all false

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
end
end ProximityPrize.SubmissionBinaryLower.B6407P0Profile
end Batch68TripleGate46

section Batch68GroupOfNativePlaceBetaSource6407
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407ProfileTowerMinors
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open B6407Table4Common.KerD45Syzygy
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private theorem gj_product_derivative (D:KerD45Data) (i j:Fin 3):
  (D.gj i*D.gj j).derivative=(D.Cj i*D.Bj j+D.Cj j*D.Bj i).comp (X^2):=by
 rw[derivative_mul,gj_derivative,gj_derivative]
 unfold KerD45Data.gj
 rw[add_comp,mul_comp,mul_comp]
 linear_combination CharTwo.add_self_eq_zero (X*(D.Bj i).comp (X^2)*(D.Bj j).comp (X^2))
theorem native_Wronskians {D:KerD45Data} (S:KerD45Syzygy D):
  let δ:=S.p.comp (X^2)
  (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) ∧
  (D.gj 2*D.gj 0).derivative=δ*S.M20.comp (X^2) ∧
  (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2):=by
 dsimp only
 refine ⟨?_,?_,?_⟩
 ·rw[gj_product_derivative,←mul_comp,S.p_mul_M21]
 ·rw[gj_product_derivative,←mul_comp,S.p_mul_M20]
 ·rw[gj_product_derivative,←mul_comp,S.p_mul_M10]
theorem natDegree_square_Wronskian {D:KerD45Data} (S:KerD45Syzygy D)
  (q:K[X]) (qn:q≠0) (square:q^2=(D.gj 2*D.gj 1).derivative):
  2*q.natDegree=(S.p.comp (X^2)).natDegree+2*S.M21.natDegree:=by
 have e:=square.trans (native_Wronskians S).1
 have ne:(S.p.comp (X^2))*S.M21.comp (X^2)≠0:=e ▸ pow_ne_zero 2 qn
 have n:=congrArg natDegree e
 rw[natDegree_pow,natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
  natDegree_comp_X_sq S.M21] at n
 exact n
section Abstract
variable {F:Type*} [Field F] [CharP F 2]
theorem k_square (d p q r M k m₂₁ m₂₀ m₁₀ Q:F)
  (hp:p^2=d*m₂₀) (hq:q^2=d*m₂₁) (hr:r^2=d*m₁₀)
  (qf:Q=m₂₀^2+m₂₁*m₁₀) (hk:M^2*k=p^2+q*r):
  M^4*k^2=d^2*Q:=by
 calc
  _=(M^2*k)^2:=by ring
  _=_:=by rw[hk,add_pow_char _ _ 2,mul_pow,hp,hq,hr,qf];ring
theorem cleared_shifted_minor (d n q r v m₂₁ m₁₀ P:F)
  (dn:d≠0) (vp:v=n/d) (hq:q^2=d*m₂₁) (hr:r^2=d*m₁₀)
  (pf:P=d^4*m₁₀+n^4*m₂₁):
  d^4*(r+q*v^2)^2=d*P:=by
 rw[add_pow_char _ _ 2,mul_pow,hr,hq,vp,pf]
 field_simp
theorem shifted_minor_quotient (d n q r v m₂₁ m₁₀ P M e:F)
  (dn:d≠0) (Mn:M≠0) (vp:v=n/d)
  (hq:q^2=d*m₂₁) (hr:r^2=d*m₁₀)
  (pf:P=d^4*m₁₀+n^4*m₂₁) (ef:e=(r+q*v^2)/M^2):
  d^3*M^4*e^2=P:=by
 have h:=cleared_shifted_minor d n q r v m₂₁ m₁₀ P dn vp hq hr pf
 apply mul_left_cancel₀ dn
 calc
  _=d^4*(r+q*v^2)^2:=by rw[ef];field_simp
  _=_:=h
end Abstract
theorem native_Q2_comp {D:KerD45Data} (S:KerD45Syzygy D):
  S.Q2.comp (X^2)=
   (S.M20.comp (X^2))^2+S.M21.comp (X^2)*S.M10.comp (X^2):=by
 unfold KerD45Syzygy.Q2
 rw[add_comp,pow_comp,mul_comp]
theorem native_P0_comp {D:KerD45Data} (S:KerD45Syzygy D):
  S.P0.comp (X^2)=
   (S.p.comp (X^2))^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2):=by
 unfold KerD45Syzygy.P0
 rw[add_comp,mul_comp,mul_comp,pow_comp,pow_comp,S.q_comp_X_sq]
 ring
private theorem native_delta_ne_zero {D:KerD45Data} (S:KerD45Syzygy D):
  planeMap (S.p.comp (X^2))≠0:=by
 intro z
 have zp:S.p.comp (X^2)=0:=
  IsFractionRing.injective K[X] E (z.trans (map_zero planeMap).symm)
 exact S.hp ((comp_X_sq_eq_zero_iff _).mp zp)
theorem mapped_native_k_square {D:KerD45Data} (S:KerD45Syzygy D)
  (p q r M k:E) (hp:p^2=planeMap (D.gj 2*D.gj 0).derivative)
  (hq:q^2=planeMap (D.gj 2*D.gj 1).derivative)
  (hr:r^2=planeMap (D.gj 1*D.gj 0).derivative)
  (hk:M^2*k=p^2+q*r):
  M^4*k^2=(planeMap (S.p.comp (X^2)))^2*planeMap (S.Q2.comp (X^2)):=by
 obtain ⟨ab,ac,bc⟩:=native_Wronskians S
 rw[ac,map_mul] at hp
 rw[ab,map_mul] at hq
 rw[bc,map_mul] at hr
 have q2:=congrArg planeMap (native_Q2_comp S)
 simp only[map_add,map_mul,map_pow] at q2
 exact k_square _ p q r M k _ _ _ _ hp hq hr q2 hk
theorem mapped_native_shifted_minor {D:KerD45Data} (S:KerD45Syzygy D)
  (q r M e:E) (Mn:M≠0)
  (hq:q^2=planeMap (D.gj 2*D.gj 1).derivative)
  (hr:r^2=planeMap (D.gj 1*D.gj 0).derivative)
  (ef:e=(r+q*(planeValue S)^2)/M^2):
  (planeMap (S.p.comp (X^2)))^3*M^4*e^2=planeMap (S.P0.comp (X^2)):=by
 obtain ⟨ab,_,bc⟩:=native_Wronskians S
 rw[ab,map_mul] at hq
 rw[bc,map_mul] at hr
 have p0:=congrArg planeMap (native_P0_comp S)
 simp only[map_add,map_mul,map_pow] at p0
 exact shifted_minor_quotient _ _ q r _ _ _ _ M e
  (native_delta_ne_zero S) Mn rfl hq hr p0 ef
end ProximityPrize.SubmissionBinaryLower.B6407ProfileTowerMinors
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407HighThreeProfile
open B6407ProfileTowerMinors B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407ScaledShearPullback
open scoped Classical BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def nativeHighSites (D:KerD45Data):Finset I:=
 Finset.univ.filter fun i=> 2≤ D.k i
theorem nativeHighSites_card (D:KerD45Data):(nativeHighSites D).card=D.n2+D.n3:=by
 let highTwo:=(Finset.univ:Finset I).filter fun i=> D.k i=2
 let highThree:=(Finset.univ:Finset I).filter fun i=> 3≤ D.k i
 have highEq:nativeHighSites D=highTwo ∪ highThree:=by
  ext i
  simp only[nativeHighSites,highTwo,highThree,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  omega
 have dis:Disjoint highTwo highThree:=Finset.disjoint_left.mpr (fun i h₂ h₃=> by
  have p:=(Finset.mem_filter.mp h₂).2
  have q:=(Finset.mem_filter.mp h₃).2
  omega)
 rw[highEq,Finset.card_union_of_disjoint dis]
 have t:highTwo.card=D.n2:=by
  unfold n2
  apply congrArg Finset.card
  ext i
  simp only[highTwo,Finset.mem_filter]
 have h:highThree.card=D.n3:=by
  unfold n3
  apply congrArg Finset.card
  ext i
  simp only[highThree,Finset.mem_filter]
 rw[t,h]
theorem native_middle_root_of_high_site {D:KerD45Data} (i:I) (hi:2≤ D.k i):
  (D.gj 1).eval (BinaryIRSProfile.domain i)=0:=by
 apply dvd_iff_isRoot.mp
 rw[← pow_one (X-C (BinaryIRSProfile.domain i))]
 exact (pow_dvd_pow _ (by omega:1≤2*D.k i-3)).trans (native_middle_contact (D:=D) i)
theorem native_middle_wronskian_nonzero {D:KerD45Data} (bn:D.gj 1≠0)
  (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261):
  (D.gj 2*D.gj 1).derivative≠0:=by
 intro deriv
 let a:=D.gj 2
 let b:=D.gj 1
 obtain ⟨g,sq⟩:=(derivative_eq_zero_iff_sq (a*b)).mp deriv
 have gn:g≠0:=by
  intro h
  rw[h,zero_pow (by decide:2≠0)] at sq
  exact (mul_ne_zero D.g2_ne_zero bn) sq
 let high:=nativeHighSites D
 have roots (i:I) (hi:i∈high):(X-C (BinaryIRSProfile.domain i))^1∣g:=by
  let x:=BinaryIRSProfile.domain i
  have oi:2≤D.k i:=(Finset.mem_filter.mp hi).2
  have bv:=native_middle_root_of_high_site i oi
  have v:=congrArg (eval x) sq
  rw[eval_mul,eval_pow,bv,mul_zero] at v
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp v.symm)
 have rootCount:=sum_ord_le_natDegree_of_dvd high BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective g gn (fun _=> 1) roots
 have rootCount':D.n2+D.n3≤g.natDegree:=by
  simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,high,nativeHighSites_card] using rootCount
 have d:=congrArg natDegree sq
 rw[natDegree_mul D.g2_ne_zero bn,natDegree_pow] at d
 have la:=D.natDegree_gj_le 2
 have lb:=D.natDegree_gj_le 1
 have lo:=D.hWF_lo
 have num:=D.n_sum_eq_N
 norm_num[wY,N] at gate la lb lo num
 omega
theorem native_M21_nonzero_of_middle {D:KerD45Data} (S:KerD45Syzygy D)
  (bn:D.gj 1≠0) (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261):S.M21≠0:=by
 intro m
 have p:=(native_Wronskians S).1
 rw[m,zero_comp,mul_zero] at p
 exact native_middle_wronskian_nonzero bn gate p
theorem native_P0_zero_of_middle_zero {D:KerD45Data} (S:KerD45Syzygy D) (bz:D.gj 1=0):
  S.P0=0:=by
 let δ:=S.p.comp (X^2)
 have dn:δ≠0:=fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z)
 obtain ⟨ab,_,bc⟩:=native_Wronskians S
 change (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) at ab
 change (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2) at bc
 rw[bz,mul_zero,derivative_zero] at ab
 rw[bz,zero_mul,derivative_zero] at bc
 have m21:=(comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp ab.symm).resolve_left dn)
 have m10:=(comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp bc.symm).resolve_left dn)
 apply (comp_X_sq_eq_zero_iff _).mp
 simp only[native_P0_comp S,m21,m10,zero_comp,mul_zero,add_zero]
theorem native_wronskian_square_roots {D:KerD45Data} (bn:D.gj 1≠0)
  (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261):
  ∃ p q r:K[X],q≠0∧p^2=(D.gj 2*D.gj 0).derivative ∧
   q^2=(D.gj 2*D.gj 1).derivative∧r^2=(D.gj 1*D.gj 0).derivative:=by
 have square (A:K[X]): ∃ Q:K[X],A.derivative=Q^2:=
  (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero A)
 obtain ⟨p,hp⟩:=square (D.gj 2*D.gj 0)
 obtain ⟨q,hq⟩:=square (D.gj 2*D.gj 1)
 obtain ⟨r,hr⟩:=square (D.gj 1*D.gj 0)
 have qn:q≠0:=fun z=> native_middle_wronskian_nonzero bn gate (by rw[hq,z,zero_pow (by decide)])
 exact ⟨p,q,r,qn,hp.symm,hq.symm,hr.symm⟩
end
section
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407TerminalResultant B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
noncomputable def nativeBetaCoefficient (D:KerD45Data):E:=
 planeMap (D.gj 2*D.gj 1)/planeMap Ndom
theorem native_beta_source_polynomials {D:KerD45Data} (bn:D.gj 1≠0)
  (gate:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (q:K[X]) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (nonsquare:rationalDerivative (nativeBetaCoefficient D)≠0)
  (L:E) (ratio:L^2=planeMap q/rationalOdd (nativeBetaCoefficient D))
  (flat:rationalDerivative L=0):
  ∃ d e Mn:K[X],d≠0∧e≠0∧IsCoprime d e∧L=(planeMap d/planeMap e)^2 ∧
   Mn=Ndom*e^8+d^8∧Mn.derivative=C (Ndom.coeff 1)*e^8∧Squarefree Mn ∧
   d.natDegree=262144+e.natDegree∧8*e.natDegree+1≤ Mn.natDegree ∧
   let f₁:=rationalOdd (nativeBetaCoefficient D)/(planeMap e)^4
   planeMap q=f₁*(planeMap d)^4 ∧
    planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D=f₁^2*planeMap Mn ∧
    (q.natDegree:ℤ)=1048576+spatialDegree f₁+4*e.natDegree:=by
 let f:=nativeBetaCoefficient D
 let O:=rationalOdd f
 have On:O≠0:=fun z=> nonsquare (by change O^2=0;simp[z])
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have qn:q≠0:=fun z=> native_middle_wronskian_nonzero bn gate (by rw[← qd,z,zero_pow (by decide)])
 have Mdeg:=locator_degree
 have Mn:Ndom≠0:=fun z=> by rw[z,natDegree_zero] at Mdeg;omega
 have Mn':=nz _ Mn
 have ABnon:=mul_ne_zero D.g2_ne_zero bn
 have fn:f≠0:=div_ne_zero (nz _ ABnon) Mn'
 have prod:planeMap Ndom*f=planeMap (D.gj 2*D.gj 1):=by
  unfold f nativeBetaCoefficient
  field_simp
 have qform:rationalDerivative (planeMap Ndom*f)=(planeMap q)^2:=by
  rw[prod,rationalDerivative_algebraMap,← qd,map_pow]
 obtain ⟨Mdot,lam_ne,_⟩:=locator_structure
 obtain ⟨d,e,MnPoly,dn,en,cop,le,eq,Md,sqf,qform',src⟩:=beta_denominator_normal_form
  Ndom (Ndom.coeff 1) lam_ne (planeMap q) O f L On (nz _ qn) Mdot rfl qform ratio flat
 let f₁:=O/(planeMap e)^4
 have fdeg:spatialDegree f<(Ndom.natDegree:ℤ)+2*spatialDegree O:=by
  let high:=(nativeHighSites D).map BinaryIRSProfile.domain
  have ph (x:K) (hx:x∈high):((D.gj 2*D.gj 1)).eval x=0:=by
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
   rw[eval_mul,native_middle_root_of_high_site i (Finset.mem_filter.mp hi).2,mul_zero]
  have mh (x:K) (hx:x∈high):Ndom.eval x=0:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   exact locator_root i
  have degO:=degree_of_quotient_derivative_square_root (D.gj 2*D.gj 1) Ndom Mn O On rfl high ph mh
  simp only[high,Finset.card_map,nativeHighSites_card,Mdeg] at degO
  have dega:=D.natDegree_gj_le 2
  have degb:=D.natDegree_gj_le 1
  have lo:=D.hWF_lo
  have nsum:=D.n_sum_eq_N
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at dega
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at degb
  change 5242875≤ D.W_F+1 at lo
  change D.n0+D.n1+D.n2+D.n3=2097152 at nsum
  change D.W_F+1-5242875+2*(D.n0+D.n1)<510261 at gate
  change spatialDegree (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)<_
  rw[spatialDegree_div (nz _ ABnon) Mn',spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.g2_ne_zero bn,Mdeg]
  omega
 have qSq:(planeMap q)^2=planeMap (C (Ndom.coeff 1))*f+planeMap Ndom*O^2:=by
  rw[← qform,rationalDerivative_mul,rationalDerivative_algebraMap,Mdot]
  rfl
 have qr:planeMap q/O=(planeMap d/planeMap e)^4:=by
  rw[← ratio,le,← pow_mul]
 obtain ⟨dd,md,dq⟩:=beta_denominator_degree_links Ndom d e MnPoly (Ndom.coeff 1) lam_ne
  (planeMap q) O f (nz _ qn) On fn dn en Mn qSq qr Mdeg Md fdeg
 have f₁d:spatialDegree f₁=spatialDegree O-4*e.natDegree:=by
  unfold f₁
  rw[spatialDegree_div On (pow_ne_zero 4 (nz _ en)),spatialDegree_pow (nz _ en),spatialDegree_algebraMap]
  norm_num
 rw[spatialDegree_algebraMap] at dq
 refine ⟨d,e,MnPoly,dn,en,cop,le,eq,Md,sqf,dd,md,qform',src,?_⟩
 change (q.natDegree:ℤ)=1048576+spatialDegree f₁+4*e.natDegree
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
end Batch68GroupOfNativePlaceBetaSource6407

section Batch68GroupOfNativePlaceSquareBranch6407
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407ExteriorNative B6407ExteriorHasse B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy
open B6407HasseEliminant B6407TerminalResultant B6401Params B6407P0Profile
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
section
private theorem hasse2_derivative_eq_hasse3 (P:K[X]):
  hasseDeriv 2 P.derivative=hasseDeriv 3 P:=by
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 1) P
 simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e
 change _=3 • _ at e
 have h:((3:ℕ):K[X])=1:=by
  have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  norm_cast at two ⊢
 simpa only [nsmul_eq_mul,h,one_mul] using e
private theorem fourth_of_flat (P:K[X]) (hd:P.derivative=0)
  (h₂:hasseDeriv 2 P=0): ∃ U:K[X],P=U^4:=by
 obtain ⟨Q,hq⟩:=(derivative_eq_zero_iff_sq P).mp hd
 rw[hq,hasse2_square] at h₂
 obtain ⟨U,hu⟩:=(derivative_eq_zero_iff_sq Q).mp (sq_eq_zero_iff.mp h₂)
 exact ⟨U,by rw[hq,hu,← pow_mul]⟩
private theorem L_mul_cube (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[hasse2_mul,hasse2_square,derivative_mul,derivative_square,zero_mul,zero_add]
 ring
theorem polynomial_fourth_components (P M κ:K[X]) (μ:K) (μn:μ≠0)
  (md:M.derivative=C μ) (kd:κ.derivative=0)
  (mh:hasseDeriv 2 M=κ*M.derivative) (flat:L κ P=0):
  ∃ A B:K[X],P=A^4+M*B^4:=by
 have p3:hasseDeriv 3 P=0:=by
  have e:=congrArg Polynomial.derivative flat
  rw[L,derivative_add,derivative_hasse2,derivative_mul,kd,
   B6407ScaledShearPullback.derivative_twice_zero,derivative_zero,zero_mul,mul_zero,
   add_zero,add_zero] at e
  exact e
 let Q:=C μ⁻¹*P.derivative
 have qd:Q.derivative=0:=by
  simp[Q,derivative_mul,B6407ScaledShearPullback.derivative_twice_zero]
 have q₂:hasseDeriv 2 Q=0:=by
  simp[Q,hasse2_mul,hasseDeriv_C,hasse2_derivative_eq_hasse3,p3]
 obtain ⟨B,b⟩:=fourth_of_flat Q qd q₂
 have pd:P.derivative=M.derivative*B^4:=by
  rw[md,← b]
  unfold Q
  rw[← mul_assoc,← map_mul,mul_inv_cancel₀ μn,map_one,one_mul]
 have p₂:hasseDeriv 2 P=hasseDeriv 2 M*B^4:=by
  rw[mh,mul_assoc,← pd]
  unfold L at flat
  exact eq_neg_of_add_eq_zero_left flat |>.trans (CharTwo.neg_eq _)
 let J:=P-M*B^4
 have jd:J.derivative=0:=by
  simp only[J,derivative_sub,derivative_mul,derivative_fourth,mul_zero,add_zero,
   ← pd,sub_self]
 have j₂:hasseDeriv 2 J=0:=by
  simp only[J,map_sub,hasse2_mul,derivative_fourth,hasse2_fourth,mul_zero,add_zero,
   ← p₂,sub_self]
 obtain ⟨A,hA⟩:=fourth_of_flat J jd j₂
 exact ⟨A,B,by exact sub_eq_iff_eq_add.mp hA⟩
theorem native_fourth_normal_form_of_hasse_gate {D:KerD45Data} (S:KerD45Syzygy D)
  (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (gate:op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0):
  ∃ R T:E,(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let M:=Ndom
 let H:=δ^4*c+δ^2*S.R^2*b+S.R^4*a
 have hg:op a κ (M*H)=0:=by
  have e:M*H=δ^2*(M*(b*S.R^2+c*δ^2))+S.R^4*(a*M):=by
   dsimp only[H]
   ring
  rw[e,op_add,op_mul_flat _ _ _ _ (derivative_square _) (by
   rw[hasse2_square,show δ.derivative=0 from derivative_comp_square _,zero_pow (by decide)]),
   op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),op_aM _ _ _ mh]
  change op a κ (M*(b*S.R^2+c*δ^2))=0 at gate
  rw[gate,mul_zero,mul_zero,add_zero]
 obtain ⟨md,μn,_⟩:=locator_structure
 obtain ⟨A,B,parts⟩:=polynomial_fourth_components (a^3*(M*H)) M κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh (by rw[L_mul_cube,hg,mul_zero])
 have nz (p:K[X]) (hp:p≠0):planeMap p≠0:=
  fun h=> hp ((IsFractionRing.injective K[X] E) (h.trans (map_zero planeMap).symm))
 have an:planeMap a≠0:=nz _ D.g2_ne_zero
 have dn:planeMap δ≠0:=nz _ (fun h=> S.hp ((comp_X_sq_eq_zero_iff _).mp h))
 have mn:planeMap M≠0:=nz _ (fun h=> μn (C_eq_zero.mp (by
  change Ndom=0 at h
  rw[← md,h,derivative_zero])))
 refine ⟨planeMap A/(planeMap a*planeMap M*planeMap δ),
  planeMap B/(planeMap a*planeMap M*planeMap δ), ?_⟩
 have e:=congrArg planeMap parts
 simp only[map_mul,map_pow,map_add] at e
 rw[(mapped_native_contact_forms S).1]
 simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 change (planeMap a*(planeMap S.R/planeMap δ)^4 +
   planeMap b*(planeMap S.R/planeMap δ)^2+planeMap c)/planeMap a=_
 calc
  _=(planeMap a^3*(planeMap M*planeMap H)) /
    (planeMap a^4*planeMap M*planeMap δ^4):=by
   simp only[H,map_add,map_mul,map_pow]
   field_simp
   ring
  _=_:=by
   rw[e]
   field_simp
   dsimp only[M]
   ring
private theorem card_highPlaneSites {D:KerD45Data} (S:KerD45Syzygy D):
  (highPlaneSites S).card=S.n2U+S.n3U:=by
 classical
 let s:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=> D.k i=2∧S.isU0 i
 let t:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=> 3≤D.k i∧S.isU0 i
 have dis:Disjoint s t:=by
  apply Finset.disjoint_left.mpr
  intro i hs ht
  have a:=((Finset.mem_filter.mp hs).2).1
  have b:=((Finset.mem_filter.mp ht).2).1
  omega
 have e:highPlaneSites S=s ∪ t:=by
  ext i
  simp only[highPlaneSites,planeIndices,Finset.mem_union,s,t,Finset.mem_filter,
   Finset.mem_univ,true_and]
  constructor
  ·rintro ⟨hu,hi⟩
   by_cases h₂:D.k i=2
   ·exact Or.inl ⟨h₂,hu⟩
   ·exact Or.inr ⟨by omega,hu⟩
  ·rintro (⟨hi,hu⟩ | ⟨hi,hu⟩)<;>exact ⟨hu,by omega⟩
 rw[e,Finset.card_union_of_disjoint dis]
 have s_card:s.card=S.n2U:=by
  unfold n2U
  apply congrArg Finset.card
  ext i
  simp only[s,Finset.mem_filter]
 have t_card:t.card=S.n3U:=by
  unfold n3U
  apply congrArg Finset.card
  ext i
  simp only[t,Finset.mem_filter]
 rw[s_card,t_card]
theorem native_hasse_budget_of_profile {D:KerD45Data} (S:KerD45Syzygy D)
  (gate:7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY):
  2*(D.gj 2).natDegree +
   (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree<4*(highPlaneSites S).card+3*D.n3:=by
 classical
 let δ:=S.p.comp (X^2)
 let e:=max δ.natDegree (S.R.natDegree-wY)
 have lo:=D.hWF_lo
 have pd:=S.two_mul_natDegree_p_add_Q2_le
 have rd:=R_degree_plus_Q2_native S
 have dδ:δ.natDegree+S.Q2.natDegree≤2*D.W_F-6*wY:=by
  simpa only [δ,natDegree_comp_X_sq] using pd
 have redis:(S.R.natDegree-wY)+S.Q2.natDegree≤2*D.W_F-6*wY+1:=by
  omega
 have eb:e+S.Q2.natDegree≤2*D.W_F-6*wY+1:=by
  change max δ.natDegree (S.R.natDegree-wY)+S.Q2.natDegree≤_
  rw[← max_add_add_right]
  exact max_le (dδ.trans (Nat.le_succ _)) redis
 have eq:=S.Q2_U_bound
 have qlo:4*(D.n2+2*D.n3)≤S.Q2.natDegree+2*(highPlaneSites S).card:=by
  rw[card_highPlaneSites S]
  omega
 have a:=D.natDegree_gj_le 2
 have b:=D.natDegree_gj_le 1
 have c:=D.natDegree_gj_le 0
 norm_num at a b c
 have dR:S.R.natDegree≤wY+e:=by
  have h:S.R.natDegree-wY≤e:=le_max_right _ _
  omega
 have dδe:δ.natDegree≤e:=le_max_left _ _
 have t₁:(D.gj 1*S.R^2).natDegree≤D.W_F+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have t₂:(D.gj 0*δ^2).natDegree≤D.W_F+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have dH:(Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree≤2097152+(D.W_F+1-wY+2*e):=by
  refine natDegree_mul_le.trans ?_
  rw[locator_degree]
  exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le t₁ t₂)) _
 change 2*(D.gj 2).natDegree+(Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree<_
 omega
end
section
def FourthRow47 (D:KerD45Data):Prop:=
 288003*1000000≤1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
def FourthGate47 {D:KerD45Data} (S:KerD45Syzygy D):Prop:=
 ∃ κ:K[X],κ.natDegree≤0∧hasseDeriv 2 Ndom=κ*Ndom.derivative ∧
  op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0
def FourthSquare47 (D:KerD45Data):Prop:=
 C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*(D.gj 2*D.gj 1).derivative
def FourthForm47 (D:KerD45Data):Prop:=
 ∀ S:KerD45Syzygy D,FourthGate47 S∨(S.P0≠0∧¬ FourthSquare47 D∧D.gj 1≠0∧¬ FourthGate47 S)
theorem fourth_gate47 {D:KerD45Data} (S:KerD45Syzygy D)
  (gate:FourthForm47 D) (special:S.P0=0∨FourthSquare47 D):
  FourthGate47 S:=by
 rcases gate S with h|⟨pn,ns,_⟩
 ·exact h
 ·exact False.elim (special.elim pn ns)
theorem native_fourth_normal_form_of_47 {D:KerD45Data} (S:KerD45Syzygy D)
  (gate:FourthForm47 D) (special:S.P0=0∨FourthSquare47 D):
  ∃ R T:E,(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4:=by
 obtain ⟨κ,kd,mh,kill⟩:=fourth_gate47 S gate special
 exact native_fourth_normal_form_of_hasse_gate S κ kd mh kill
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6407ExteriorHasse
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
private theorem cleared_fourth_normalization {F:Type*} [Field F] [CharP F 2]
  (a b c p q M v R T d γ:F[X])
  (pd:p^2=(a*c).derivative) (qd:q^2=(a*b).derivative) (md:M.derivative=γ^4)
  (clear:a*v^4+b*v^2*d^2+c*d^4=a*M^3*R^4+a*M^4*T^4):
  q*v*d+p*d^2=a*M*(γ*R)^2:=by
 have e:=congrArg (fun U:F[X]=> (a*U).derivative) clear
 have lhs:a*(a*v^4+b*v^2*d^2+c*d^4)=(a*v^2)^2+(a*b)*(v*d)^2+(a*c)*d^4:=by ring
 have rhs:a*(a*M^3*R^4+a*M^4*T^4)=(a^2*(M^2*M))*R^4+(a*M^2*T^2)^2:=by ring
 change (a*(a*v^4+b*v^2*d^2+c*d^4)).derivative =
  (a*(a*M^3*R^4+a*M^4*T^4)).derivative at e
 rw[lhs,rhs] at e
 simp only[derivative_add,derivative_mul (f:=a*b),derivative_mul (f:=a*c),
  derivative_mul (f:=a^2*(M^2*M)),derivative_mul (f:=a^2),derivative_mul (f:=M^2),
  derivative_square,derivative_fourth,zero_mul,mul_zero,zero_add,add_zero,
  md,← pd,← qd] at e
 have sq:(q*v*d+p*d^2)^2=(a*M*(γ*R)^2)^2:=by
  rw[add_pow_char _ _ 2]
  linear_combination e
 exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h=> h.trans (CharTwo.neg_eq _))
open B6407Table4Common B6407Table4Common.KerD45Data B6407TerminalResultant B6407ExteriorNative
open B6407ProfileTowerMinors B6401Params B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem native_normalized_plane_fourth {D:KerD45Data} (S:KerD45Syzygy D)
  (p q:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (R T:E) (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ γ:K,γ^4=Ndom.coeff 1 ∧
   planeMap q*planeValue S+planeMap p=
    planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ)*R)^2:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 obtain ⟨Nr,Dr,drn,hr⟩:=IsFractionRing.div_surjective K[X] R
 obtain ⟨Nt,Dt,dtn,ht⟩:=IsFractionRing.div_surjective K[X] T
 let d:=δ*Dr*Dt
 let v:=S.R*Dr*Dt
 let r:=Nr*δ*Dt
 let t:=Nt*δ*Dr
 have nz (f:K[X]) (fn:f≠0):planeMap f≠0:=
  fun h=> fn ((IsFractionRing.injective K[X] E) (by simpa using h))
 have dnδ:δ≠0:=fun h=> S.hp ((comp_X_sq_eq_zero_iff _).mp h)
 have dnDr:=nonZeroDivisors.ne_zero drn
 have dnDt:=nonZeroDivisors.ne_zero dtn
 have dn:d≠0:=mul_ne_zero (mul_ne_zero dnδ dnDr) dnDt
 have dn':=nz d dn
 have δn':=nz δ dnδ
 have Drn':=nz Dr dnDr
 have Dtn':=nz Dt dnDt
 have an':=nz a D.g2_ne_zero
 have hv:planeValue S=planeMap v/planeMap d:=by
  change planeMap S.R/planeMap δ=_
  simp only[d,v,map_mul]
  field_simp
 have hR:R=planeMap r/planeMap d:=by
  rw[← hr]
  simp only[d,r,map_mul]
  field_simp
 have hT:T=planeMap t/planeMap d:=by
  rw[← ht]
  simp only[d,t,map_mul]
  field_simp
 have normalP:a*v^4+b*v^2*d^2+c*d^4=a*Ndom^3*r^4+a*Ndom^4*t^4:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_add,map_mul,map_pow]
  rw[(mapped_native_contact_forms S).1,hv,hR,hT] at normal
  simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
  change (planeMap a*(planeMap v/planeMap d)^4+planeMap b*(planeMap v/planeMap d)^2+
   planeMap c)/planeMap a=_ at normal
  field_simp at normal
  linear_combination normal
 let γ:=(frobEquiv K).symm ((frobEquiv K).symm (Ndom.coeff 1))
 have gamma:γ^4=Ndom.coeff 1:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul]
  dsimp only[γ]
  rw[frobEquiv_symm_sq,frobEquiv_symm_sq]
 have md:Ndom.derivative=(C γ)^4:=by
  rw[locator_structure.1,← map_pow,gamma]
 have e:=cleared_fourth_normalization a b c p q Ndom v r t d (C γ) pd qd md normalP
 have e':=congrArg planeMap e
 simp only[map_add,map_mul,map_pow] at e'
 refine ⟨γ,gamma,?_⟩
 rw[hv,hR]
 field_simp
 linear_combination e'
theorem native_beta_determinant_of_profile {D:KerD45Data} (S:KerD45Syzygy D)
  (p0:S.P0=0) (gate:FourthForm47 D)
  (p q r:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative)
  (qd:q^2=(D.gj 2*D.gj 1).derivative) (rd:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ T rootK:E,T≠0∧rootK≠0∧rootK=planeMap (D.gj 2)*T^2 ∧
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2:=by
 obtain ⟨R,T,normal⟩:=native_fourth_normal_form_of_47 S gate (Or.inl p0)
 obtain ⟨γ,_,form⟩:=native_normalized_plane_fourth S p q pd qd R T normal
 let δ:=S.p.comp (X^2)
 let U:=planeMap (C γ)*R
 let rootK:=planeMap (D.gj 2)*U^2
 have nz (f:K[X]) (hn:f≠0):planeMap f≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have dn:=nz δ (fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z))
 have Mn:planeMap Ndom≠0:=nz _ (fun h=> by
  have d:=(locator_structure.1)
  have hc:=locator_structure.2.1
  rw[h,derivative_zero,coeff_zero,C_0] at d
  exact hc (by rw[h,coeff_zero]))
 have pp:(planeMap p)^2=planeMap (D.gj 2*D.gj 0).derivative:=by rw[← map_pow,pd]
 have qq:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[← map_pow,qd]
 have rr:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[← map_pow,rd]
 have centre:planeMap r=planeMap q*(planeValue S)^2:=by
  let s:=(planeMap r+planeMap q*(planeValue S)^2)/(planeMap Ndom)^2
  have e:=mapped_native_shifted_minor S (planeMap q) (planeMap r) (planeMap Ndom) s Mn qq rr rfl
  rw[p0,zero_comp,map_zero] at e
  have zs:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 3 dn)
   (pow_ne_zero 4 Mn)))
  have h:planeMap r+planeMap q*(planeValue S)^2=0:=
   (div_eq_zero_iff.mp zs).resolve_right (pow_ne_zero 2 Mn)
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 have det:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2:=by
  have form':planeMap q*planeValue S+planeMap p=planeMap Ndom*rootK:=by
   dsimp only[rootK,U]
   rw[← mul_assoc]
   exact form
  calc
   _=(planeMap q*planeValue S+planeMap p)^2:=by rw[centre,add_pow_char _ _ 2,mul_pow];ring
   _=_:=by rw[form',mul_pow]
 have k4:=mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
  pp qq rr det.symm
 have qn:=nz (S.Q2.comp (X^2)) (fun z=> S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z))
 have kn:rootK≠0:=by
  intro h
  simp only[h,zero_pow (by decide:2≠0),mul_zero] at k4
  exact mul_ne_zero (pow_ne_zero 2 dn) qn k4.symm
 have Un:U≠0:=fun h=> kn (by simp[rootK,h])
 exact ⟨U,rootK,Un,kn,rfl,det⟩
end
section
set_option maxHeartbeats 1700000
variable {F:Type*} [Field F] [CharP F 2]
theorem zero_P0_companion_fourth (a b c p q r v M f O R T lam:F)
  (an:a≠0) (Mn₀:M≠0) (prod:a*b=M*f) (qSq:q^2=lam*f+M*O^2)
  (centre:r=q*v^2) (wr:a*r^2+b*p^2+c*q^2=0)
  (norm:(q*v+p)^2=lam*M^2*a^2*R^4)
  (form:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4):T^4*q^2=R^4*O^2:=by
 let hv:=a*v^4+b*v^2+c
 have hq:hv*q^2=b*(q*v+p)^2:=by
  rw[centre,mul_pow,← pow_mul] at wr
  unfold hv
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination wr-CharTwo.two_eq_zero (R:=F)*b*p^2
 have h:hv=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp form
 have hp:b*(lam*M^2*a^2*R^4)=a*lam*f*M^3*R^4:=by
  linear_combination (lam*M^2*a*R^4)*prod
 rw[norm,hp,h] at hq
 have k:a*M^4*(T^4*q^2-R^4*O^2)=0:=by
  linear_combination hq-a*M^3*R^4*qSq-CharTwo.two_eq_zero (R:=F)*a*M^4*R^4*O^2
 exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (mul_ne_zero an (pow_ne_zero 4 Mn₀)))
theorem beta_value_of_companion (a b c q v M Mn O d e R T:F)
  (an:a≠0) (qn:q≠0) (dn:d≠0) (en:e≠0) (on:O≠0)
  (qT:T^4*q^2=R^4*O^2) (ratio:q/O=(d/e)^4)
  (form:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)
  (source:Mn=M*e^8+d^8):
  T=R*e^2/d^2∧c=a*v^4+b*v^2+a*M^3*Mn*R^4/d^8:=by
 let hv:=a*v^4+b*v^2+c
 have h:hv=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp form
 have qE:q*e^4=O*d^4:=by
  rw[div_pow] at ratio
  field_simp at ratio
  linear_combination ratio
 have qE2:q^2*e^8=O^2*d^8:=by
  have e:=congrArg (fun z:F=> z^2) qE
  simpa only [mul_pow,← pow_mul] using e
 have t4:(T*d^2)^4=(R*e^2)^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 qn)
  linear_combination d^8*qT-R^4*qE2
 have inj2 {u z:F} (eq:u^2=z^2):u=z:=
  (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have te:T=R*e^2/d^2:=by
  apply (eq_div_iff (pow_ne_zero 2 dn)).mpr
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_mul] at t4
  exact inj2 (inj2 t4)
 refine ⟨te,?_⟩
 have h':hv=a*M^3*Mn*R^4/d^8:=by
  rw[h,te,source]
  field_simp
  ring
 dsimp only[hv] at h'
 linear_combination h' - CharTwo.two_eq_zero (R:=F)*(a*v^4+b*v^2)
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative B6407P0Resultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L]
end
section
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407ExteriorHasse B6407TerminalResultant B6407ProfileTowerMinors B6407HighThreeProfile
open B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
theorem native_zero_P0_centre {D:KerD45Data} (S:KerD45Syzygy D)
  (zero:S.P0=0) (q r M:E) (Mn:M≠0)
  (q2:q^2=planeMap (D.gj 2*D.gj 1).derivative)
  (r2:r^2=planeMap (D.gj 1*D.gj 0).derivative):r=q*(planeValue S)^2:=by
 let δ:=S.p.comp (X^2)
 have dn:planeMap δ≠0:=by
  intro H
  have d:δ=0:=(IsFractionRing.injective K[X] E) (by simpa using H)
  exact S.hp ((comp_X_sq_eq_zero_iff _).mp d)
 have e:=mapped_native_shifted_minor S q r M ((r+q*(planeValue S)^2)/M^2) Mn q2 r2 rfl
 rw[zero,zero_comp,map_zero] at e
 have divz:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left
  (mul_ne_zero (pow_ne_zero 3 dn) (pow_ne_zero 4 Mn)))
 have h:=(div_eq_zero_iff.mp divz).resolve_right (pow_ne_zero 2 Mn)
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
theorem native_shifted_wronskians {D:KerD45Data} (p q r liftY:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let h:=D.f1.eval liftY
  (p+q*liftY)^2=(D.gj 2*h).derivative∧(r+q*liftY^2)^2=(D.gj 1*h).derivative:=by
 dsimp only
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have form:D.f1.eval liftY=a*liftY^4+b*liftY^2+c:=by
  rw[D.f1_eq_sum,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
  ring
 change p^2=(a*c).derivative at p2
 change q^2=(a*b).derivative at q2
 change r^2=(b*c).derivative at r2
 constructor
 ·rw[form,add_pow_char _ _ 2,mul_pow,p2,q2]
  have e:a*(a*liftY^4+b*liftY^2+c)=(a*liftY^2)^2+(a*b)*liftY^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,derivative_square,derivative_mul (f:=a*b),
   derivative_square,mul_zero,add_zero,zero_add]
  ring
 ·rw[form,add_pow_char _ _ 2,mul_pow,r2,q2]
  have e:b*(a*liftY^4+b*liftY^2+c)=(a*b)*liftY^4+(b*liftY)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,derivative_square,derivative_mul (f:=a*b),
   derivative_fourth,mul_zero,add_zero,add_zero,← pow_mul liftY]
  ring
theorem native_mixed_wronskian_contacts {D:KerD45Data} (S:KerD45Syzygy D)
  (i:I) (small:D.k i≤4) (p q r liftY:K[X]) (flat:liftY.derivative=0)
  (lift:(X-C (BinaryIRSProfile.domain i))^8∣liftY-C (D.y i))
  (un:S.R+(S.p.comp (X^2))*liftY≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (pn:p+q*liftY≠0) (rn:r+q*liftY^2≠0):
  let x:=BinaryIRSProfile.domain i
  let ordP:=(p+q*liftY).rootMultiplicity x
  let ordR:=(r+q*liftY^2).rootMultiplicity x
  let ordV:=ord x (planeValue S+planeMap liftY)
  let a:=((D.gj 2).rootMultiplicity x:ℤ)
  let b:=((D.gj 1).rootMultiplicity x:ℤ)
  let c:=((D.f1.eval liftY).rootMultiplicity x:ℤ)
  let k:=(D.k i:ℤ)
  min (a+2*k) (c+max 0 (2*k-4))≤2*(ordP:ℤ)+ordV ∧
   min (b+2*k) (c+max 0 (2*k-2))≤2*(ordR:ℤ)+ordV:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*liftY
 have dn:δ≠0:=fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z)
 have dmap:planeMap δ≠0:=fun z=> dn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have V:planeValue S+planeMap liftY=planeMap U/planeMap δ:=by
  change planeMap S.R/planeMap δ+planeMap liftY=_
  simp only[U,map_add,map_mul]
  field_simp
 obtain ⟨hc,hb,ha⟩:=native_derivative_contacts_of_flat_lift S i small liftY flat lift
 obtain ⟨pSq,rSq⟩:=native_shifted_wronskians p q r liftY p2 q2 r2
 have mixP:=mixed_wronskian_contact x (D.gj 2) (D.f1.eval liftY) U δ (p+q*liftY)
  (2*D.k i-4) (2*D.k i) un dn pn pSq ha hc
 have mixR:=mixed_wronskian_contact x (D.gj 1) (D.f1.eval liftY) U δ (r+q*liftY^2)
  (2*D.k i-2) (2*D.k i) un dn rn rSq hb hc
 rw[V]
 dsimp only[x,planeMap] at mixP mixR ⊢
 constructor<;>omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407TerminalResultant
open B6407ExteriorNative B6407ProfileTowerMinors B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem native_zero_P0_companion {D:KerD45Data} (S:KerD45Syzygy D) (p0:S.P0=0)
  (gate:FourthForm47 D)
  (p q r:K[X])
  (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ R T rootK:E,R≠0∧rootK≠0 ∧
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 ∧
   (∃ gamma:K,gamma^4=Ndom.coeff 1∧rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2) ∧
   (planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+planeMap (D.gj 0)) /
    planeMap (D.gj 2)=(planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4 ∧
   T^4*(planeMap q)^2=R^4*(rationalOdd (nativeBetaCoefficient D))^2:=by
 let a:=planeMap (D.gj 2)
 let b:=planeMap (D.gj 1)
 let c:=planeMap (D.gj 0)
 let M:=planeMap Ndom
 let f:=nativeBetaCoefficient D
 let O:=rationalOdd f
 let v:=planeValue S
 let lam:=planeMap (C (Ndom.coeff 1))
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have an:a≠0:=nz _ D.g2_ne_zero
 have Mn₀:M≠0:=nz _ (fun z=> by
  have h:=locator_degree
  rw[z,natDegree_zero] at h
  omega)
 obtain ⟨R,T,form⟩:=native_fourth_normal_form_of_47 S gate (Or.inl p0)
 obtain ⟨gamma,gamma4,line⟩:=native_normalized_plane_fourth S p q pd qd R T form
 let rootK:=a*(planeMap (C gamma)*R)^2
 have line':planeMap q*v+planeMap p=M*rootK:=by
  dsimp only[M,rootK,a,v]
  rw[← mul_assoc]
  exact line
 have Qd:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[← map_pow,qd]
 have Pd:(planeMap p)^2=planeMap (D.gj 2*D.gj 0).derivative:=by rw[← map_pow,pd]
 have Rd:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[← map_pow,rd]
 have centre:planeMap r=planeMap q*v^2:=native_zero_P0_centre S p0 (planeMap q) (planeMap r) M Mn₀ Qd Rd
 have det:(planeMap p)^2+planeMap q*planeMap r=M^2*rootK^2:=by
  calc
   _=(planeMap q*v+planeMap p)^2:=by rw[centre,add_pow_char _ _ 2];ring
   _=_:=by rw[line',mul_pow]
 have kn:rootK≠0:=by
  have h:=mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) M (rootK^2) Pd Qd Rd det.symm
  have dd:planeMap (S.p.comp (X^2))≠0:=nz _ (fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z))
  have q₂:planeMap (S.Q2.comp (X^2))≠0:=nz _ (fun z=> S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z))
  intro z
  simp only[z,zero_pow (by decide:2≠0),mul_zero] at h
  exact mul_ne_zero (pow_ne_zero 2 dd) q₂ h.symm
 have Rn:R≠0:=fun h=> kn (by simp[rootK,h])
 have pForm:a*b=M*f:=by
  have mn:planeMap Ndom≠0:=Mn₀
  unfold a b M f nativeBetaCoefficient
  rw[map_mul]
  field_simp[mn]
 have qForm:(planeMap q)^2=lam*f+M*O^2:=by
  rw[Qd,← rationalDerivative_algebraMap,map_mul]
  change rationalDerivative (a*b)=_
  rw[pForm,rationalDerivative_mul,rationalDerivative_algebraMap]
  unfold M lam
  rw[locator_structure.1]
  rfl
 have wr:a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0:=by
  simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
   (polynomial_wronskian_relation (D.gj 2) (D.gj 1) (D.gj 0) p q r pd qd rd)
 have norm:(planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4:=by
  have g:(planeMap (C gamma))^4=lam:=by rw[← map_pow,← map_pow,gamma4]
  calc
   _=M^2*a^2*(planeMap (C gamma))^4*R^4:=by rw[line'];unfold rootK;ring
   _=_:=by rw[g];ring
 have form':(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(mapped_native_contact_forms S).1] at form
  simpa only [quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] using form
 exact ⟨R,T,rootK,Rn,kn,det,⟨gamma,gamma4,rfl⟩,form',
  zero_P0_companion_fourth a b c (planeMap p) (planeMap q) (planeMap r) v M f O R T lam
   an Mn₀ pForm qForm centre wr norm form'⟩
theorem native_beta_quartic_value {D:KerD45Data} (S:KerD45Syzygy D) (p0:S.P0=0)
  (gate:FourthForm47 D)
  (p q r d e Mn:K[X]) (qn:q≠0) (dn:d≠0) (en:e≠0)
  (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative) (source:Mn=Ndom*e^8+d^8)
  (oddNe:rationalOdd (nativeBetaCoefficient D)≠0)
  (ratio:planeMap q/rationalOdd (nativeBetaCoefficient D)=(planeMap d/planeMap e)^4):
  ∃ R T rootK:E,R≠0∧rootK≠0∧T=R*(planeMap e)^2/(planeMap d)^2 ∧
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 ∧
   (∃ gamma:K,gamma^4=Ndom.coeff 1∧rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2) ∧
   planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
    planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap Mn*R^4/(planeMap d)^8:=by
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 obtain ⟨R,T,rootK,Rn,kn,det,shape,form,companion⟩:=native_zero_P0_companion S p0 gate p q r pd qd rd
 have src:planeMap Mn=planeMap Ndom*(planeMap e)^8+(planeMap d)^8:=by
  simpa only [map_add,map_mul,map_pow] using congrArg planeMap source
 obtain ⟨Tf,constant⟩:=beta_value_of_companion (planeMap (D.gj 2)) (planeMap (D.gj 1))
  (planeMap (D.gj 0)) (planeMap q) (planeValue S) (planeMap Ndom) (planeMap Mn)
  (rationalOdd (nativeBetaCoefficient D)) (planeMap d) (planeMap e) R T
  (nz _ D.g2_ne_zero) (nz _ qn) (nz _ dn) (nz _ en) oddNe companion ratio form src
 exact ⟨R,T,rootK,Rn,kn,Tf,det,shape,constant⟩
structure NativeFlatBetaData {D:KerD45Data} (S:KerD45Syzygy D) (p q r:K[X]) where
 odd_ne:rationalOdd (nativeBetaCoefficient D)≠0
 ratioRoot:E
 ratio_sq:ratioRoot^2=planeMap q/rationalOdd (nativeBetaCoefficient D)
 ratio_flat:rationalDerivative ratioRoot=0
 d:K[X]
 e:K[X]
 source:K[X]
 d_ne:d≠0
 e_ne:e≠0
 coprime:IsCoprime d e
 ratio_form:ratioRoot=(planeMap d/planeMap e)^2
 source_form:source=Ndom*e^8+d^8
 source_derivative:source.derivative=C (Ndom.coeff 1)*e^8
 source_squarefree:Squarefree source
 degree_d:d.natDegree=262144+e.natDegree
 degree_source:8*e.natDegree+1≤ source.natDegree
 wronskian_form:planeMap q=(rationalOdd (nativeBetaCoefficient D)/(planeMap e)^4)*(planeMap d)^4
 coefficient_form:planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D=
  (rationalOdd (nativeBetaCoefficient D)/(planeMap e)^4)^2*planeMap source
 degree_wronskian:(q.natDegree:ℤ)=1048576+
  spatialDegree (rationalOdd (nativeBetaCoefficient D)/(planeMap e)^4)+4*e.natDegree
 R:E
 T:E
 rootK:E
 R_ne:R≠0
 rootK_ne:rootK≠0
 T_form:T=R*(planeMap e)^2/(planeMap d)^2
 determinant:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2
 rootK_form: ∃ gamma:K,gamma^4=Ndom.coeff 1∧rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2
 centre:planeMap r=planeMap q*(planeValue S)^2
 quartic_value:planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
  planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap source*R^4/(planeMap d)^8
theorem NativeFlatBetaData.degree_rootK {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r):
  spatialDegree data.rootK=((D.gj 2).natDegree:ℤ)+2*spatialDegree data.R:=by
 obtain ⟨gamma,gc,shape⟩:=data.rootK_form
 have gn:gamma≠0:=fun h=> locator_structure.2.1 (by rw[←gc,h,zero_pow (by decide)])
 have nz (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have g:=nz _ (C_ne_zero.mpr gn)
 rw[shape,spatialDegree_mul (nz _ D.g2_ne_zero) (pow_ne_zero 2 (mul_ne_zero g data.R_ne)),
  spatialDegree_pow (mul_ne_zero g data.R_ne),spatialDegree_mul g data.R_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
theorem NativeFlatBetaData.degree_coefficient_source {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r) (bn:D.gj 1≠0):
  ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152=
   2*spatialDegree (rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4)+data.source.natDegree:=by
 let f₁:=rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4
 have nz (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:planeMap Ndom≠0:=nz _ (fun h=> by have n:=locator_degree;rw[h,natDegree_zero] at n;omega)
 have ln:Ndom.coeff 1≠0:=locator_structure.2.1
 have sn:data.source≠0:=by
  intro z
  have d:=data.source_derivative
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr ln) (pow_ne_zero 8 data.e_ne) d.symm
 have ab:=mul_ne_zero D.g2_ne_zero bn
 have fn:nativeBetaCoefficient D≠0:=div_ne_zero (nz _ ab) Mn
 have f₁n:f₁≠0:=div_ne_zero data.odd_ne (pow_ne_zero 4 (nz _ data.e_ne))
 have e:=congrArg spatialDegree data.coefficient_form
 change spatialDegree (planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D)=
  spatialDegree (f₁^2*planeMap data.source) at e
 rw[spatialDegree_mul (nz _ (C_ne_zero.mpr ln)) fn,spatialDegree_mul (pow_ne_zero 2 f₁n) (nz _ sn),
  spatialDegree_pow f₁n,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at e
 unfold nativeBetaCoefficient at e
 rw[spatialDegree_div (nz _ ab) Mn,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul D.g2_ne_zero bn,
  locator_degree] at e
 change _=2*spatialDegree f₁+data.source.natDegree
 norm_num only [Nat.cast_add,Nat.cast_ofNat] at e
 exact e
theorem native_rootK_degree_Q2 {D:KerD45Data} (S:KerD45Syzygy D) {p q r:K[X]}
  (rootK:E) (kn:rootK≠0)
  (det:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  2*spatialDegree rootK+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=by
 have nz (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:planeMap Ndom≠0:=nz _ (fun h=> by have n:=locator_degree;rw[h,natDegree_zero] at n;omega)
 have dn:planeMap (S.p.comp (X^2))≠0:=nz _ (fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z))
 have qn:planeMap (S.Q2.comp (X^2))≠0:=nz _ (fun z=> S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z))
 have k:=mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
  (by rw[←map_pow,p2]) (by rw[←map_pow,q2]) (by rw[←map_pow,r2]) det.symm
 have d:=congrArg spatialDegree k
 rw[spatialDegree_mul (pow_ne_zero 4 Mn) (pow_ne_zero 2 (pow_ne_zero 2 kn)),
  spatialDegree_pow Mn,spatialDegree_pow (pow_ne_zero 2 kn),spatialDegree_pow kn,
  spatialDegree_mul (pow_ne_zero 2 dn) qn,spatialDegree_pow dn,spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree,natDegree_comp_X_sq S.p,
  natDegree_comp_X_sq S.Q2] at d
 rw[natDegree_comp_X_sq S.p]
 norm_num only [Nat.cast_ofNat,Nat.cast_mul] at d
 omega
theorem NativeFlatBetaData.degree_rootK_Q2 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  2*spatialDegree data.rootK+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=
 native_rootK_degree_Q2 S data.rootK data.rootK_ne data.determinant p2 q2 r2
theorem native_zero_P0_beta_split {D:KerD45Data} (S:KerD45Syzygy D)
  (p0:S.P0=0) (bn:D.gj 1≠0)
  (highGate:FourthForm47 D)
  (widthGate:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (p q r:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,nativeBetaCoefficient D=u^2) ∨
   rationalDerivative (planeMap q*rationalOdd (nativeBetaCoefficient D))≠0 ∨
   (∃ L:E,L^2=planeMap q/rationalOdd (nativeBetaCoefficient D)∧rationalDerivative L≠0) ∨
   Nonempty (NativeFlatBetaData S p q r):=by
 by_cases h:rationalDerivative (nativeBetaCoefficient D)=0
 ·exact Or.inl ((rational_derivative_eq_zero_iff_square _).mp h)
 have On:rationalOdd (nativeBetaCoefficient D)≠0:=fun z=> h (by simp[rationalDerivative,z])
 by_cases flatProd:rationalDerivative (planeMap q*rationalOdd (nativeBetaCoefficient D))=0
 ·obtain ⟨L,ratio⟩:=ratio_square_of_flat_product (planeMap q) (rationalOdd (nativeBetaCoefficient D)) On flatProd
  by_cases flat:rationalDerivative L=0
  ·obtain ⟨d,e,src,dn,en,cop,ratioForm,srcForm,srcDer,srcSF,dd,sd,qf,ff,degreeq⟩:=
    native_beta_source_polynomials bn widthGate q qd h L ratio flat
   have ratio':planeMap q/rationalOdd (nativeBetaCoefficient D)=(planeMap d/planeMap e)^4:=by
    rw[← ratio,ratioForm,← pow_mul]
   have qn:q≠0:=fun z=> native_middle_wronskian_nonzero bn widthGate (by rw[← qd,z,zero_pow (by decide)])
   obtain ⟨R,T,rootK,Rn,Kn,TForm,det,kForm,ceq⟩:=native_beta_quartic_value S p0 highGate
    p q r d e src qn dn en pd qd rd srcForm On ratio'
   have Mne:planeMap Ndom≠0:=fun z=> by
    have e:=IsFractionRing.injective K[X] E (show planeMap Ndom=planeMap 0 by simpa using z)
    have h:=locator_degree
    rw[e,natDegree_zero] at h
    omega
   have Qd:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[← map_pow,qd]
   have Rd:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[← map_pow,rd]
   have centre:=native_zero_P0_centre S p0 (planeMap q) (planeMap r) (planeMap Ndom) Mne Qd Rd
   exact Or.inr (Or.inr (Or.inr ⟨⟨On,L,ratio,flat,d,e,src,dn,en,cop,ratioForm,srcForm,
    srcDer,srcSF,dd,sd,qf,ff,degreeq,R,T,rootK,Rn,Kn,TForm,det,kForm,centre,ceq⟩⟩))
  ·exact Or.inr (Or.inr (Or.inl ⟨L,ratio,flat⟩))
 ·exact Or.inr (Or.inl flatProd)
theorem native_zero_P0_beta_trichotomy {D:KerD45Data} (S:KerD45Syzygy D)
  (p0:S.P0=0) (bn:D.gj 1≠0)
  (highGate:FourthForm47 D)
  (widthGate:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (p q r:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,nativeBetaCoefficient D=u^2) ∨
   (∃ L:E,L^2=planeMap q/rationalOdd (nativeBetaCoefficient D)∧rationalDerivative L≠0) ∨
   Nonempty (NativeFlatBetaData S p q r):=by
 by_cases flatF:rationalDerivative (nativeBetaCoefficient D)=0
 ·exact Or.inl ((rational_derivative_eq_zero_iff_square _).mp flatF)
 let O:=rationalOdd (nativeBetaCoefficient D)
 have On:O≠0:=fun z=> flatF (by change O^2=0;rw[z,zero_pow (by decide)])
 obtain ⟨R,T,_,Rn,_,_,_,_,companion⟩:=native_zero_P0_companion S p0 highGate p q r pd qd rd
 change T^4*(planeMap q)^2=R^4*O^2 at companion
 have Tn:T≠0:=by
  intro z
  rw[z,zero_pow (by decide),zero_mul] at companion
  exact mul_ne_zero (pow_ne_zero 4 Rn) (pow_ne_zero 2 On) companion.symm
 let L:=R/T
 have ratio:L^2=planeMap q/O:=by
  have sq:(L^2)^2=(planeMap q/O)^2:=by
   unfold L
   rw[←pow_mul,div_pow,div_pow]
   field_simp
   linear_combination -companion
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 by_cases flatL:rationalDerivative L=0
 ·right;right
  have qLine:=(div_eq_iff On).mp ratio.symm
  have prod:planeMap q*O=(L*O)^2:=by rw[qLine,mul_pow];ring
  have flatProd:=(rational_derivative_eq_zero_iff_square _).mpr ⟨L*O,prod⟩
  rcases native_zero_P0_beta_split S p0 bn highGate widthGate p q r pd qd rd with
   sq | bad | ⟨L',ratio',nonflat⟩ | data
  ·exact (flatF ((rational_derivative_eq_zero_iff_square _).mpr sq)).elim
  ·exact (bad flatProd).elim
  ·change L'^2=planeMap q/O at ratio'
   have s:=ratio'.trans ratio.symm
   have e:=(sq_eq_sq_iff_eq_or_eq_neg.mp s).elim id (fun h=> h.trans (CharTwo.neg_eq _))
   exact (nonflat (e.symm ▸ flatL)).elim
  ·exact data
 ·exact Or.inr (Or.inl ⟨L,ratio,flatL⟩)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open B6407TerminalResultant B6407ExteriorNative B6407ProfileTowerMinors B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
theorem native_zero_P0_square_normal_form {D:KerD45Data} (S:KerD45Syzygy D) (p0:S.P0=0)
  (gate:FourthForm47 D)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (flat:rationalDerivative (nativeBetaCoefficient D)=0):
  ∃ R rootK:E,R≠0∧rootK≠0 ∧
   (planeMap q)^2=planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D ∧
   (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=(planeMap Ndom)^3*R^4 ∧
   planeMap r=planeMap q*(planeValue S)^2 ∧
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 ∧
   (∃ gamma:K,gamma^4=Ndom.coeff 1∧rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2):=by
 let a:=planeMap (D.gj 2)
 let b:=planeMap (D.gj 1)
 let c:=planeMap (D.gj 0)
 let M:=planeMap Ndom
 let f:=nativeBetaCoefficient D
 let v:=planeValue S
 let lam:=planeMap (C (Ndom.coeff 1))
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have an:a≠0:=nz _ D.g2_ne_zero
 have Mn:planeMap Ndom≠0:=nz _ (fun z=> by
  have h:=locator_degree
  rw[z,natDegree_zero] at h
  omega)
 have Qn:=nz _ qn
 obtain ⟨U,rootK,Un,kn,rootForm,det⟩:=native_beta_determinant_of_profile S p0 gate p q r p2 q2 r2
 let gamma:=((frobeniusEquiv K 2).symm^[2]) (Ndom.coeff 1)
 have gamma4:gamma^4=Ndom.coeff 1:=iterate_frobeniusEquiv_symm_pow_p_pow K 2 _ 2
 have gn:gamma≠0:=fun z=> locator_structure.2.1 (by rw[←gamma4,z,zero_pow (by decide)])
 have gg:=nz _ (C_ne_zero.mpr gn)
 let R:=U/planeMap (C gamma)
 have UR:U=planeMap (C gamma)*R:=by unfold R;rw[mul_comm,div_mul_cancel₀ U gg]
 have Rn:R≠0:=div_ne_zero Un gg
 have shape:rootK=a*(planeMap (C gamma)*R)^2:=by rw[←UR];exact rootForm
 have Qd:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[←map_pow,q2]
 have Rd:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[←map_pow,r2]
 have centre:planeMap r=planeMap q*v^2:=native_zero_P0_centre S p0 (planeMap q) (planeMap r) M Mn Qd Rd
 have line':planeMap q*v+planeMap p=M*rootK:=by
  have eq:(planeMap q*v+planeMap p)^2=(M*rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   rw[centre] at det
   change planeMap p^2+planeMap q*(planeMap q*v^2)=M^2*rootK^2 at det
   linear_combination det
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have pForm:a*b=M*f:=by
  unfold a b M f nativeBetaCoefficient
  rw[map_mul]
  field_simp[Mn]
 have qForm:(planeMap q)^2=lam*f:=by
  rw[Qd,←rationalDerivative_algebraMap,map_mul]
  change rationalDerivative (a*b)=_
  rw[pForm,rationalDerivative_mul]
  change rationalDerivative (planeMap Ndom)*f+M*rationalDerivative (nativeBetaCoefficient D)=_
  rw[rationalDerivative_algebraMap,locator_structure.1,flat,mul_zero,add_zero]
 have wr:a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0:=by
  simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
   (polynomial_wronskian_relation (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 q2 r2)
 have norm:(planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4:=by
  have g:(planeMap (C gamma))^4=lam:=by rw[←map_pow,←map_pow,gamma4]
  calc
   _=M^2*a^2*(planeMap (C gamma))^4*R^4:=by rw[line',shape];ring
   _=_:=by rw[g];ring
 have e:(a*v^4+b*v^2+c)*(planeMap q)^2=b*(planeMap q*v+planeMap p)^2:=by
  rw[centre,mul_pow,←pow_mul] at wr
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination wr-CharTwo.two_eq_zero (R:=E)*b*(planeMap p)^2
 have eq:a*v^4+b*v^2+c=a*M^3*R^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 Qn)
  rw[e,norm,qForm]
  linear_combination (a*lam*M^2*R^4)*pForm
 refine ⟨R,rootK,Rn,kn,qForm,?_,centre,det,⟨gamma,gamma4,shape⟩⟩
 rw[(mapped_native_contact_forms S).1]
 simp only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow]
 change (a*v^4+b*v^2+c)/a=M^3*R^4
 rw[eq]
 field_simp[an]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
end
end Batch68GroupOfNativePlaceSquareBranch6407

section Batch68FourthResidual64
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

/-- A weakened direct cross inequality, available after the first cross
    payment has been excluded. Retain the actual reduced denominator
    until the vanishing derivative determines what divides the residual. -/
def ShortCross64 (D:KerD45Data):Prop:=
 1000*(D.W_F-5242874)+1200*(D.n0+D.n1) ≤
   292863000+1090*D.n3+68*(denominator (D.gj 2)).natDegree

/-- Cancelling the common factor with the derivative leaves a polynomial
    coprime to its own derivative. A square product then forces that
    reduced polynomial into its other factor. -/
theorem shortCross64_dvd {K:Type*} [Field K] [CharP K 2]
    (a e h:K[X]) (u:K) (an:a≠0) (un:u≠0) (sq:C u*a*e=h^2):
    denominator a ∣ e:=by
 have der:(a*e).derivative=0:=by
  rw[mul_assoc] at sq
  have ds:=congrArg derivative sq
  rw[derivative_mul,derivative_C,zero_mul,zero_add,
    B6407ExteriorHasse.derivative_square] at ds
  exact (mul_eq_zero.mp ds).resolve_left (C_ne_zero.mpr un)
 rw[derivative_mul] at der
 obtain ⟨_,rel⟩:=denominator_nonzero_and_relation a an
 apply (reduced_coprime a an).dvd_of_dvd_mul_left
 refine ⟨-e.derivative,?_⟩
 apply mul_left_cancel₀ an
 linear_combination denominator a * der - e * rel
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end Batch68FourthResidual64
