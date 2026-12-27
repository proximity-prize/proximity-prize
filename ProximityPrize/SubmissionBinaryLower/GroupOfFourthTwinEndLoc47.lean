import ProximityPrize.SubmissionBinaryLower.FourthClosure73
import ProximityPrize.SubmissionBinaryLower.FourthResidual64
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthDrop47
set_option Elab.async false

set_option linter.all false
section UnitGroupOfFourthPanel47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
section
noncomputable def low (D:KerD45Data):Finset I:=Finset.univ.filter (fun i=> D.k i<2)
noncomputable def off (S:KerD45Syzygy D):Finset I:=
 Finset.univ.filter (fun i=> 2≤D.k i∧i ∉ planeIndices S)
noncomputable def loc (A:Finset I):K[X]:= ∏ i∈A,(X-C (BinaryIRSProfile.domain i))
theorem loc_nonzero (A:Finset I):loc A≠0:=
 Finset.prod_ne_zero_iff.mpr fun _ _=> X_sub_C_ne_zero _
theorem loc_deg (A:Finset I):(loc A).natDegree=A.card:=by
 unfold loc
 rw[natDegree_prod _ _ (fun i _=> X_sub_C_ne_zero (BinaryIRSProfile.domain i))]
 simp
private theorem pair_count {J:Type*} [Fintype J] [DecidableEq J] (k:J→ℕ):
  (Finset.univ.filter fun i=> k i<2).card =
   (Finset.univ.filter fun i=> k i=0).card+(Finset.univ.filter fun i=> k i=1).card:=by
 let s:=Finset.univ.filter fun i=> k i=0
 let t:=Finset.univ.filter fun i=> k i=1
 have he:(Finset.univ.filter fun i=> k i<2)=s ∪ t:=by ext i;simp[s,t];omega
 have hd:Disjoint s t:=by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  have:=(Finset.mem_filter.mp hi).2
  have:=(Finset.mem_filter.mp hj).2
  omega
 rw[he];exact Finset.card_union_of_disjoint hd
theorem low_card (D:KerD45Data):(low D).card=D.n0+D.n1:=by
 unfold low KerD45Data.n0 KerD45Data.n1
 exact pair_count D.k
theorem loc_split (S:KerD45Syzygy D):
  Ndom=loc (low D)*loc (off S)*loc (highPlaneSites S):=by
 have hd:Disjoint (low D) (off S):=by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  exact not_lt.mpr (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2
 have hf:Disjoint (low D ∪ off S) (highPlaneSites S):=by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨hm,hk⟩:=Finset.mem_filter.mp hj
  rcases Finset.mem_union.mp hi with a|a
  ·exact not_lt.mpr hk (Finset.mem_filter.mp a).2
  ·exact (Finset.mem_filter.mp a).2.2 hm
 have he:(Finset.univ:Finset I)=(low D ∪ off S) ∪ highPlaneSites S:=by
  ext i
  by_cases h:i∈planeIndices S<;>by_cases q:2≤D.k i <;>
   simp[highPlaneSites,low,off,h,q]<;>omega
 unfold Ndom loc
 rw[he,Finset.prod_union hf,Finset.prod_union hd]
theorem loc_sum (S:KerD45Syzygy D):
  (low D).card+(off S).card+(highPlaneSites S).card=2097152:=by
 have h:=locator_degree
 rw[loc_split S,natDegree_mul (mul_ne_zero (loc_nonzero _) (loc_nonzero _)) (loc_nonzero _),
  natDegree_mul (loc_nonzero _) (loc_nonzero _),loc_deg,loc_deg,loc_deg] at h
 exact h
theorem loc_dvd_pow {P:K[X]} (A:Finset I) (k:ℕ)
  (div: ∀ i∈A,(X-C (BinaryIRSProfile.domain i))^k∣P):(loc A)^k∣P:=by
 unfold loc
 rw[← Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime
 ·intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹, ?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[← map_mul,inv_mul_cancel₀ hn,map_one]
 ·exact div
theorem loc_factor (i:I) (A:Finset I) (hi:i∈A):
  X-C (BinaryIRSProfile.domain i)∣loc A:=
 Finset.dvd_prod_of_mem _ hi
theorem middle_m (D:KerD45Data):
  ∃ m:K[X],D.gj 1*(loc (low D))^2=Ndom*m:=by
 have eq:Ndom=loc Finset.univ:=rfl
 rw[eq]
 change loc Finset.univ∣D.gj 1*(loc (low D))^2
 rw[← pow_one (loc Finset.univ)]
 apply loc_dvd_pow
 intro i _
 rw[pow_one]
 by_cases hi:D.k i<2
 ·exact dvd_mul_of_dvd_right (dvd_pow (loc_factor i _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)) (by decide)) _
 ·apply dvd_mul_of_dvd_left
  simpa only [pow_one] using (pow_dvd_pow (X-C (BinaryIRSProfile.domain i)) (by omega:1≤2*D.k i-3)).trans
   (B6407HighThreeProfile.native_middle_contact (D:=D) i)
end
section
theorem recv47 (D:KerD45Data) (i:I):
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
noncomputable def OpSite (S:KerD45Syzygy D) (κ:K[X]):K[X]:=
 op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))
theorem frame_op_triple60 (S:KerD45Syzygy D) (κ:K[X])
  (hκ:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (i:I) (three:3≤ D.k i):
  (X-C (BinaryIRSProfile.domain i))^((if i∈highPlaneSites S then 4 else 0)+3)∣OpSite S κ:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let G:=highPlaneSites S
 have rb:=recv47 D i
 have md:=B6407HighThreeProfile.native_middle_contact (D:=D) i
 have ad:(X-C (BinaryIRSProfile.domain i))∣a:=by
  simpa only [pow_one] using (pow_dvd_pow _ (by omega:1≤2*D.k i-5)).trans (D.pow_dvd_g2_of_k i)
 have dd:=order46 a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
  (derivative_comp_square _) (locator_root i) ad
  ((pow_dvd_pow _ (by omega:2≤2*D.k i-3)).trans md)
  ((pow_dvd_pow _ (by omega:4≤2*D.k i-1)).trans rb)
 by_cases good:i∈G
 ·simp only[if_pos (show i∈highPlaneSites S from good)]
  exact dd.2 (in_plane_value S (Finset.mem_filter.mp good).1)
 ·simp only[if_neg (show i∉highPlaneSites S from good)]
  exact dd.1
theorem get_residual (S:KerD45Syzygy D) (κ:K[X])
  (hκ:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (pn:OpSite S κ≠0): ∃ E:K[X],E≠0 ∧
   OpSite S κ=loc (highPlaneSites S)^4*E∧3*D.n3≤E.natDegree:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let G:=highPlaneSites S
 let H:=Ndom*(b*S.R^2+c*δ^2)
 let P:=op a κ H
 let w (i:I):=(if i∈G then 4 else 0)+(if 3≤ D.k i then 3 else 0)
 have dv (i:I) (_:i∈(Finset.univ:Finset I)):
   (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have rb:=recv47 D i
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
 have div4:(loc G)^4∣P:=by
  apply loc_dvd_pow
  intro i hi
  have d:=dv i (Finset.mem_univ _)
  have h:4≤w i:=by simp[w,hi]
  exact (pow_dvd_pow _ h).trans d
 obtain ⟨E,he⟩:=div4
 have en:E≠0:=by
  intro hh
  apply pn
  change P=0
  rw[he,hh,mul_zero]
 refine ⟨E,en,he,?_⟩
 rw[he,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) en,natDegree_pow,loc_deg] at low
 exact Nat.le_of_add_le_add_left low
end
section
private theorem card_plane47 {D:KerD45Data} (S:KerD45Syzygy D):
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
noncomputable def cost (D:KerD45Data):ℕ:=D.W_F+1-5*wY
noncomputable def delta (S:KerD45Syzygy D):=S.p.comp (X^2)
noncomputable def over47 (S:KerD45Syzygy D):ℕ:=
 S.R.natDegree-(delta S).natDegree-wY
theorem delta_nonzero (S:KerD45Syzygy D):delta S≠0:=
 fun h=> S.hp ((comp_X_sq_eq_zero_iff _).mp h)
theorem degABC (D:KerD45Data):
  (D.gj 2).natDegree≤cost D∧(D.gj 1).natDegree≤cost D+2*wY ∧
  (D.gj 0).natDegree≤cost D+4*wY:=by
 have a:=D.natDegree_gj_le 2
 have b:=D.natDegree_gj_le 1
 have c:=D.natDegree_gj_le 0
 norm_num at a b c
 unfold cost
 omega
theorem syz_degree (S:KerD45Syzygy D):
  (delta S).natDegree+over47 S+S.Q2.natDegree+1≤4*wY+2*cost D:=by
 have lo:=D.hWF_lo
 have pd:=S.two_mul_natDegree_p_add_Q2_le
 have rd:=R_degree_plus_Q2_native S
 unfold cost over47 delta
 rw[natDegree_comp_X_sq]
 omega
theorem Q2_lower47 (S:KerD45Syzygy D):
  4*(D.n2+2*D.n3)≤S.Q2.natDegree+2*(highPlaneSites S).card:=by
 rw[card_plane47]
 have eq:=S.Q2_U_bound
 omega
theorem residual_caps (S:KerD45Syzygy D) (κ E:K[X]) (kd:κ.natDegree≤0)
  (en:E≠0) (he:OpSite S κ=loc (highPlaneSites S)^4*E) (eh:3*D.n3≤E.natDegree)
  (sh:1000*cost D+1278*(D.n0+D.n1)≤315050000+1210*D.n3):
  Caps (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
   (loc (off S)).natDegree (over47 S) E.natDegree ∧
  (E.natDegree:ℤ)≤2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
   2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+over47 S):=by
 have ns:=D.n_sum_eq_N
 have ls:=loc_sum S
 rw[low_card] at ls
 have ql:=Q2_lower47 S
 have sd:=syz_degree S
 have af:=degABC D
 let e:=(delta S).natDegree+over47 S
 have dr:S.R.natDegree≤wY+e:=by unfold e over47;omega
 have dd:(delta S).natDegree≤ e:=Nat.le_add_right _ _
 have tp:(D.gj 1*S.R^2).natDegree≤4*wY+cost D+2*e:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow];omega
 have tq:(D.gj 0*(delta S)^2).natDegree≤4*wY+cost D+2*e:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow];omega
 let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)
 have dj:J.natDegree≤2097152+(4*wY+cost D+2*e):=by
  apply natDegree_mul_le.trans
  rw[locator_degree]
  exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le tp tq)) _
 have od:=op_degree (D.gj 2) κ J (D.gj 2).natDegree J.natDegree le_rfl kd le_rfl
 change (OpSite S κ).natDegree≤_ at od
 rw[he,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) en,natDegree_pow,loc_deg] at od
 rw[loc_deg,loc_deg,low_card]
 norm_num[B6401Params.N] at ns
 norm_num[wY] at sd dj
 unfold e at dj
 exact ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩
end
section
theorem syz_num (S:KerD45Syzygy D) (p q r:K[X])
  (pn:S.P0=0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ P:K[X],P≠0∧P^2=p^2+q*r∧P^4=(delta S)^2*(S.Q2.comp (X^2)) ∧
   r*(delta S)^2=q*S.R^2∧q*S.R=delta S*(P+p):=by
 obtain ⟨ab,ac,bc⟩:=native_Wronskians S
 have pq:=p2.trans ac
 have qq:=q2.trans ab
 have rq:=r2.trans bc
 have z:r*(delta S)^2=q*S.R^2:=by
  have eq:=native_P0_comp S
  rw[pn,zero_comp] at eq
  have v:=congrArg (fun x=> delta S*x) eq
  change delta S*0=delta S*((delta S)^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2)) at v
  have vv:(r*(delta S)^2+q*S.R^2)^2=0:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow,rq,qq]
   unfold delta at *
   linear_combination -v
  exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp vv)).trans (CharTwo.neg_eq _)
 have dn:=delta_nonzero S
 have div:delta S∣q*S.R:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use q*r
  calc
   _=q*(q*S.R^2):=by ring
   _=_:=by rw[← z];ring
 obtain ⟨U,hu⟩:=div
 have uu:U^2=q*r:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 dn)
  rw[← mul_pow,← hu]
  calc
   _=q*(q*S.R^2):=by ring
   _=_:=by rw[← z];ring
 let P:=U+p
 have dp:P^2=p^2+q*r:=by rw[show P=U+p from rfl,add_pow_char _ _ 2,uu,add_comm]
 have dp4:P^4=(delta S)^2*S.Q2.comp (X^2):=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul,dp,add_pow_char _ _ 2,mul_pow,pq,qq,rq,native_Q2_comp]
  unfold delta;ring
 have v0:P≠0:=by
  intro hp
  have v:(delta S)^2*S.Q2.comp (X^2)≠0:=
   mul_ne_zero (pow_ne_zero 2 dn) (fun h=> S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp h))
  exact v (by rw[← dp4,hp,zero_pow (by decide)])
 refine ⟨P,v0,dp,dp4,z,?_⟩
 rw[hu,show P+p=U from by unfold P;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]]
noncomputable def polyF (a b c δ R:K[X]):K[X]:=a*R^4+b*δ^2*R^2+c*δ^4
theorem polyF_id (a b c δ R p q r P:K[X]) (p2:p^2=(a*c).derivative)
  (q2:q^2=(a*b).derivative) (r2:r^2=(b*c).derivative)
  (z:r*δ^2=q*R^2) (dp:P^2=p^2+q*r):
  q^2*polyF a b c δ R=b*δ^4*P^2:=by
 have syz:a*r^2+c*q^2=b*p^2:=by
  rw[p2,q2,r2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (b.derivative*a*c)*CharTwo.two_eq_zero (R:=K[X])
 unfold polyF
 rw[dp]
 calc
  _=a*(q*R^2)^2+b*δ^2*q*(q*R^2)+c*q^2*δ^4:=by ring
  _=(a*r^2+c*q^2)*δ^4+b*δ^4*q*r:=by rw[←z];ring
  _=_:=by rw[syz];ring
end
section
theorem loc_nonlow (S:KerD45Syzygy D):
  (loc (off S)*loc (highPlaneSites S))^4*(loc (off S))^4∣S.Q2.comp (X^2):=by
 let G:=highPlaneSites S
 let O:=off S
 let w (i:I):=(if i∈O then 8 else 0)+(if i∈G then 4 else 0)
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i) =
   (loc O*loc G)^4*(loc O)^4:=by
  have ofil:Finset.univ.filter (fun i=> i∈O)=O:=by ext;simp
  have gfil:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have pi (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[pi]
  rw[← Finset.prod_filter,← Finset.prod_filter,ofil,gfil,Finset.prod_pow,Finset.prod_pow]
  unfold loc;ring
 rw[←he]
 apply Finset.prod_dvd_of_coprime
 ·intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹, ?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[← map_mul,inv_mul_cancel₀ hn,map_one]
 intro i _
 by_cases out:i∈O
 ·obtain ⟨hi,hn⟩:=(Finset.mem_filter.mp out).2
  have ng:i∉G:=fun h=> hn (Finset.mem_filter.mp h).1
  have no: ¬S.isU0 i:=fun h=> hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U1 i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,ng]
  split_ifs<;>omega
 by_cases inn:i∈G
 ·have hi:=(Finset.mem_filter.mp inn).2
  have d:=(pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U0 i)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,inn]
  split_ifs<;>omega
 simp[w,out,inn]
theorem split_num (S:KerD45Syzygy D) (P:K[X]) (np:P≠0)
  (dp:P^4=(delta S)^2*(S.Q2.comp (X^2))):
  ∃ B:K[X],B≠0∧P=loc (off S)*loc (highPlaneSites S)*B ∧
   delta S*(loc (off S))^2∣B^2 ∧
   2*B.natDegree+5+over47 S≤2*cost D+2*(loc (low D)).natDegree:=by
 let G:=loc (highPlaneSites S)
 let O:=loc (off S)
 have gon:O*G≠0:=mul_ne_zero (loc_nonzero _) (loc_nonzero _)
 obtain ⟨Zq,hz⟩:=loc_nonlow S
 rw[hz] at dp
 have div:O*G∣P:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  rw[dp];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
 obtain ⟨B,hb⟩:=div
 have bn:B≠0:=right_ne_zero_of_mul (hb ▸ np:O*G*B≠0)
 refine ⟨B,bn,hb,?_,?_⟩
 ·apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use Zq
  apply mul_left_cancel₀ (pow_ne_zero 4 gon)
  change (O*G)^4*(B^2)^2=(O*G)^4*((delta S*O^2)^2*Zq)
  calc
   _=P^4:=by rw[hb];ring
   _=_:=by rw[dp];unfold O G;ring
 ·rw[←hz] at dp
  have n:(delta S)^2*(S.Q2.comp (X^2))≠0:=dp ▸ pow_ne_zero 4 np
  have dg:=congrArg natDegree dp
  rw[natDegree_pow,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),
   natDegree_pow,natDegree_comp_X_sq,hb,natDegree_mul gon bn] at dg
  unfold O G at dg
  rw[natDegree_mul (loc_nonzero _) (loc_nonzero _),loc_deg,loc_deg] at dg
  have sf:=syz_degree S
  norm_num[wY] at sf
  have ls:=loc_sum S
  rw[loc_deg];omega
end
section
theorem loc_nonlow_P47 (S:KerD45Syzygy D):
  (loc (highPlaneSites S))^4*(loc (off S))^2∣S.P0.comp (X^2):=by
 let G:=highPlaneSites S
 let O:=off S
 let w (i:I):=(if i∈O then 2 else 0)+(if i∈G then 4 else 0)
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i) =
   (loc G)^4*(loc O)^2:=by
  have ofil:Finset.univ.filter (fun i=> i∈O)=O:=by ext;simp
  have gfil:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have pi (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[pi]
  rw[← Finset.prod_filter,← Finset.prod_filter,ofil,gfil,Finset.prod_pow,Finset.prod_pow]
  unfold loc;ring
 rw[←he]
 apply Finset.prod_dvd_of_coprime
 ·intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹, ?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[← map_mul,inv_mul_cancel₀ hn,map_one]
 intro i _
 by_cases out:i∈O
 ·obtain ⟨hi,hn⟩:=(Finset.mem_filter.mp out).2
  have ng:i∉G:=fun h=> hn (Finset.mem_filter.mp h).1
  have no: ¬S.isU0 i:=fun h=> hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_P0_U1 i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,ng]
  split_ifs<;>omega
 by_cases inn:i∈G
 ·have hi:=(Finset.mem_filter.mp inn).2
  have d:=(pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_P0_U0 i (Finset.mem_filter.mp (Finset.mem_filter.mp inn).1).2)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,inn]
  split_ifs<;>omega
 simp[w,out,inn]
theorem split_Q47 (S:KerD45Syzygy D) (p q r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ C0:K[X],C0≠0∧p^2+q*r=delta S*loc (highPlaneSites S)^2*loc (off S)^4*C0 ∧
   C0.natDegree+(delta S).natDegree+2*(loc (off S)).natDegree+over47 S+5 ≤
     2*cost D+2*(loc (low D)).natDegree:=by
 obtain ⟨ab,ac,bc⟩:=native_Wronskians S
 have hh:(p^2+q*r)^2=(delta S)^2*S.Q2.comp (X^2):=by
  rw[add_pow_char _ _ 2,mul_pow,p2,q2,r2,ab,ac,bc]
  unfold delta KerD45Syzygy.Q2
  rw[add_comp,mul_comp,pow_comp]
  ring
 have dn:=delta_nonzero S
 have Qn:S.Q2.comp (X^2)≠0:=mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero
 have kn:p^2+q*r≠0:=by
  intro h
  rw[h,zero_pow (by decide:2≠0)] at hh
  exact mul_ne_zero (pow_ne_zero _ dn) Qn hh.symm
 obtain ⟨B,hb⟩:=loc_nonlow S
 have div:delta S*loc (highPlaneSites S)^2*loc (off S)^4∣p^2+q*r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use B
  rw[hh,hb]
  ring
 obtain ⟨C0,hc⟩:=div
 have cn:=right_ne_zero_of_mul (hc ▸ kn:delta S*loc (highPlaneSites S)^2*loc (off S)^4*C0≠0)
 refine ⟨C0,cn,hc,?_⟩
 have h:=congrArg natDegree hh
 have g:=loc_nonzero (highPlaneSites S)
 have o:=loc_nonzero (off S)
 rw[hc,natDegree_pow,natDegree_mul (mul_ne_zero (mul_ne_zero dn (pow_ne_zero _ g)) (pow_ne_zero _ o)) cn,
  natDegree_mul (mul_ne_zero dn (pow_ne_zero _ g)) (pow_ne_zero _ o),
  natDegree_mul dn (pow_ne_zero _ g),natDegree_pow,natDegree_pow,
  natDegree_mul (pow_ne_zero _ dn) Qn,natDegree_pow,natDegree_comp_X_sq,loc_deg,loc_deg] at h
 have ls:=loc_sum S
 have sf:=syz_degree S
 norm_num[wY] at sf
 rw[loc_deg,loc_deg];omega
theorem upper_R47 (S:KerD45Syzygy D) (q:K[X]) (q2:q^2=(D.gj 2*D.gj 1).derivative):
  (q^2*S.R).natDegree≤(delta S).natDegree+3*wY+2*cost D:=by
 have h1:=syzygy_derivative S 1
 have h2:=syzygy_derivative S 2
 rw[derivative_mul] at h1 h2
 have eq:q^2*S.R=delta S*(D.gj 2*(D.Pj 1).comp (X^2)+D.gj 1*(D.Pj 2).comp (X^2)):=by
  rw[q2,derivative_mul];unfold delta
  linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 rw[eq]
 have aa:=degABC D
 have lo:=D.hWF_lo
 have a1:=D.two_mul_natDegree_Pj_le 1
 have a2:=D.two_mul_natDegree_Pj_le 2
 norm_num at a1 a2
 apply natDegree_mul_le.trans
 rw[add_assoc]
 refine Nat.add_le_add le_rfl ?_
 apply (natDegree_add_le _ _).trans
 apply max_le<;>apply natDegree_mul_le.trans<;>rw[natDegree_comp_X_sq]<;>unfold cost at *<;>omega
theorem split_A47 (S:KerD45Syzygy D) (q r Δ:K[X]) (p0:S.P0≠0)
  (dd:Δ^2=delta S) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ Z0:K[X],Z0≠0∧r*(delta S)^2+q*S.R^2=Δ*loc (highPlaneSites S)^2*loc (off S)*Z0 ∧
   2*Z0.natDegree+2097158≤2*cost D+3*((delta S).natDegree+over47 S) +
    4*(loc (low D)).natDegree+2*(loc (off S)).natDegree:=by
 obtain ⟨ab,ac,bc⟩:=native_Wronskians S
 have hh:(r*(delta S)^2+q*S.R^2)^2=delta S*S.P0.comp (X^2):=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,q2,r2,ab,bc,native_P0_comp]
  unfold delta;ring
 have dn:=delta_nonzero S
 have Δn:Δ≠0:=by
  intro h;apply dn
  rw[←dd,h,zero_pow (by decide:2≠0)]
 have pn:S.P0.comp (X^2)≠0:=mt (comp_X_sq_eq_zero_iff _).mp p0
 have an:r*(delta S)^2+q*S.R^2≠0:=by
  intro h
  rw[h,zero_pow (by decide:2≠0)] at hh
  exact mul_ne_zero dn pn hh.symm
 obtain ⟨B,hb⟩:=loc_nonlow_P47 S
 have div:Δ*loc (highPlaneSites S)^2*loc (off S)∣r*(delta S)^2+q*S.R^2:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use B
  rw[hh,hb,←dd]
  ring
 obtain ⟨Z0,hz⟩:=div
 have zn:=right_ne_zero_of_mul (hz ▸ an:Δ*loc (highPlaneSites S)^2*loc (off S)*Z0≠0)
 refine ⟨Z0,zn,hz,?_⟩
 have a1:2*(r*(delta S)^2).natDegree≤6*wY+2*cost D+4*(delta S).natDegree:=by
  have d:=natDegree_mul_le (p:=r) (q:=(delta S)^2)
  rw[natDegree_pow] at d
  have e:(r^2).natDegree≤(D.gj 1).natDegree+(D.gj 0).natDegree:=by
   rw[r2]
   exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
  rw[natDegree_pow] at e
  have aa:=degABC D
  omega
 have a2:2*(q*S.R^2).natDegree≤6*wY+2*cost D+4*(delta S).natDegree+3*over47 S:=by
  have eq:(q*S.R^2)^2=(q^2*S.R)*S.R^3:=by ring
  have d:=natDegree_mul_le (p:=q^2*S.R) (q:=S.R^3)
  rw[←eq,natDegree_pow,natDegree_pow] at d
  have c:=upper_R47 S q q2
  unfold over47
  omega
 have h:=natDegree_add_le (r*(delta S)^2) (q*S.R^2)
 have g:=loc_nonzero (highPlaneSites S)
 have o:=loc_nonzero (off S)
 rw[hz,natDegree_mul (mul_ne_zero (mul_ne_zero Δn (pow_ne_zero _ g)) o) zn,
  natDegree_mul (mul_ne_zero Δn (pow_ne_zero _ g)) o,
  natDegree_mul Δn (pow_ne_zero _ g),natDegree_pow,loc_deg,loc_deg] at h
 have d2:=congrArg natDegree dd
 rw[natDegree_pow] at d2
 have ls:=loc_sum S
 norm_num[wY] at a1 a2
 rw[loc_deg,loc_deg];omega
end
section
private theorem L_cube47 (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[hasse2_mul,hasse2_square,derivative_mul,derivative_square,zero_mul,zero_add]
 ring
theorem L_sq47 (κ M f g:K[X]) (mh:hasseDeriv 2 M=κ*M.derivative):
  L κ (f^2+M*g^2)=f.derivative^2+M*g.derivative^2:=by
 unfold L
 simp only[map_add,hasse2_mul,hasse2_square,derivative_mul,derivative_square,mh,
  zero_mul,mul_zero,zero_add,add_zero]
 linear_combination κ*M.derivative*g^2*CharTwo.two_eq_zero (R:=K[X])
theorem L_left47 (κ M a b c δ R Q:K[X]) (μ:K)
  (mh:hasseDeriv 2 M=κ*M.derivative) (dd:δ.derivative=0):
  L κ (C μ*a^3*M*polyF a b c δ R*Q^4) =
   C μ*Q^4*δ^2*a*op a κ (M*(b*R^2+c*δ^2)):=by
 rw[show C μ*a^3*M*polyF a b c δ R*Q^4=a^3*((C μ*Q^4)*(M*polyF a b c δ R)) by ring,
  L_cube47,op_mul_flat _ _ _ _ (by simp[derivative_mul,derivative_fourth]) (by
   simp[hasse2_mul,hasseDeriv_C,hasse2_fourth]),
  show M*polyF a b c δ R=δ^2*(M*(b*R^2+c*δ^2))+R^4*(a*M) by unfold polyF;ring,
  op_add,op_mul_flat _ _ _ _ (derivative_square _) (by rw[hasse2_square,dd];simp),
  op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),op_aM _ _ _ mh]
 ring
theorem middle_g47 (M a b q m lo:K[X]) (μ:K) (md:M.derivative=C μ)
  (mm:b*lo^2=M*m) (q2:q^2=(a*b).derivative):
  ∃ g:K[X],g^2=(a*m).derivative∧(q*lo)^2=C μ*a*m+M*g^2:=by
 obtain ⟨g,hg⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (a*m))
 refine ⟨g,hg.symm,?_⟩
 have eq:=congrArg derivative (show a*b*lo^2=M*(a*m) by rw[mul_assoc,mm];ring)
 rw[derivative_mul,derivative_square,mul_zero,add_zero,←q2,derivative_mul,md,hg] at eq
 rw[mul_pow,eq,mul_assoc (C μ)]
theorem norm_id47 (a M m Q g G O lo δ B b c R:K[X]) (μ:K)
  (sm:M=lo*O*G) (qq:Q^2=C μ*a*m+M*g^2)
  (ff:Q^2*polyF a b c δ R=M*m*δ^4*(O*G*B)^2):
  C μ*a^3*M*polyF a b c δ R*Q^4 =
  ((δ*O*G*Q)^2*(a*lo*B))^2+M*((δ*O*G)^2*(a*lo*B*g*Q))^2:=by
 have qt:C μ*a*m=Q^2+M*g^2:=by rw[qq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 calc
  _=C μ*a^3*M*Q^2*(Q^2*polyF a b c δ R):=by ring
  _=(C μ*a*m)*a^2*M^2*δ^4*(O*G*B)^2*Q^2:=by rw[ff];ring
  _=_:=by rw[qt,sm];ring
noncomputable def flatH (δ O a lo B:K[X]):K[X]:=δ*O^2*(a*lo*B).derivative
noncomputable def flatJ (δ O a lo B g Q:K[X]):K[X]:=δ*O^2*(a*lo*B*g*Q).derivative
theorem h_order47 (κ M a b c δ R Q E G O lo B g m:K[X]) (μ:K)
  (mh:hasseDeriv 2 M=κ*M.derivative) (dd:δ.derivative=0)
  (dn:δ≠0) (gn:G≠0) (sm:M=lo*O*G) (qq:Q^2=C μ*a*m+M*g^2)
  (ff:Q^2*polyF a b c δ R=M*m*δ^4*(O*G*B)^2)
  (oe:op a κ (M*(b*R^2+c*δ^2))=G^4*E):
  C μ*a*E*Q^4=Q^4*(flatH δ O a lo B)^2+M*(flatJ δ O a lo B g Q)^2:=by
 have v:=congrArg (L κ) (norm_id47 a M m Q g G O lo δ B b c R μ sm qq ff)
 rw[L_left47 _ _ _ _ _ _ _ _ _ mh dd,oe,L_sq47 _ _ _ _ mh,
  derivative_mul,derivative_square,zero_mul,zero_add] at v
 have fp (x y:K[X]):(x^2*y).derivative=x^2*y.derivative:=by
  rw[derivative_mul,derivative_square,zero_mul,zero_add]
 rw[fp] at v
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 4 gn))
 unfold flatH flatJ
 linear_combination v
theorem flatH_flat (δ O a lo B:K[X]) (dd:δ.derivative=0):
  (flatH δ O a lo B).derivative=0:=by
 unfold flatH
 rw[derivative_mul,derivative_twice_zero,derivative_mul,dd,derivative_square]
 simp
theorem get_flatJ (M a Q H Jy E:K[X]) (μ:K) (mn:μ≠0)
  (md:M.derivative=C μ) (qn:Q≠0)
  (eq:C μ*a*E*Q^4=Q^4*H^2+M*Jy^2) (yd:Jy.derivative=0):
  ∃ J:K[X],Jy=Q^2*J∧J^2=(a*E).derivative ∧
   J.derivative=0∧C μ*a*E=H^2+M*J^2:=by
 have cn:C μ≠0:=C_ne_zero.mpr mn
 have e:(Q^2)^2*(a*E).derivative=Jy^2:=by
  rw[mul_assoc (C μ) a E] at eq
  have d:=congrArg derivative eq
  simp only[map_add,derivative_mul,derivative_C,derivative_square,derivative_fourth,
   md,zero_mul,mul_zero,add_zero,zero_add] at d
  apply mul_left_cancel₀ cn
  rw[derivative_mul]
  linear_combination d
 have div:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  (show (Q^2)^2∣Jy^2 from ⟨_,e.symm⟩)
 obtain ⟨J,hj⟩:=div
 rw[hj,mul_pow] at e
 rw[hj,derivative_mul,derivative_square,zero_mul,zero_add] at yd
 refine ⟨J,hj,(mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 qn)) e).symm,
  (mul_eq_zero.mp yd).resolve_left (pow_ne_zero 2 qn),?_⟩
 apply mul_right_cancel₀ (pow_ne_zero 4 qn)
 rw[eq,hj]
 ring
end
section
attribute [local irreducible] Ndom
theorem polyFt (a b c δ R p q r:K[X]) (p2:p^2=(a*c).derivative)
  (q2:q^2=(a*b).derivative) (r2:r^2=(b*c).derivative):
  q^2*polyF a b c δ R=a*(r*δ^2+q*R^2)^2+b*δ^2*(p*δ+q*R)^2:=by
 have syz:a*r^2+c*q^2=b*p^2:=by
  rw[p2,q2,r2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (b.derivative*a*c)*CharTwo.two_eq_zero (R:=K[X])
 unfold polyF
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination δ^4*syz-a*r^2*δ^4*CharTwo.two_eq_zero (R:=K[X])
theorem delta_qq (S:KerD45Syzygy D) (q Δ:K[X])
  (dd:Δ^2=delta S) (q2:q^2=(D.gj 2*D.gj 1).derivative):Δ∣q:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[dd,q2,(native_Wronskians S).1]
 exact dvd_mul_right _ _
theorem loc_sq (A:Finset I) (P:K[X]) (h:loc A∣P^2):loc A∣P:=by
 rw[←pow_one (loc A)]
 apply loc_dvd_pow
 intro i hi
 rw[pow_one]
 have v:=dvd_iff_isRoot.mp ((loc_factor i A hi).trans h)
 rw[IsRoot,eval_pow] at v
 exact dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp v)
theorem split_B47 (Δ δ G p q q1 r R C0 Z0:K[X]) (A:Finset I)
  (dn:Δ≠0) (gn:G≠0) (dd:Δ^2=δ) (dq:q=Δ*q1)
  (kz:p^2+q*r=δ*G^2*loc A^4*C0)
  (az:r*δ^2+q*R^2=Δ*G^2*loc A*Z0):
  ∃ B:K[X],p*δ+q*R=Δ*G*loc A*B∧loc A*B^2=q1*Z0+δ^2*loc A^3*C0:=by
 have t:(p*δ+q*R)^2=(Δ*G)^2*(loc A*(q1*Z0+δ^2*loc A^3*C0)):=by
  calc
   _=q*(r*δ^2+q*R^2)+δ^2*(p^2+q*r):=by
    rw[add_pow_char _ _ 2]
    linear_combination -q*r*δ^2*CharTwo.two_eq_zero (R:=K[X])
   _=_:=by rw[az,kz,dq,←dd];ring
 have div:Δ*G∣p*δ+q*R:=
  (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,t⟩
 obtain ⟨V,hv⟩:=div
 rw[hv,mul_pow] at t
 have tv:=mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero dn gn)) t
 obtain ⟨B,hb⟩:=loc_sq A V ⟨_,tv⟩
 refine ⟨B,by rw[hv,hb];ring,?_⟩
 apply mul_left_cancel₀ (loc_nonzero A)
 rw[←tv,hb];ring
theorem split_C47 (Δ δ G p q q1 r R C0 Z0:K[X]) (A:Finset I)
  (dn:Δ≠0) (gn:G≠0) (dd:Δ^2=δ) (dq:q=Δ*q1)
  (kz:p^2+q*r=δ*G^2*loc A^4*C0)
  (az:r*δ^2+q*R^2=Δ*G^2*loc A*Z0) (O L:K[X]) (ho:O=loc A):
  (q*L*Δ*L*O*Z0).derivative=δ^3*L^2*O^4*C0.derivative:=by
 obtain ⟨B,_,eq⟩:=split_B47 Δ δ G p q q1 r R C0 Z0 A dn gn dd dq kz az
 have hv:q*L*Δ*L*O*Z0=(Δ*L*O*B)^2+(Δ^3*L*O^2)^2*C0:=by
  rw[dq,ho]
  rw[←dd] at eq
  linear_combination -Δ^2*L^2*loc A*eq-Δ^6*L^2*loc A^4*C0*CharTwo.two_eq_zero (R:=K[X])
 rw[hv,map_add,derivative_square,derivative_mul,derivative_square,←dd]
 ring
end
section
theorem twin_norm_id47 (M a b c δ R q Q q1 G O lo B g m Δ C0 Z0:K[X]) (μ γ:K)
  (mg:γ^2=μ) (dd:Δ^2=δ) (sm:M=lo*O*G) (mm:b*lo^2=M*m)
  (ql:Q=q*lo) (qd:q=Δ*q1) (qq:Q^2=C μ*a*m+M*g^2)
  (zz:O*B^2=q1*Z0+δ^2*O^3*C0)
  (ff:q^2*polyF a b c δ R=a*(Δ*G^2*O*Z0)^2+b*δ^2*(Δ*G*O*B)^2):
  C μ*a^3*M*polyF a b c δ R*Q^4 =
  (G^2*δ*(Q*O)^2*(a*Δ*lo*B))^2 +
  M*(G^2*δ*(C γ*a^2*lo^2*(O^2*B^2+δ^2*O^4*C0)+(a*g*O^2*Δ*lo*B*Q)))^2:=by
 have qt:C μ*a*m=Q^2+M*g^2:=by rw[qq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:O^2*B^2+δ^2*O^4*C0=O*q1*Z0:=by
  have d:q1*Z0=O*B^2+δ^2*O^3*C0:=by rw[zz,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  linear_combination -O*d
 have eq:Q^2*polyF a b c δ R =
   lo^2*a*(Δ*G^2*O*Z0)^2+M*m*δ^2*(Δ*G*O*B)^2:=by
  rw[ql,mul_pow,←mm]
  linear_combination lo^2*ff
 have hγ:(C γ)^2=C μ:=by rw[←map_pow,mg]
 have hq:Q=Δ*q1*lo:=by rw[ql,qd]
 have split:C μ*a^4*lo^2*(Δ*G^2*O*Z0)^2*Q^2 =
    (G^2*δ)^2*(C γ*a^2*lo^2*(O*q1*Z0))^2:=by
  rw[hq,←dd]
  linear_combination -((G^2*Δ^2)^2*(a^2*lo^2*(O*q1*Z0))^2)*hγ
 rw[z,mul_pow (G^2*δ),add_pow_char _ _ 2]
 calc
  _=C μ*a^3*M*Q^2*(Q^2*polyF a b c δ R):=by ring
  _=M*(C μ*a^4*lo^2*(Δ*G^2*O*Z0)^2*Q^2) +
   (C μ*a*m)*a^2*M^2*Q^2*δ^2*(Δ*G*O*B)^2:=by rw[eq];ring
  _=_:=by rw[split,qt,sm];ring
theorem twin_flat47 (κ M a b c δ R q Q q1 E G O lo B g m Δ C0 Z0:K[X]) (μ γ:K)
  (mn:μ≠0) (md:M.derivative=C μ) (mh:hasseDeriv 2 M=κ*M.derivative)
  (mg:γ^2=μ) (dd:Δ^2=δ) (dn:δ≠0) (gn:G≠0) (qn:Q≠0) (sm:M=lo*O*G)
  (mm:b*lo^2=M*m) (ql:Q=q*lo) (qd:q=Δ*q1) (qq:Q^2=C μ*a*m+M*g^2)
  (zz:O*B^2=q1*Z0+δ^2*O^3*C0)
  (ff:q^2*polyF a b c δ R=a*(Δ*G^2*O*Z0)^2+b*δ^2*(Δ*G*O*B)^2)
  (oe:op a κ (M*(b*R^2+c*δ^2))=G^4*E):
  ∃ J:K[X],C γ*a^2*δ^2*lo^2*O^4*C0.derivative+(a*g*O^2*Δ*lo*B*Q).derivative=Q^2*J ∧
   J^2=(a*E).derivative∧J.derivative=0 ∧
   C μ*a*E=(O^2*(a*Δ*lo*B).derivative)^2+M*J^2:=by
 let V:=C γ*a^2*lo^2*(O^2*B^2+δ^2*O^4*C0)+(a*g*O^2*Δ*lo*B*Q)
 have vd:V.derivative=C γ*a^2*δ^2*lo^2*O^4*C0.derivative+(a*g*O^2*Δ*lo*B*Q).derivative:=by
  unfold V
  rw[map_add,derivative_mul,map_add]
  have h:(C γ*a^2*lo^2).derivative=0:=by simp[derivative_mul,derivative_square]
  have h':(O^2*B^2).derivative=0:=by simp[derivative_mul,derivative_square]
  rw[h,h',derivative_mul,
   show (δ^2*O^4).derivative=0 by simp[derivative_mul,derivative_square,derivative_fourth]]
  ring
 rw[←vd]
 refine get_flatJ _ _ _ _ _ _ _ mn md qn ?_ (derivative_twice_zero V)
 have v:=congrArg (L κ) (twin_norm_id47 M a b c δ R q Q q1 G O lo B g m Δ C0 Z0 μ γ
  mg dd sm mm ql qd qq zz ff)
 have dd':δ.derivative=0:=by rw[←dd,derivative_square]
 have fp (x:K[X]):(G^2*δ*x).derivative=G^2*δ*x.derivative:=by
  rw[derivative_mul,derivative_mul,derivative_square,dd',zero_mul,mul_zero,add_zero,zero_mul,zero_add]
 have fp2 (x:K[X]):(G^2*δ*(Q*O)^2*x).derivative=G^2*δ*(Q*O)^2*x.derivative:=by
  rw[derivative_mul,fp,derivative_square,mul_zero,zero_mul,zero_add]
 rw[L_left47 _ _ _ _ _ _ _ _ _ mh dd',oe,L_sq47 _ _ _ _ mh,fp2,fp] at v
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 4 gn))
 unfold V
 linear_combination v
end
section
attribute [local irreducible] Ndom
section
structure Twin {D:KerD45Data} (S:KerD45Syzygy D) where
 cross73:ShortCross64 D
 μ:K
 γ:K
 κ:K[X]
 E:K[X]
 B:K[X]
 p:K[X]
 q:K[X]
 r:K[X]
 m:K[X]
 g:K[X]
 J:K[X]
 Δ:K[X]
 q1:K[X]
 C0:K[X]
 Z0:K[X]
 mn:μ≠0
 mg:γ^2=μ
 md:Ndom.derivative=C μ
 mh:hasseDeriv 2 Ndom=κ*Ndom.derivative
 kd:κ.natDegree≤0
 en:E≠0
 oe:OpSite S κ=loc (highPlaneSites S)^4*E
 q2:q^2=(D.gj 2*D.gj 1).derivative
 p2:p^2=(D.gj 2*D.gj 0).derivative
 r2:r^2=(D.gj 1*D.gj 0).derivative
 p0:S.P0≠0
 qn:q≠0
 m0:m≠0
 mm:D.gj 1*loc (low D)^2=Ndom*m
 gg:g^2=(D.gj 2*m).derivative
 qq:(q*loc (low D))^2=C μ*D.gj 2*m+Ndom*g^2
 dd:Δ^2=delta S
 dn:Δ≠0
 qd:q=Δ*q1
 cn:C0≠0
 ck:p^2+q*r=delta S*loc (highPlaneSites S)^2*loc (off S)^4*C0
 cd:C0.natDegree+(delta S).natDegree+2*(loc (off S)).natDegree+over47 S+5 ≤
     2*cost D+2*(loc (low D)).natDegree
 zn:Z0≠0
 za:r*(delta S)^2+q*S.R^2=Δ*loc (highPlaneSites S)^2*loc (off S)*Z0
 zd:2*Z0.natDegree+2097158≤2*cost D+3*((delta S).natDegree+over47 S) +
    4*(loc (low D)).natDegree+2*(loc (off S)).natDegree
 by0:p*delta S+q*S.R=Δ*loc (highPlaneSites S)*loc (off S)*B
 bz:loc (off S)*B^2=q1*Z0+(delta S)^2*loc (off S)^3*C0
 jq:C γ*(D.gj 2)^2*(delta S)^2*loc (low D)^2*loc (off S)^4*C0.derivative+
   (D.gj 2*g*loc (off S)^2*Δ*loc (low D)*B*(q*loc (low D))).derivative=(q*loc (low D))^2*J
 js:J^2=(D.gj 2*E).derivative
 jd:J.derivative=0
 hj:C μ*D.gj 2*E=(loc (off S)^2*(D.gj 2*Δ*loc (low D)*B).derivative)^2+Ndom*J^2
 cap:Caps (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
   (loc (off S)).natDegree (over47 S) E.natDegree
 slack:(E.natDegree:ℤ)≤2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
   2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+over47 S)
 width63:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)≤315435000+1186*D.n3
 wr72:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)≤315140000+1200*D.n3
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
noncomputable def H:=loc (off S)^2*(D.gj 2*f.Δ*loc (low D)*f.B).derivative
noncomputable def Q:=f.q*loc (low D)
noncomputable def K0:=(f.g*f.Q).derivative
noncomputable def P:=f.g*f.H+f.Q*f.J
noncomputable def «Y» :=f.Δ*loc (low D)*loc (off S)*f.Z0
noncomputable def L0:=(f.g*f.Y).derivative
end Twin
end
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
theorem nQ:f.Q≠0:=mul_ne_zero f.qn (loc_nonzero _)
theorem Qsq:f.Q^2=C f.μ*D.gj 2*f.m+Ndom*f.g^2:=f.qq
theorem Hsq:C f.μ*D.gj 2*f.E=f.H^2+Ndom*f.J^2:=f.hj
theorem Hflat:f.H.derivative=0:=by
 rw[H,derivative_mul,derivative_square,derivative_twice_zero]
 ring
theorem PQ:f.Q*f.P=D.gj 2*loc (off S)^2*f.Δ*loc (low D)*f.B*f.K0+
   C f.γ*(D.gj 2)^2*(delta S)^2*loc (low D)^2*loc (off S)^4*f.C0.derivative:=by
 let W:=D.gj 2*f.Δ*loc (low D)*f.B
 have v:=f.jq
 rw[show D.gj 2*f.g*loc (off S)^2*f.Δ*loc (low D)*f.B*(f.q*loc (low D))=
   loc (off S)^2*(W*(f.g*f.Q)) by unfold W Q;ring,
  derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul] at v
 change _+loc (off S)^2*(W.derivative*(f.g*f.Q)+W*f.K0)=f.Q^2*f.J at v
 have u:f.H=loc (off S)^2*W.derivative:=rfl
 rw[P,u]
 unfold W at v ⊢
 linear_combination -v+loc (off S)^2*(D.gj 2*f.Δ*loc (low D)*f.B).derivative*
  (f.g*f.Q)*CharTwo.two_eq_zero (R:=K[X])
theorem YQ:(f.Q*f.Y).derivative=(delta S)^3*loc (low D)^2*loc (off S)^4*f.C0.derivative:=by
 rw[show f.Q*f.Y=f.q*loc (low D)*f.Δ*loc (low D)*loc (off S)*f.Z0 by unfold Q «Y»;ring]
 exact split_C47 _ _ _ _ _ _ _ _ _ _ _ f.dn (loc_nonzero _) f.dd f.qd f.ck f.za _ _ rfl
theorem YK:f.K0*f.Y+f.Q*f.L0=f.g*(f.Q*f.Y).derivative:=by
 rw[K0,L0,derivative_mul,derivative_mul,derivative_mul]
 linear_combination f.g.derivative*f.Q*f.Y*CharTwo.two_eq_zero (R:=K[X])
theorem Psq:f.P^2=C f.μ*(D.gj 2)^2*(f.m*f.E).derivative:=by
 rw[P,add_pow_char _ _ 2,mul_pow,mul_pow,f.Qsq]
 have z:f.g^2*f.E+f.m*f.J^2=D.gj 2*(f.m*f.E).derivative:=by
  rw[f.gg,f.js,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (D.gj 2).derivative*f.m*f.E*CharTwo.two_eq_zero (R:=K[X])
 linear_combination -f.g^2*f.Hsq+C f.μ*D.gj 2*z
end Twin
end
section
structure Frame {D:KerD45Data} (S:KerD45Syzygy D) where
 μ:K
 κ:K[X]
 E:K[X]
 P:K[X]
 B:K[X]
 p:K[X]
 q:K[X]
 r:K[X]
 mn:μ≠0
 md:Ndom.derivative=C μ
 mh:hasseDeriv 2 Ndom=κ*Ndom.derivative
 kd:κ.natDegree≤0
 en:E≠0
 oe:OpSite S κ=loc (highPlaneSites S)^4*E
 q2:q^2=(D.gj 2*D.gj 1).derivative
 p2:p^2=(D.gj 2*D.gj 0).derivative
 r2:r^2=(D.gj 1*D.gj 0).derivative
 pn:P≠0
 pz:P^2=p^2+q*r
 rz:r*(delta S)^2=q*S.R^2
 qz:q*S.R=delta S*(P+p)
 bn:B≠0
 pe:P=loc (off S)*loc (highPlaneSites S)*B
 bd:delta S*(loc (off S))^2∣B^2
 bh:2*B.natDegree+5+over47 S≤2*cost D+2*(loc (low D)).natDegree
 cap:Caps (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
   (loc (off S)).natDegree (over47 S) E.natDegree
 slack:(E.natDegree:ℤ)≤2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
   2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+over47 S)
 width63:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)≤315435000+1186*D.n3
theorem frame47 (S:KerD45Syzygy D) (p q r κ:K[X])
  (p0:S.P0=0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (sh:1000*cost D+1278*(D.n0+D.n1)≤315050000+1210*D.n3)
  (sh63:1000*cost D+1266*(D.n0+D.n1)≤315435000+1186*D.n3)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0)
  (ne:OpSite S κ≠0):Nonempty (Frame S):=by
 obtain ⟨md,mn,_⟩:=locator_structure
 obtain ⟨E,en,oe,eh⟩:=get_residual S κ mh ne
 obtain ⟨cap,slack⟩:=residual_caps S κ E kd en oe eh sh
 obtain ⟨P,pn,pz,dp,rz,qz⟩:=syz_num S p q r p0 p2 q2 r2
 obtain ⟨B,bn,pe,bd,bh⟩:=split_num S P pn dp
 exact ⟨⟨_,κ,E,P,B,p,q,r,mn,md,mh,kd,en,oe,q2,p2,r2,pn,pz,rz,qz,bn,pe,bd,bh,cap,slack,by rw[loc_deg,low_card];exact_mod_cast sh63⟩⟩
namespace Frame
variable {S:KerD45Syzygy D} (f:Frame S)
noncomputable def H:=flatH (delta S) (loc (off S)) (D.gj 2) (loc (low D)) f.B
noncomputable def Q:=f.q*loc (low D)
noncomputable def Yj (g:K[X]):=
 flatJ (delta S) (loc (off S)) (D.gj 2) (loc (low D)) f.B g f.Q
theorem hdiv:delta S*(loc (off S))^2∣f.H:=dvd_mul_right _ _
theorem hflat:f.H.derivative=0:=
 flatH_flat _ _ _ _ _ (derivative_comp_square _)
theorem yflat (g:K[X]):(f.Yj g).derivative=0:=by
 unfold Yj flatJ
 rw[derivative_mul,derivative_twice_zero,derivative_mul,derivative_square]
 unfold delta
 simp[derivative_comp_square]
theorem Pbd:2*f.P.natDegree+5+over47 S≤2*cost D+2*2097152:=by
 have b:=f.bh
 rw[loc_deg] at b
 rw[f.pe,natDegree_mul (mul_ne_zero (loc_nonzero _) (loc_nonzero _)) f.bn,
  natDegree_mul (loc_nonzero _) (loc_nonzero _),loc_deg,loc_deg]
 have h:=loc_sum S
 omega
end Frame
end
section
theorem polyF_deg (a b c δ R:K[X]) (t T:ℕ)
  (an:a≠0) (db:b.natDegree≤ t+2*wY) (dc:c.natDegree≤ t+4*wY)
  (dr:R.natDegree=δ.natDegree+wY+T) (large:t< a.natDegree+2*T):
  (polyF a b c δ R).natDegree=a.natDegree+4*R.natDegree:=by
 have rn:R≠0:=by
  intro rn
  rw[rn,natDegree_zero] at dr
  norm_num[wY] at dr;omega
 have dh:(a*R^4).natDegree=a.natDegree+4*R.natDegree:=by
  rw[natDegree_mul an (pow_ne_zero _ rn),natDegree_pow]
 have dl:(b*δ^2*R^2).natDegree<(a*R^4).natDegree:=by
  refine natDegree_mul_le.trans_lt ?_
  have d:=natDegree_mul_le (p:=b) (q:=δ^2)
  rw[natDegree_pow] at d
  rw[natDegree_pow]
  omega
 have dl2:(c*δ^4).natDegree<(a*R^4).natDegree:=by
  refine natDegree_mul_le.trans_lt ?_
  rw[natDegree_pow]
  omega
 unfold polyF
 rw[natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_add_eq_left_of_natDegree_lt dl]),
  natDegree_add_eq_left_of_natDegree_lt dl,dh]
namespace Frame
variable {S:KerD45Syzygy D} (f:Frame S)
theorem triple_B53 (j:I) (hj:3≤D.k j):
  X-C (BinaryIRSProfile.domain j)∣f.B:=by
 let L:=X-C (BinaryIRSProfile.domain j)
 let y:=C (D.y j)
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have ad:L∣a:=by
  rw[←pow_one L]
  exact (pow_dvd_pow _ (by omega:1≤2*D.k j-5)).trans (D.pow_dvd_g2_of_k j)
 have bd:L^3∣b:=(pow_dvd_pow _ (by omega:3≤2*D.k j-3)).trans
  (B6407HighThreeProfile.native_middle_contact (D:=D) j)
 have ab:L^4∣a*b:=by
  rw[show L^4=L*L^3 by ring]
  exact mul_dvd_mul ad bd
 have abc:L^4∣a*(a*y^4+b*y^2+c):=
  dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega:4≤2*D.k j-1)).trans (recv47 D j)) _
 have der (u:K[X]) (hu:L^4∣u):L^4∣u.derivative:=by
  obtain ⟨r,hr⟩:=hu
  rw[hr,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have qd:L^2∣f.q:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,f.q2]
  exact der _ ab
 have pd:L^2∣f.p:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,f.p2]
  change L^4∣(a*c).derivative
  have h:=der _ abc
  rw[show a*(a*y^4+b*y^2+c)=(a*y^2)^2+a*b*y^2+a*c by ring,
    derivative_add,derivative_add,derivative_square,zero_add,derivative_mul (f:=a*b),
    derivative_square,mul_zero,add_zero] at h
  exact (dvd_add_right (dvd_mul_of_dvd_left (der _ ab) (y^2))).mp h
 have pp:L^2∣delta S*f.P:=by
  rw[show delta S*f.P=f.q*S.R-delta S*f.p by rw[f.qz];ring]
  exact dvd_sub (dvd_mul_of_dvd_left qd _) (dvd_mul_of_dvd_right pd _)
 have bb:L^2∣Ndom*(delta S*f.B):=by
  convert dvd_mul_of_dvd_right pp (loc (low D)) using 1
  rw[loc_split S,f.pe]
  ring
 have db:L∣(Ndom*(delta S*f.B)).derivative:=by
  obtain ⟨r,hr⟩:=bb
  rw[hr,derivative_mul,derivative_square,zero_mul,zero_add]
  exact (dvd_pow_self _ (by decide:2≠0)).trans (dvd_mul_right _ _)
 have nd:L∣Ndom:=loc_factor j Finset.univ (Finset.mem_univ j)
 rw[derivative_mul,f.md] at db
 have d:L∣delta S*f.B:=(show IsUnit (C f.μ) from isUnit_C.mpr (isUnit_iff_ne_zero.mpr f.mn)).dvd_mul_left.mp
  ((dvd_add_left (dvd_mul_of_dvd_left nd _)).mp db)
 have pr:Prime L:=(irreducible_X_sub_C _).prime
 rcases pr.dvd_or_dvd d with h|h
 ·exact pr.dvd_of_dvd_pow (h.trans ((dvd_mul_right _ _).trans f.bd))
 exact h
theorem hdiv53:
  delta S*(loc (off S))^2*(loc (Finset.univ.filter (fun j:I=>3≤D.k j)))^2∣f.H:=by
 let U:=Finset.univ.filter (fun j:I=>3≤D.k j)
 have a:loc U∣D.gj 2:=by
  rw[←pow_one (loc U)]
  apply loc_dvd_pow
  intro j hj
  have:=(Finset.mem_filter.mp hj).2
  exact (pow_dvd_pow _ (by omega:1≤2*D.k j-5)).trans (D.pow_dvd_g2_of_k j)
 have b:loc U∣f.B:=by
  rw[←pow_one (loc U)]
  apply loc_dvd_pow
  intro j hj
  rw[pow_one];exact f.triple_B53 j (Finset.mem_filter.mp hj).2
 have d:(loc U)^2∣D.gj 2*loc (low D)*f.B:=by
  rw[sq]
  exact mul_dvd_mul (dvd_mul_of_dvd_left a _) b
 unfold H flatH
 apply mul_dvd_mul_left
 obtain ⟨q,e⟩:=d
 rw[e,derivative_mul,derivative_square,zero_mul,zero_add]
 exact dvd_mul_right _ _
theorem high_lost (cross:ShortCross64 D) (hh:C f.μ*D.gj 2*f.E=f.H^2):
  0<over47 S∧cost D<(D.gj 2).natDegree+2*over47 S ∧
  3*2097152+2*cost D<2*(D.gj 2).natDegree+4*wY+5*over47 S+5:=by
 have nz:C f.μ*D.gj 2*f.E≠0:=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en
 have hn:f.H≠0:=by intro h;rw[h,zero_pow (by decide)] at hh;exact nz hh
 have h3:(loc (Finset.univ.filter (fun j:I=>3≤D.k j))).natDegree=D.n3:=by
  unfold KerD45Data.n3
  exact loc_deg (Finset.univ.filter (fun j:I=>3≤D.k j))
 have hd:=natDegree_le_of_dvd f.hdiv53 hn
 rw[natDegree_mul (mul_ne_zero (delta_nonzero _) (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _)),
  natDegree_mul (delta_nonzero _) (pow_ne_zero 2 (loc_nonzero _)),natDegree_pow,natDegree_pow,
  h3] at hd
 have hh':=congrArg natDegree hh
 rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,natDegree_mul
  (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C,natDegree_pow] at hh'
 have dd:=natDegree_le_of_dvd
   (shortCross64_dvd _ _ _ _ D.g2_ne_zero f.mn hh) f.en
 have fc:1000*(cost D:ℤ)+1200*((loc (low D)).natDegree:ℤ)≤
   296041000+1090*(D.n3:ℤ)+68*f.E.natDegree:=by
  unfold ShortCross64 at cross
  have cost_eq : cost D=D.W_F-5242874:=by
   unfold cost
   rw[show 5*wY=5242875 by decide]
   omega
  rw[loc_deg,low_card,cost_eq]
  clear * - cross dd
  omega
 have r:=f.cap.zeroG_large f.width63 (a:=((D.gj 2).natDegree:ℤ)) (h:=(f.H.natDegree:ℤ)) fc
  (by exact_mod_cast (degABC D).1) f.slack (by omega) (by omega)
 norm_num[wY]
 omega
theorem gzero_drop (cross:ShortCross64 D) (hh:C f.μ*D.gj 2*f.E=f.H^2)
  (ff:C f.μ*D.gj 2*polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R =
   Ndom*(delta S)^4*f.P^2):False:=by
 obtain ⟨tover,large,contra⟩:=f.high_lost cross hh
 have dr:S.R.natDegree=(delta S).natDegree+wY+over47 S:=by unfold over47 at *;omega
 have dg:=polyF_deg _ _ _ _ _ (cost D) (over47 S) D.g2_ne_zero (degABC D).2.1 (degABC D).2.2 dr large
 let Fp:=polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
 have fn:Fp≠0:=by
  intro h;change Fp.natDegree=_ at dg
  rw[h,natDegree_zero] at dg;omega
 have nn:Ndom≠0:=by
  intro h
  have:=locator_degree;rw[h,natDegree_zero] at this;omega
 have eq:=congrArg natDegree ff
 rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) fn,
   natDegree_mul (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C,
   natDegree_mul (mul_ne_zero nn (pow_ne_zero 4 (delta_nonzero S))) (pow_ne_zero 2 f.pn),
   natDegree_mul nn (pow_ne_zero 4 (delta_nonzero S)),locator_degree,natDegree_pow,natDegree_pow] at eq
 have ub:=f.Pbd
 unfold Fp at eq
 omega
end Frame
end
section
structure Panel {S:KerD45Syzygy D} (f:Frame S) where
 m:K[X]
 g:K[X]
 J:K[X]
 qn:f.q≠0
 mn:m≠0
 gn:g≠0
 mm:D.gj 1*loc (low D)^2=Ndom*m
 gg:g^2=(D.gj 2*m).derivative
 qq:f.Q^2=C f.μ*D.gj 2*m+Ndom*g^2
 ff:f.Q^2*polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=Ndom*m*(delta S)^4*f.P^2
 jy:f.Yj g=f.Q^2*J
 js:J^2=(D.gj 2*f.E).derivative
 jd:J.derivative=0
 hj:C f.μ*D.gj 2*f.E=f.H^2+Ndom*J^2
namespace Frame
variable {S:KerD45Syzygy D} (f:Frame S)
theorem panel_nonzero (cross:ShortCross64 D) (b1:D.gj 1≠0) (qn:f.q≠0):Nonempty (Panel f):=by
 obtain ⟨m,mm⟩:=middle_m D
 have mn:m≠0:=by
  intro mz
  rw[mz,mul_zero] at mm
  exact mul_ne_zero b1 (pow_ne_zero 2 (loc_nonzero _)) mm
 obtain ⟨g,gg,qq⟩:=middle_g47 Ndom _ _ f.q m _ _ f.md mm f.q2
 have ff:f.Q^2*polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=Ndom*m*(delta S)^4*f.P^2:=by
  rw[←mm,Q,mul_pow]
  have eq:=polyF_id _ _ _ _ _ f.p _ _ _ f.p2 f.q2 f.r2 f.rz f.pz
  linear_combination loc (low D)^2*eq
 have id:C f.μ*D.gj 2*f.E*f.Q^4=f.Q^4*f.H^2+Ndom*(f.Yj g)^2:=
  h_order47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f.mh (derivative_comp_square _)
   (delta_nonzero S) (loc_nonzero _) (loc_split S) qq (by rw[←f.pe];exact ff) f.oe
 obtain ⟨J,jy,js,jd,hj⟩:=get_flatJ _ _ _ _ _ _ _ f.mn f.md
  (mul_ne_zero qn (loc_nonzero _)) id (f.yflat g)
 have gn:g≠0:=by
  intro gz
  have jz:J=0:=by
   have yz:f.Yj g=0:=by simp[gz,Yj,flatJ]
   rw[jy] at yz
   exact (mul_eq_zero.mp yz).resolve_left (pow_ne_zero 2 (mul_ne_zero qn (loc_nonzero _)))
  rw[jz,zero_pow (by decide),mul_zero,add_zero] at hj
  apply f.gzero_drop cross hj
  apply mul_right_cancel₀ mn
  change f.Q^2=_ at qq
  rw[gz,zero_pow (by decide),mul_zero,add_zero] at qq
  rw[qq] at ff
  linear_combination ff
 exact ⟨⟨m,g,J,qn,mn,gn,mm,gg,qq,ff,jy,js,jd,hj⟩⟩
end Frame
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthPanel47

section UnitGroupOfFourthWr47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
section
theorem ndomN:Ndom≠0:=by
 intro h;have n:=locator_degree;rw[h,natDegree_zero] at n;omega
theorem prodD47 (p q:K[X]):
  (p*q).derivative.natDegree≤p.natDegree+q.natDegree:=
 (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
include p
theorem nQ:f.Q≠0:=mul_ne_zero p.qn (loc_nonzero _)
theorem deg_m:p.m.natDegree+2≤cost D+2*(loc (low D)).natDegree:=by
 have d:=congrArg natDegree p.mm
 have h:=(degABC D).2.1
 norm_num[wY] at h
 have v:=natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2)
 rw[natDegree_pow] at v
 rw[natDegree_mul ndomN p.mn,locator_degree] at d
 omega
theorem deg_Q:f.Q.natDegree=1048576+p.g.natDegree:=by
 have ad:=(degABC D).1
 have md:=p.deg_m
 have less:cost D+(loc (low D)).natDegree<1000000:=by
  have e:=f.cap
  rcases e with ⟨_,_,_,_,_,_,_,_,_,_⟩
  omega
 have e:=congrArg natDegree p.qq
 have q:(C f.μ*D.gj 2*p.m).natDegree<(Ndom*p.g^2).natDegree:=by
  rw[natDegree_mul ndomN (pow_ne_zero _ p.gn),locator_degree,natDegree_pow]
  refine natDegree_mul_le.trans_lt ?_
  have d:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
  rw[natDegree_C] at d
  omega
 rw[natDegree_pow,natDegree_add_eq_right_of_natDegree_lt q,
   natDegree_mul ndomN (pow_ne_zero _ p.gn),locator_degree,natDegree_pow] at e
 omega
theorem deg_g:p.g.natDegree+2*over47 S≤ cost D+(loc (low D)).natDegree:=by
 by_cases z:over47 S=0
 ·have v:=prodD47 (D.gj 2) p.m
  rw[←p.gg,natDegree_pow] at v
  have a:=(degABC D).1
  have b:=p.deg_m
  omega
 have rn:S.R≠0:=by intro rn;apply z;unfold over47;rw[rn,natDegree_zero];omega
 have rz:=congrArg natDegree f.rz
 rw[natDegree_mul p.qn (pow_ne_zero _ rn),natDegree_pow] at rz
 have d:=natDegree_mul_le (p:=f.r) (q:=(delta S)^2)
 rw[natDegree_pow] at d
 have r:=prodD47 (D.gj 1) (D.gj 0)
 rw[← f.r2,natDegree_pow] at r
 have a:=degABC D
 have dg:=p.deg_Q
 rw[Frame.Q,natDegree_mul p.qn (loc_nonzero _)] at dg
 unfold over47 at *
 norm_num[wY] at *
 omega
theorem boundT:2*(over47 S:ℤ)≤cost D+((loc (low D)).natDegree:ℤ):=by
 have h:=p.deg_g
 omega
theorem deg_H:2*f.H.natDegree+over47 S≤2*(delta S).natDegree+4*((loc (low D)).natDegree+(loc (off S)).natDegree)+4*cost D:=by
 have h:=prodD47 (D.gj 2*loc (low D)) f.B
 have l:=natDegree_mul_le (p:=D.gj 2) (q:=loc (low D))
 have a:=(degABC D).1
 have b:=f.bh
 have hb:=natDegree_mul_le (p:=delta S*loc (off S)^2) (q:=(D.gj 2*loc (low D)*f.B).derivative)
 rw[natDegree_mul (delta_nonzero _) (pow_ne_zero 2 (loc_nonzero _)),natDegree_pow] at hb
 unfold Frame.H flatH
 omega
theorem deg_J (jn:p.J≠0):p.J.natDegree+1048576≤(delta S).natDegree+2*((loc (low D)).natDegree+(loc (off S)).natDegree)+2*cost D:=by
 have e:=congrArg natDegree p.jy
 rw[natDegree_mul (pow_ne_zero 2 p.nQ) jn,natDegree_pow] at e
 have h:=prodD47 (D.gj 2*loc (low D)*f.B*p.g) f.Q
 have l:=natDegree_mul_le (p:=D.gj 2) (q:=loc (low D))
 have l₁:=natDegree_mul_le (p:=D.gj 2*loc (low D)) (q:=f.B)
 have l₂:=natDegree_mul_le (p:=D.gj 2*loc (low D)*f.B) (q:=p.g)
 have a:=(degABC D).1
 have b:=f.bh
 have w:=p.deg_Q
 have v:(f.Yj p.g).natDegree≤(delta S).natDegree+2*(loc (off S)).natDegree+
   (D.gj 2*loc (low D)*f.B*p.g*f.Q).derivative.natDegree:=by
  unfold Frame.Yj flatJ
  refine natDegree_mul_le.trans ?_
  rw[natDegree_mul (delta_nonzero _) (pow_ne_zero 2 (loc_nonzero _)),natDegree_pow]
 omega
end Panel
end
section
attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
section
include f
theorem deg_m:f.m.natDegree+2≤cost D+2*(loc (low D)).natDegree:=by
 have d:=congrArg natDegree f.mm
 have h:=(degABC D).2.1
 norm_num[wY] at h
 have v:=natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2)
 rw[natDegree_pow] at v
 rw[natDegree_mul ndomN f.m0,locator_degree] at d
 omega
theorem deg_Q (gn:f.g≠0):f.Q.natDegree=1048576+f.g.natDegree:=by
 have ad:=(degABC D).1
 have md:=f.deg_m
 have less:cost D+(loc (low D)).natDegree<1000000:=by
  have e:=f.cap
  rcases e with ⟨_,_,_,_,_,_,_,_,_,_⟩
  omega
 have e:=congrArg natDegree f.Qsq
 have q:(C f.μ*D.gj 2*f.m).natDegree<(Ndom*f.g^2).natDegree:=by
  rw[natDegree_mul ndomN (pow_ne_zero _ gn),locator_degree,natDegree_pow]
  refine natDegree_mul_le.trans_lt ?_
  have d:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
  rw[natDegree_C] at d
  omega
 rw[natDegree_pow,natDegree_add_eq_right_of_natDegree_lt q,
   natDegree_mul ndomN (pow_ne_zero _ gn),locator_degree,natDegree_pow] at e
 omega
theorem deg_g:f.g.natDegree≤ cost D+(loc (low D)).natDegree:=by
 have v:=prodD47 (D.gj 2) f.m
 rw[←f.gg,natDegree_pow] at v
 have a:=(degABC D).1
 have b:=f.deg_m
 omega
theorem degK0:f.K0.natDegree≤ f.g.natDegree+cost D+(loc (low D)).natDegree:=by
 have main:f.K0^2=hasseDeriv 2 (C f.μ*D.gj 2*f.m*f.g^2)+f.κ*C f.μ*f.g^4:=by
  rw[K0,←hasse2_square,mul_pow,f.Qsq,
   show f.g^2*(C f.μ*D.gj 2*f.m+Ndom*f.g^2) =
    C f.μ*D.gj 2*f.m*f.g^2+Ndom*f.g^4 by ring,
   map_add,hasse2_mul Ndom,derivative_fourth,hasse2_fourth,f.mh,f.md]
  ring
 have eq:=congrArg natDegree main
 rw[natDegree_pow] at eq
 have v:=natDegree_add_le (hasseDeriv 2 (C f.μ*D.gj 2*f.m*f.g^2)) (f.κ*C f.μ*f.g^4)
 have s:=Polynomial.natDegree_hasseDeriv_le (C f.μ*D.gj 2*f.m*f.g^2) 2
 have s1:=natDegree_mul_le (p:=C f.μ*D.gj 2*f.m) (q:=f.g^2)
 have s2:=natDegree_mul_le (p:=C f.μ*D.gj 2) (q:=f.m)
 have s3:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
 have s4:=natDegree_mul_le (p:=f.κ*C f.μ) (q:=f.g^4)
 have s5:=natDegree_mul_le (p:=f.κ) (q:=C f.μ)
 have kd:=f.kd
 have dg:=f.deg_g
 have dm:=f.deg_m
 have da:=(degABC D).1
 rw[natDegree_pow] at s1 s4
 rw[natDegree_C] at s3 s5
 omega
theorem nY:f.Y≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _)) f.zn
theorem degY:f.Y.natDegree+cost D+(loc (low D)).natDegree<1048576:=by
 rw[«Y»,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _)) f.zn,
  natDegree_mul (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _),natDegree_mul f.dn (loc_nonzero _)]
 have d:=congrArg natDegree f.dd
 rw[natDegree_pow] at d
 have z:=f.zd
 have c:=f.cap
 rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
 omega
theorem flatK (h:f.C0.derivative=0):f.K0=0:=by
 by_cases gz:f.g=0
 ·rw[K0,gz,zero_mul,map_zero]
 have r:=f.YK
 rw[f.YQ,h,mul_zero,mul_zero] at r
 have x:f.K0*f.Y=f.Q*f.L0:=by
  linear_combination r-f.Q*f.L0*CharTwo.two_eq_zero (R:=K[X])
 by_contra kn
 have ln:f.L0≠0:=by
  intro w
  rw[w,mul_zero] at x
  exact mul_ne_zero kn f.nY x
 have d:=congrArg natDegree x
 rw[natDegree_mul kn f.nY,natDegree_mul f.nQ ln] at d
 have q:=f.deg_Q gz
 have k:=f.degK0
 have y:=f.degY
 omega
theorem flatP (h:f.C0.derivative=0):f.P=0:=by
 apply (mul_eq_zero.mp _).resolve_left f.nQ
 rw[f.PQ,h,f.flatK h,mul_zero,mul_zero,zero_add]
end
section
include f
theorem Hn:f.H≠0:=by
 have eq:=f.Hsq
 have nn:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en
 intro h
 rw[h,zero_pow (by decide:(2:ℕ)≠0),zero_add] at eq
 have jn:f.J≠0:=by
  intro w
  rw[w,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at eq
  exact nn eq
 have d:=congrArg natDegree eq
 rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
  natDegree_mul (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C,
  natDegree_mul ndomN (pow_ne_zero _ jn),locator_degree] at d
 have ad:=(degABC D).1
 have c:=f.cap
 rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
 omega
theorem Jn:f.J≠0:=by
 intro jz
 have hh:=f.Hsq
 rw[jz,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at hh
 have dd:=natDegree_le_of_dvd (shortCross64_dvd _ _ _ _ D.g2_ne_zero f.mn hh) f.en
 have cross:=f.cross73
 have fc:1000*(cost D:ℤ)+1200*((loc (low D)).natDegree:ℤ)≤
   296041000+1090*(D.n3:ℤ)+68*f.E.natDegree:=by
  unfold ShortCross64 at cross
  have cost_eq : cost D=D.W_F-5242874:=by
   unfold cost
   rw[show 5*wY=5242875 by decide]
   omega
  rw[loc_deg,low_card,cost_eq]
  clear * - cross dd
  omega
 have c:=f.cap
 linarith only[c.syz,c.raw,c.high,c.v0,c.l0,fc]
theorem flatGn (h:f.C0.derivative=0):f.g≠0:=by
 intro gz
 have v:=f.flatP h
 rw[P,gz,zero_mul,zero_add] at v
 exact mul_ne_zero f.nQ f.Jn v
theorem gH (h:f.C0.derivative=0):f.g*f.H=f.Q*f.J:=by
 have v:=f.flatP h
 rw[P] at v
 exact (eq_neg_of_add_eq_zero_left v).trans (CharTwo.neg_eq _)
theorem mJ (h:f.C0.derivative=0):f.m*f.J^2=f.g^2*f.E:=by
 have q:=congrArg (·^2) (f.gH h)
 simp only[mul_pow] at q
 apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero)
 linear_combination -q-f.g^2*f.Hsq-f.J^2*f.Qsq-f.J^2*f.g^2*Ndom*CharTwo.two_eq_zero (R:=K[X])
theorem mH (h:f.C0.derivative=0):f.m*f.H^2=f.Q^2*f.E:=by
 linear_combination -f.m*f.Hsq-f.E*f.Qsq-Ndom*f.mJ h-Ndom*f.E*f.g^2*CharTwo.two_eq_zero (R:=K[X])
theorem mflat (h:f.C0.derivative=0):(f.m*f.E).derivative=0:=by
 apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero (C_ne_zero.mpr f.mn) (pow_ne_zero 2 D.g2_ne_zero))
 rw[←f.Psq,f.flatP h,zero_pow (by decide:(2:ℕ)≠0)]
end
section
include f
theorem qsmall (gz:f.g=0):f.Q.natDegree≤ cost D+(loc (low D)).natDegree:=by
 have v:=congrArg natDegree f.Qsq
 rw[gz,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,natDegree_pow] at v
 have u:=natDegree_mul_le (p:=C f.μ*D.gj 2) (q:=f.m)
 have w:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
 rw[natDegree_C] at w
 have d:=f.deg_m
 have a:=(degABC D).1
 omega
theorem Cdagger (nz:f.C0.derivative≠0):
  3*(delta S).natDegree+2*(loc (low D)).natDegree+4*(loc (off S)).natDegree ≤
  f.Q.natDegree+f.Y.natDegree:=by
 have v:=prodD47 f.Q f.Y
 have d:=pow_ne_zero 3 (delta_nonzero S)
 have l:=pow_ne_zero 2 (loc_nonzero (low D))
 have o:=pow_ne_zero 4 (loc_nonzero (off S))
 rw[f.YQ,natDegree_mul (mul_ne_zero (mul_ne_zero d l) o) nz,natDegree_mul (mul_ne_zero d l) o,
  natDegree_mul d l,natDegree_pow,natDegree_pow,natDegree_pow] at v
 omega
theorem za_deg:
   f.Δ.natDegree+2*(loc (highPlaneSites S)).natDegree+(loc (off S)).natDegree+f.Z0.natDegree ≤
    max (f.r.natDegree+2*(delta S).natDegree) (f.q.natDegree+2*S.R.natDegree):=by
 have a:=natDegree_add_le (f.r*(delta S)^2) (f.q*S.R^2)
 have g:=pow_ne_zero 2 (loc_nonzero (highPlaneSites S))
 have o:=loc_nonzero (off S)
 rw[f.za,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn g) o) f.zn,
   natDegree_mul (mul_ne_zero f.dn g) o,natDegree_mul f.dn g,natDegree_pow] at a
 refine a.trans (max_le_max ?_ ?_)
 ·have vv:=(natDegree_mul_le (p:=f.r) (q:=(delta S)^2))
  rw[natDegree_pow] at vv
  exact vv
 ·have vv:=(natDegree_mul_le (p:=f.q) (q:=S.R^2))
  rw[natDegree_pow] at vv
  exact vv
theorem gn:f.g≠0:=by
 intro gz
 have nz:f.C0.derivative≠0:=fun h=> f.flatGn h gz
 have q:=f.qsmall gz
 have w:=f.Cdagger nz
 have y:=f.degY
 have d:=congrArg natDegree f.dd
 rw[natDegree_pow] at d
 have r:=prodD47 (D.gj 1) (D.gj 0)
 rw[←f.r2,natDegree_pow] at r
 have a:=(degABC D).2
 have ll:=f.za_deg
 have L:=loc_sum S
 rw[loc_deg,loc_deg] at ll
 have s:=f.cap
 rcases s with ⟨_,_,_,_,_,_,_,_,_,_⟩
 have ql:f.Q.natDegree=f.q.natDegree+(loc (low D)).natDegree:=by
  rw[Q,natDegree_mul f.qn (loc_nonzero _)]
 simp only[loc_deg,over47,wY] at *
 omega
end
section
theorem Bn:f.B≠0:=by
 intro b
 apply f.Hn
 rw[H,b,mul_zero,derivative_zero,mul_zero]
theorem q1n:f.q1≠0:=by intro z;apply f.qn;rw[f.qd,z,mul_zero]
theorem γn:C f.γ≠0:=by
 apply C_ne_zero.mpr
 intro z;apply f.mn
 rw[←f.mg,z,zero_pow (by decide:2≠0)]
theorem Pd:D.gj 2∣f.P:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[f.Psq]
 exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
noncomputable def W:=Classical.choose f.Pd
theorem PW:f.P=D.gj 2*f.W:=Classical.choose_spec f.Pd
theorem Wq:
  f.q1*f.W=loc (off S)^2*f.B*f.K0+C f.γ*D.gj 2*f.Δ^3*loc (low D)*loc (off S)^4*f.C0.derivative:=by
 have v:=f.PQ
 rw[Q,f.qd,f.PW,←f.dd] at v
 apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero D.g2_ne_zero f.dn) (loc_nonzero (low D)))
 linear_combination v
noncomputable def V:=
  f.Δ*f.C0*f.K0+C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative
theorem price:
  f.Δ^3*loc (off S)^4*f.V=f.q1*(f.B*f.W+loc (off S)*f.Z0*f.K0):=by
 have u:=f.bz
 rw[←f.dd] at u
 unfold V
 linear_combination -f.B*f.Wq-loc (off S)*f.K0*u -
  loc (off S)*f.q1*f.Z0*f.K0*CharTwo.two_eq_zero (R:=K[X])
end
end Twin
end
namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
private theorem upper_wr {g e m j l t w d c:ℕ} {u:ℤ}
  (vd:2*w≤t+d) (wd:c≤2*g+e) (dd:d≤max c (m+2*j))
  (dm:m+2≤t+2*l) (dj2:(j:ℤ)≤u):
  2*(w:ℤ)≤max ((t:ℤ)+2*(g:ℤ)+e) (2*(t:ℤ)+2*(l:ℤ)+2*u):=by
 omega
noncomputable def wr:=p.g*f.H+f.Q*p.J
theorem wr_eq:p.wr^2=C f.μ*D.gj 2*(p.g^2*f.E+p.m*p.J^2):=by
 unfold wr
 rw[add_pow_char _ _ 2,mul_pow,mul_pow,p.qq]
 linear_combination -p.g^2*p.hj
theorem wr_small (wrBound:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)≤315140000+1200*(D.n3:ℤ)) (wn:p.wr≠0):
  p.wr.natDegree<(delta S).natDegree+2*(loc (off S)).natDegree+2*D.n3:=by
 have v:=congrArg natDegree p.wr_eq
 rw[natDegree_pow] at v
 have vd:2*p.wr.natDegree≤cost D+(p.g^2*f.E+p.m*p.J^2).natDegree:=by
  rw[v]
  apply natDegree_mul_le.trans
  have:=(degABC D).1
  rw[natDegree_mul (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C]
  omega
 have gd:=p.deg_g
 have wd:(p.g^2*f.E).natDegree≤2*p.g.natDegree+f.E.natDegree:=by
  rw[natDegree_mul (pow_ne_zero _ p.gn) f.en,natDegree_pow]
 let dj:ℤ:=(delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+
  2*(cost D:ℤ)-1048576
 have key:=f.cap.smallWr wrBound p.boundT (g:=(p.g.natDegree:ℤ)) (j:=dj) (p:=(p.wr.natDegree:ℤ))
  (by omega) le_rfl
 suffices hh:2*(p.wr.natDegree:ℤ)≤max ((cost D:ℤ)+2*(p.g.natDegree:ℤ)+f.E.natDegree)
   (2*(cost D:ℤ)+2*((loc (low D)).natDegree:ℤ)+2*dj) by
  have:=key hh;omega
 by_cases z:p.J=0
 ·rw[z,zero_pow (by decide),mul_zero,add_zero] at vd;omega
 have dj1:=p.deg_J z
 have dm:=p.deg_m
 have dd:=natDegree_add_le (p.g^2*f.E) (p.m*p.J^2)
 rw[natDegree_mul p.mn (pow_ne_zero 2 z),natDegree_pow] at dd
 have dj2:(p.J.natDegree:ℤ)≤dj:=by unfold dj;clear * - dj1;omega
 exact upper_wr vd wd dd dm dj2
theorem wr_consequence (z:p.wr=0):
  f.H≠0∧p.J≠0∧f.Q^2*f.E=p.m*f.H^2:=by
 have eq:p.g*f.H=f.Q*p.J:=
  (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
 have hn:f.H≠0:=by
  intro hz
  rw[hz,mul_zero] at eq
  have jz:=(mul_eq_zero.mp eq.symm).resolve_left p.nQ
  have ee:=p.hj
  rw[hz,jz,zero_pow (by decide),mul_zero,add_zero] at ee
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en ee
 have jn:p.J≠0:=by intro h;rw[h,mul_zero] at eq;exact mul_ne_zero p.gn hn eq
 refine ⟨hn,jn,?_⟩
 have vv:=congrArg (fun x:K[X]=> x^2) eq
 rw[mul_pow,mul_pow] at vv
 apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero)
 linear_combination f.Q^2*p.hj+f.H^2*p.qq+Ndom*vv+(Ndom*f.Q^2*p.J^2)*CharTwo.two_eq_zero (R:=K[X])
end Panel
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthWr47

section UnitGroupOfFourthTwinEndLoc47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
section
theorem v_univ47:Ndom=loc Finset.univ:=rfl
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
noncomputable def v4 (P:K[X]):ℤ:=mult x (P.map i)
theorem mapN {p:K[X]} (pn:p≠0):p.map i≠0:=
 (Polynomial.map_ne_zero_iff i.injective).mpr pn
theorem vnn (p:K[X]):0≤v4 i x p:=mult_nonneg _ _
theorem vmul {p q:K[X]} (pn:p≠0) (qn:q≠0):
  v4 i x (p*q)=v4 i x p+v4 i x q:=by
 unfold v4;rw[Polynomial.map_mul,mult_mul x (mapN i pn) (mapN i qn)]
theorem vpow {p:K[X]} (pn:p≠0) (n:ℕ):
  v4 i x (p^n)=n*v4 i x p:=by
 unfold v4;rw[Polynomial.map_pow,mult_pow x (mapN i pn)]
theorem vconst (a:K):v4 i x (C a)=0:=by
 unfold v4;rw[Polynomial.map_C,mult_C]
theorem vroot {p:K[X]} (pn:p≠0):
  0<v4 i x p↔(p.map i).eval x=0:=by
 unfold v4 mult
 rw[Int.natCast_pos,rootMultiplicity_pos (mapN i pn)]
 rfl
theorem veval (p:K[X]) (a:K):(p.map i).eval (i a)=i (p.eval a):=by
 rw[eval_map,eval₂_at_apply]
theorem vunit {p:K[X]} (u:(p.map i).eval x≠0):v4 i x p=0:=by
 have pn:p≠0:=by intro z;rw[z,Polynomial.map_zero,eval_zero] at u;contradiction
 exact le_antisymm (not_lt.mp (mt (vroot i x pn).mp u)) (vnn i x p)
theorem vtwo {p:K[X]} (pn:p≠0):
  1<v4 i x p↔(p.map i).eval x=0∧(p.derivative.map i).eval x=0:=by
 unfold v4 mult
 rw[← derivative_map]
 change _↔(p.map i).IsRoot x∧((p.map i).derivative).IsRoot x
 rw[← one_lt_rootMultiplicity_iff_isRoot (mapN i pn)]
 omega
theorem vdvd {p q:K[X]} (qn:q≠0) (dv:p∣q):
  v4 i x p≤v4 i x q:=by
 obtain ⟨r,h⟩:=dv
 have nr:p*r≠0:=h ▸ qn
 rw[h,vmul i x (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)]
 exact le_add_of_nonneg_right (vnn i x r)
theorem vtri {p q r:K[X]} (pn:p≠0) (qn:q≠0) (rn:r≠0) (e:p=q+r):
  min (v4 i x q) (v4 i x r)≤v4 i x p ∧
  (v4 i x q≠v4 i x r→v4 i x p=min (v4 i x q) (v4 i x r)):=
 mult_triangle x (mapN i pn) (mapN i qn) (mapN i rn) (by rw[e,Polynomial.map_add])
def At4 (p:K[X]) (n:ℤ):=p≠0→n≤ v4 i x p
theorem a4 (p:K[X]):At4 i x p (v4 i x p):=fun _=> le_rfl
theorem a40 (p:K[X]):At4 i x p 0:=fun _=> vnn i x p
namespace At4
variable {i:K →+* F} {x:F} {p q:K[X]} {n m:ℤ}
theorem weaken (h:At4 i x p n) (le:m≤ n):At4 i x p m:=
 fun nz=> le.trans (h nz)
theorem mul (h:At4 i x p n) (g:At4 i x q m):At4 i x (p*q) (n+m):=by
 intro nz
 have pn:=left_ne_zero_of_mul nz
 have qn:=right_ne_zero_of_mul nz
 rw[vmul i x pn qn]
 exact add_le_add (h pn) (g qn)
theorem pow (h:At4 i x p n) (k:ℕ):At4 i x (p^k) (k*n):=by
 cases k with
 | zero=> simpa [At4] using a40 i x (1:K[X])
 | succ k=>
  intro nz
  have pn:p≠0:=by intro z;simp[z] at nz
  rw[vpow i x pn]
  exact mul_le_mul_of_nonneg_left (h pn) (by positivity)
theorem add (h:At4 i x p n) (g:At4 i x q n):At4 i x (p+q) n:=by
 intro nz
 by_cases pn:p=0
 ·rw[pn,zero_add] at nz ⊢;exact g nz
 by_cases qn:q=0
 ·rw[qn,add_zero] at nz ⊢;exact h nz
 exact (le_min (h pn) (g qn)).trans (vtri i x nz pn qn rfl).1
theorem deriv (h:At4 i x p n):At4 i x p.derivative (n-1):=by
 intro nz
 have pn:p≠0:=by intro z;simp[z] at nz
 have v:=h pn
 have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
  (p.map i) x (by rw[derivative_map];exact mapN i nz)
 rw[derivative_map] at e
 unfold v4 mult at v ⊢
 omega
theorem hasse [CharP F 2] (h:At4 i x p n) (k:ℕ):
  At4 i x (hasseDeriv k p) (n-k):=by
 intro nz
 have pn:p≠0:=by intro z;simp[z] at nz
 have v:=h pn
 let a:=(p.map i).rootMultiplicity x
 have dv:(X-C x)^(a-k)∣(hasseDeriv k p).map i:=by
  obtain ⟨P,eq⟩:=pow_rootMultiplicity_dvd (p.map i) x
  rw[←hasseDeriv_map,eq]
  exact order43_loss x P a k
 have b:=(le_rootMultiplicity_iff (mapN i nz)).mpr dv
 unfold a at b
 unfold v4 mult at v ⊢
 omega
end At4
end
section
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
section
theorem vnode:v4 i x Ndom≤1:=by
 by_contra! h
 have v:=((vtwo i x ndomN).mp h).2
 rw[locator_structure.1,Polynomial.map_C,eval_C] at v
 exact (_root_.map_ne_zero i).mpr locator_structure.2.1 v
theorem vloc {A:Finset I} (h:0<v4 i x (loc A)):
  ∃ j∈A,x=i (BinaryIRSProfile.domain j):=by
 have z:=(vroot i x (loc_nonzero A)).mp h
 rw[loc,Polynomial.map_prod,eval_prod,Finset.prod_eq_zero_iff] at z
 obtain ⟨j,hj,e⟩:=z
 rw[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C,sub_eq_zero] at e
 exact ⟨j,hj,e⟩
theorem vsplit (S:KerD45Syzygy D):
  v4 i x Ndom=v4 i x (loc (low D))+v4 i x (loc (off S))+v4 i x (loc (highPlaneSites S)):=by
 rw[loc_split S,vmul i x (mul_ne_zero (loc_nonzero _) (loc_nonzero _)) (loc_nonzero _),
   vmul i x (loc_nonzero _) (loc_nonzero _)]
theorem voff (S:KerD45Syzygy D) (u:0< v4 i x (loc (off S))):
  v4 i x (loc (off S))=1∧v4 i x (loc (low D))=0∧v4 i x (loc (highPlaneSites S))=0 ∧
  v4 i x Ndom=1:=by
 have a:=vnode i x
 have b:=vsplit i x S
 have c:=vnn i x (loc (low D))
 have d:=vnn i x (loc (highPlaneSites S))
 omega
theorem veven (S:KerD45Syzygy D):v4 i x (delta S)%2=0:=by
 obtain ⟨a,h⟩:=(derivative_eq_zero_iff_sq _).mp (show (delta S).derivative=0 from derivative_comp_square _)
 have an:a≠0:=by intro z;have v:=delta_nonzero S;simp[h,z] at v
 rw[h,vpow i x an]
 norm_num
theorem dR (S:KerD45Syzygy D) (h:0< v4 i x (delta S)):
  (S.R.map i).eval x=0→(S.R.derivative.map i).eval x≠0:=by
 intro r dr
 let e:K[X] →+* F:=(evalRingHom x).comp ((mapRingHom i).comp (compRingHom (X^2)))
 have hp:e S.p=0:=(vroot i x (delta_nonzero S)).mp h
 have hq:e S.q=0:=by
  change ((S.q.comp (X^2)).map i).eval x=0
  rw[S.q_comp_X_sq,Polynomial.map_pow,eval_pow,r,zero_pow (by decide)]
 have hc:e S.c=0:=by
  rw[KerD45Syzygy.R,syzygy_numerator_derivative] at dr
  exact dr
 have hg:e S.D2=0:=by
  rw[KerD45Syzygy.D2,EuclideanDomain.gcd_eq_gcd_ab]
  simp[hp,hq]
 obtain ⟨u,v,eq⟩:=S.D2_coprime_c
 have:=congrArg e eq
 simp[hg,hc] at this
theorem dR_mul (S:KerD45Syzygy D) (h:0< v4 i x (delta S)):
  S.R≠0∧v4 i x S.R≤1:=by
 have z:=dR i x S h
 have n:S.R≠0:=by intro hz;simp[hz] at z
 refine ⟨n,not_lt.mp ?_⟩
 intro b
 exact (vtwo i x n).mp b |>.elim z
theorem voffroot (S:KerD45Syzygy D) (u:0< v4 i x (loc (off S))):
  ∃ j:I,x=i (BinaryIRSProfile.domain j)∧2≤ D.k j∧S.U_eval j≠0:=by
 obtain ⟨j,hj,eq⟩:=vloc i x u
 obtain ⟨hk,no⟩:=(Finset.mem_filter.mp hj).2
 exact ⟨j,eq,hk,fun hz=> no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩
theorem dR_off (S:KerD45Syzygy D) (u:0< v4 i x (loc (off S))) (h:0< v4 i x (delta S)):
  v4 i x S.R=0:=by
 obtain ⟨j,eq,_,no⟩:=voffroot i x S u
 have d:=(vroot i x (delta_nonzero S)).mp h
 apply vunit
 intro z
 rw[eq,veval] at z d
 have dz:=i.injective (d.trans (map_zero i).symm)
 have rz:=i.injective (z.trans (map_zero i).symm)
 rw[delta,eval_comp,eval_pow,eval_X] at dz
 exact no (by rw[U_eval,dz,rz,zero_mul,zero_add])
end
section
variable [CharP F 2]
theorem vop (a κ J:K[X]):
  At4 i x (op a κ J) (2*v4 i x a-2+v4 i x J):=by
 let A:=a4 i x a
 let B:=a4 i x J
 let C₀:=a40 i x κ
 have t:At4 i x (a*a.derivative+κ*a^2) (2*v4 i x a-1):=
  ((A.mul A.deriv).weaken (by omega)).add ((C₀.mul (A.pow 2)).weaken (by omega))
 have s:At4 i x (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative) (2*v4 i x a-2):=
  (((A.mul (A.hasse 2)).weaken (by omega)).add ((A.deriv.pow 2).weaken (by omega))).add
   (((C₀.mul A).mul A.deriv).weaken (by omega))
 exact ((((A.pow 2).mul (B.hasse 2)).weaken (by omega)).add
  ((t.mul B.deriv).weaken (by omega))).add (s.mul B)
namespace Frame
variable {S:KerD45Syzygy D} (f:Frame S)
theorem ve_bound:
  2*v4 i x (D.gj 2)-2+v4 i x Ndom-4*(v4 i x Ndom-v4 i x (loc (off S))-v4 i x (loc (low D))) ≤
   v4 i x f.E:=by
 have eq:=f.oe
 have nz:=mul_ne_zero (pow_ne_zero 4 (loc_nonzero (highPlaneSites S))) f.en
 let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have vn:At4 i x J (v4 i x Ndom):=by
  intro n
  exact vdvd i x n (dvd_mul_right _ _)
 have e:At4 i x (OpSite S f.κ) (2*v4 i x (D.gj 2)-2+v4 i x Ndom):=by
  intro n
  have jn:J≠0:=by
   change op (D.gj 2) f.κ J ≠0 at n
   intro z;simp[z,op] at n
  exact (add_le_add_right (vn jn) _).trans (vop i x (D.gj 2) f.κ J n)
 rw[eq] at e
 have b:=e nz
 rw[vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at b
 have locs:=vsplit i x S
 omega
noncomputable def triple49 (D:KerD45Data):=Finset.univ.filter fun j=> 3≤ D.k j
theorem triple_degree49:(loc (triple49 D)).natDegree=D.n3:=by
 unfold triple49 KerD45Data.n3
 exact loc_deg (Finset.univ.filter fun j:I=> 3≤ D.k j)
theorem vtriple49 (h:0< v4 i x (loc (triple49 D))):
  v4 i x Ndom=1∧v4 i x (loc (triple49 D))=1:=by
 have dvd:loc (triple49 D)∣Ndom:=by
  rw[v_univ47]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have:=vdvd i x ndomN dvd
 have:=vnode i x
 omega
theorem triple60 (hit:0<v4 i x (loc (triple49 D))) (qn:f.q≠0):
  3≤v4 i x f.E∧1≤v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 have jk:3≤D.k j:=(Finset.mem_filter.mp hj).2
 let L:=X-C (BinaryIRSProfile.domain j)
 have ln:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (vroot i x ln).mpr
  rw[hx,veval];simp[L]
 have h:=frame_op_triple60 S f.κ f.mh j jk
 rw[f.oe] at h
 have op:=vdvd i x (mul_ne_zero (pow_ne_zero 4 (loc_nonzero _)) f.en) h
 rw[vpow i x ln,vmul i x (pow_ne_zero 4 (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at op
 constructor
 ·have hb:=vnode i x
  have hc:=vsplit i x S
  have hl:=vnn i x (loc (low D))
  have ho:=vnn i x (loc (off S))
  by_cases g:j∈highPlaneSites S
  ·rw[if_pos g] at op;norm_num at op;omega
  ·have ht:v4 i x (loc (highPlaneSites S))≤0:=by
    by_contra! hh
    obtain ⟨k,hk,e⟩:=vloc i x hh
    have kj:k=j:=BinaryIRSProfile.domain.injective (i.injective (e.symm.trans hx))
    exact g (kj ▸ hk)
   rw[if_neg g] at op;norm_num at op;omega
 have bd:L^3∣D.gj 1:=(pow_dvd_pow _ (by omega:3≤2*D.k j-3)).trans
  (B6407HighThreeProfile.native_middle_contact (D:=D) j)
 have dv:=dvd_mul_of_dvd_right bd (D.gj 2)
 have ab:At4 i x (D.gj 2*D.gj 1) 3:=by
  intro an
  have vv:=vdvd i x an dv
  rw[vpow i x ln] at vv
  norm_num at vv;omega
 have dr:=ab.deriv
 rw[← f.q2] at dr
 have l:=dr (pow_ne_zero 2 qn)
 rw[vpow i x qn] at l;norm_num at l;omega
end Frame
namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
include p
theorem off_E (u:0< v4 i x (loc (off S))):0< v4 i x f.E:=by
 have o:=voff i x S u
 by_contra! h
 have e:=f.ve_bound i x
 have a:v4 i x (D.gj 2)=0:=by have:=vnn i x (D.gj 2);omega
 have l:=congrArg (v4 i x) p.hj
 have nn:=mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero
 have al:=mul_ne_zero nn f.en
 have n:f.H^2+Ndom*p.J^2 ≠0:=p.hj ▸ al
 have b:At4 i x f.H 1:=by
  intro v
  exact (show 1≤ v4 i x (loc (off S)) by omega).trans (vdvd i x v
   ((dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) (by decide:2≠0)) _).trans f.hdiv))
 have c:At4 i x (Ndom*p.J^2) 1:=
  ((a4 i x Ndom).mul (a40 i x _)).weaken (by omega)
 have r:=(((b.pow 2).weaken (by norm_num:(1:ℤ)≤(2:ℕ)*(1:ℤ))).add c) n
 rw[vmul i x nn f.en,vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst] at l
 omega
/- At a triple site the leading and middle coefficients vanish to
orders at least one and three. -/
omit p in
private theorem triple_orders67 (hit:0<v4 i x (loc (Frame.triple49 D)))
    (bn:D.gj 1≠0):1≤v4 i x (D.gj 2)∧3≤v4 i x (D.gj 1):=by
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 have jk:3≤D.k j:=(Finset.mem_filter.mp hj).2
 let L:=X-C (BinaryIRSProfile.domain j)
 have ln:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (vroot i x ln).mpr
  rw[hx,veval];simp[L]
 have dv (n:ℕ) (g:K[X]) (d:L^n∣g):At4 i x g (n:ℤ):=by
  intro gn
  have:=vdvd i x gn d
  rw[vpow i x ln] at this
  exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 exact ⟨dv 1 _ ((pow_dvd_pow _ (by omega:1≤2*D.k j-5)).trans
   (D.pow_dvd_g2_of_k j)) D.g2_ne_zero,
  dv 3 _ ((pow_dvd_pow _ (by omega:3≤2*D.k j-3)).trans
   (B6407HighThreeProfile.native_middle_contact (D:=D) j)) bn⟩

/-- The two square roots gain one and two zeros respectively. -/
theorem triple_g67 (hit:0<v4 i x (loc (Frame.triple49 D))):
    1≤v4 i x p.g ∧ (p.J≠0 → 2≤v4 i x p.J):=by
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[p.mm];exact mul_ne_zero ndomN p.mn)
 obtain ⟨a,b⟩:=triple_orders67 i x hit bn
 have eq:=congrArg (v4 i x) p.mm
 rw[vmul i x bn (pow_ne_zero _ (loc_nonzero _)),vpow i x (loc_nonzero _),
   vmul i x ndomN p.mn] at eq
 have n:=(Frame.vtriple49 i x hit).1
 have l:=vnn i x (loc (low D))
 have m:2≤v4 i x p.m:=by norm_num at eq;omega
 have e:=(Frame.triple60 i x f hit p.qn).1
 constructor
 ·have h:=((a4 i x (D.gj 2)).mul (a4 i x p.m)).deriv
  rw[←p.gg] at h
  have k:=h (pow_ne_zero 2 p.gn)
  rw[vpow i x p.gn] at k
  norm_num at k
  omega
 ·intro jn
  have h:=((a4 i x (D.gj 2)).mul (a4 i x f.E)).deriv
  rw[←p.js] at h
  have k:=h (pow_ne_zero 2 jn)
  rw[vpow i x jn] at k
  norm_num at k
  omega
/-- Keep the order of B when differentiating the numerator of J.
Together with the square divisibility in the frame it pays for the
one order that differentiation can lose at an ordinary root. -/
theorem wr_cover (wn:p.wr ≠0):
  v4 i x (delta S)+2*v4 i x (loc (off S))+2*v4 i x (loc (Frame.triple49 D))≤
    v4 i x p.wr:=by
 have d:=vnn i x (delta S)
 have o:=vnn i x (loc (off S))
 have b:=vnn i x f.B
 have a:=vnn i x (D.gj 2)
 have l:=vnn i x (loc (low D))
 have g:=vnn i x p.g
 have v:=vnn i x (loc (Frame.triple49 D))
 have bd:=vdvd i x (pow_ne_zero 2 f.bn) f.bd
 rw[vmul i x (delta_nonzero S) (pow_ne_zero _ (loc_nonzero _)),vpow i x (loc_nonzero _),vpow i x f.bn] at bd
 norm_num at bd
 have triple:0<v4 i x (loc (Frame.triple49 D)) →
    v4 i x (loc (Frame.triple49 D))=1 ∧ 1≤v4 i x (D.gj 2) ∧ 1≤v4 i x p.g:=by
  intro hit
  have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[p.mm];exact mul_ne_zero ndomN p.mn)
  exact ⟨(Frame.vtriple49 i x hit).2,(triple_orders67 i x hit bn).1,(p.triple_g67 i x hit).1⟩
 by_cases pos:0<v4 i x (delta S)+2*v4 i x (loc (off S))
 ·let base:=v4 i x (delta S)+2*v4 i x (loc (off S))+2*v4 i x (loc (Frame.triple49 D))
  have num:=((a4 i x (D.gj 2)).mul (a4 i x (loc (low D)))).mul (a4 i x f.B)
  have denom:=(a4 i x (delta S)).mul ((a4 i x (loc (off S))).pow 2)
  have hg:At4 i x (p.g*f.H) base:=by
   exact ((a4 i x p.g).mul (denom.mul num.deriv)).weaken (by unfold base;omega)
  have qj:At4 i x (f.Q*p.J) base:=by
   intro nz
   have jn:=right_ne_zero_of_mul nz
   have h:=denom.mul ((num.mul (a4 i x p.g)).mul (a4 i x f.Q)).deriv
   change At4 i x (f.Yj p.g) _ at h
   rw[p.jy] at h
   have z:=h (mul_ne_zero (pow_ne_zero 2 p.nQ) jn)
   rw[vmul i x (pow_ne_zero _ p.nQ) jn,vpow i x p.nQ] at z
   rw[vmul i x p.nQ jn]
   unfold base;omega
  exact (hg.add qj) wn
 by_cases hit:0<v4 i x (loc (Frame.triple49 D))
 ·obtain ⟨vt,va,vg⟩:=triple hit
  have e:=(Frame.triple60 i x f hit p.qn).1
  have j:At4 i x p.J 2:=(p.triple_g67 i x hit).2
  have h₁:At4 i x (p.g^2*f.E) 4:=
   (((a4 i x p.g).pow 2).mul (a4 i x f.E)).weaken (by omega)
  have h₂:At4 i x (p.m*p.J^2) 4:=
   ((a40 i x p.m).mul (j.pow 2)).weaken (by omega)
  have hh:=((a40 i x (C f.μ)).mul (a4 i x (D.gj 2))).mul (h₁.add h₂)
  rw[←p.wr_eq] at hh
  have k:=hh (pow_ne_zero 2 wn)
  rw[vpow i x wn] at k
  omega
 have:=vnn i x p.wr;omega
end Panel
end
section
variable [IsAlgClosed F]
omit [IsAlgClosed F] in
theorem mapD47 (P:K[X]):(P.map i).natDegree=P.natDegree:=
 natDegree_map_eq_of_injective i.injective _
omit [IsAlgClosed F] in
theorem vSum (P:K[X]) (s:Finset F):
  (∑ x∈s,v4 i x P)≤(P.natDegree:ℤ):=by
 have b:=Int.ofNat_le.mpr (sum_multiplicities_le_degree (P.map i) s)
 rw[mapD47] at b
 simpa only [v4,mult,Nat.cast_sum] using b
theorem vFull (P:K[X]) (s:Finset F) (ss:(P.map i).roots.toFinset ⊆ s):
  (∑ x∈s,v4 i x P)=(P.natDegree:ℤ):=by
 have b:=congrArg (fun n:ℕ=> (n:ℤ)) (sum_multiplicities_eq_degree (P.map i) s ss)
 rw[mapD47] at b
 simpa only [v4,mult,Nat.cast_sum] using b
namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
theorem wr_zero [CharP F 2] (i:K →+* F) (wrBound:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)≤315140000+1200*(D.n3:ℤ)):p.wr=0:=by
 by_contra wn
 let A:=loc (Frame.triple49 D)
 let s:=(((delta S).map i).roots.toFinset ∪ ((loc (off S)).map i).roots.toFinset) ∪ (A.map i).roots.toFinset
 have h:=Finset.sum_le_sum (s:=s) (fun x _=> p.wr_cover i x wn)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h
 rw[vFull i (delta S) s (Finset.subset_union_left.trans Finset.subset_union_left),
   vFull i (loc (off S)) s (Finset.subset_union_right.trans Finset.subset_union_left),
   vFull i A s Finset.subset_union_right] at h
 have ta:A.natDegree=D.n3:=Frame.triple_degree49
 have k:=p.wr_small wrBound wn
 have w:=vSum i p.wr s
 omega
end Panel
end
end
section
attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S) {F:Type*} [Field F] (i:K →+* F) (x:F)
theorem vΔ:v4 i x (delta S)=2*v4 i x f.Δ:=by rw[←f.dd,vpow i x f.dn];norm_num
theorem vR (d:0< v4 i x f.Δ):At4 i x S.R (v4 i x (loc (highPlaneSites S))):=by
 intro rn
 have g:v4 i x (loc (highPlaneSites S))≤1:=by
  have:=vsplit i x S
  have:=vnode i x
  have:=vnn i x (loc (low D))
  have:=vnn i x (loc (off S))
  omega
 by_cases z:0< v4 i x (loc (highPlaneSites S))
 ·obtain ⟨j,hj,hx⟩:=vloc i x z
  have hp:=(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  have u:=(vroot i x (delta_nonzero S)).mp (by rw[f.vΔ];omega)
  rw[hx,veval] at u
  have du:=i.injective (u.trans (map_zero i).symm)
  rw[delta,eval_comp,eval_pow,eval_X] at du
  rw[KerD45Syzygy.isU0,U_eval,du,zero_mul,zero_add] at hp
  have r:=(vroot i x rn).mpr (by rw[hx,veval,hp,map_zero])
  omega
 have:=vnn i x S.R
 omega
theorem vk:At4 i x f.K0 (v4 i x f.Δ+v4 i x f.q1-1):=by
 rw[K0,Q,f.qd]
 exact ((a40 i x _).mul (((a4 i x _).mul (a4 i x _)).mul (a40 i x _))).deriv.weaken (by omega)
theorem vz:
  min (4*v4 i x f.Δ-2*v4 i x (loc (highPlaneSites S))) (v4 i x f.q1) ≤
   v4 i x f.Z0+v4 i x (loc (off S)):=by
 have h:=vnn i x f.Z0
 have o:=vnn i x (loc (off S))
 have g:=vnn i x (loc (highPlaneSites S))
 by_cases d:0< v4 i x f.Δ
 case neg=> omega
 have rw0:f.Δ∣f.r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[f.dd,f.r2,(native_Wronskians S).2.2]
  exact dvd_mul_right _ _
 have rw1:At4 i x f.r (v4 i x f.Δ):=fun rn=> vdvd i x rn rw0
 let k:=min (4*v4 i x f.Δ-2*v4 i x (loc (highPlaneSites S))) (v4 i x f.q1)
 have fz:At4 i x (f.r*(delta S)^2+f.q*S.R^2)
   (v4 i x f.Δ+2*v4 i x (loc (highPlaneSites S))+k):=by
  rw[f.qd]
  unfold k
  have:=f.vΔ i x
  exact ((rw1.mul ((a4 i x _).pow 2)).weaken (by omega)).add
   ((((a4 i x _).mul (a4 i x _)).mul ((f.vR i x d).pow 2)).weaken (by omega))
 rw[f.za] at fz
 have gn:=pow_ne_zero 2 (loc_nonzero (highPlaneSites S))
 have ii:=fz (mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn gn) (loc_nonzero _)) f.zn)
 rw[vmul i x (mul_ne_zero (mul_ne_zero f.dn gn) (loc_nonzero _)) f.zn,
  vmul i x (mul_ne_zero f.dn gn) (loc_nonzero _),vmul i x f.dn gn,vpow i x (loc_nonzero _)] at ii
 unfold k at ii
 omega
theorem vb:
  min (v4 i x f.q1+v4 i x f.Z0) (4*v4 i x f.Δ+3*v4 i x (loc (off S))) ≤
   v4 i x (loc (off S))+2*v4 i x f.B:=by
 have g:=(vtri i x (mul_ne_zero (loc_nonzero _) (pow_ne_zero 2 f.Bn))
  (mul_ne_zero f.q1n f.zn)
  (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (delta_nonzero S)) (pow_ne_zero 3 (loc_nonzero _))) f.cn)
  f.bz).1
 rw[vmul i x (loc_nonzero _) (pow_ne_zero _ f.Bn),vpow i x f.Bn,
  vmul i x f.q1n f.zn,vmul i x (mul_ne_zero (pow_ne_zero _ (delta_nonzero S)) (pow_ne_zero _ (loc_nonzero _))) f.cn,
  vmul i x (pow_ne_zero _ (delta_nonzero S)) (pow_ne_zero _ (loc_nonzero _)),
  vpow i x (delta_nonzero S),f.vΔ,vpow i x (loc_nonzero _)] at g
 have:=vnn i x f.C0
 omega
end Twin
namespace Frame
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
theorem shiftCore52 {S:KerD45Syzygy D} (bn:D.gj 1≠0) (j:I) (hj:x=i (BinaryIRSProfile.domain j)) (jk:3≤ D.k j):
  At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (highPlaneSites S))) ∧
  At4 i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5 ∧
  3≤ v4 i x (D.gj 1)∧1≤ v4 i x (D.gj 2):=by
 let ℓ:=X-C (BinaryIRSProfile.domain j)
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x ℓ:=by
  apply (vroot i x ln).mpr
  rw[hj,veval];simp[ℓ]
 have div (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
  intro gn
  have:=vdvd i x gn d
  rw[vpow i x ln] at this
  exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 refine ⟨?_,div 5 _ ((pow_dvd_pow _ (by omega:5≤2*D.k j-1)).trans (recv47 D j)),
   div 3 _ ((pow_dvd_pow _ (by omega:3≤2*D.k j-3)).trans
    (B6407HighThreeProfile.native_middle_contact (D:=D) j)) bn,
   div 1 _ ((pow_dvd_pow _ (by omega:1≤2*D.k j-5)).trans (D.pow_dvd_g2_of_k j)) D.g2_ne_zero⟩
 intro nz
 by_cases hg:0< v4 i x (loc (highPlaneSites S))
 case neg=> have:=vnn i x (S.R+delta S*C (D.y j));omega
 obtain ⟨k,hk,hx⟩:=vloc i x hg
 have kj:k=j:=BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans hj))
 subst k
 have val:=in_plane_value S (Finset.mem_filter.mp hk).1
 have y:0< v4 i x (S.R+delta S*C (D.y j)):=by
  apply (vroot i x nz).mpr
  rw[hj,veval,eval_add,eval_mul,eval_C,val]
  simp[delta,CharTwo.add_self_eq_zero]
 have:=vnode i x
 have:=vsplit i x S
 have:=vnn i x (loc (low D))
 have:=vnn i x (loc (off S))
 omega
end Frame
private theorem v_price60 {h o d r z b p a e cd v:ℤ} (hg:0≤h) (oo:0≤o) (dd:0≤d)
  (rr:0≤r) (ze:0≤z) (bb:0≤b) (pp:0≤p) (s:h+o≤1)
  (za:min (4*d-2*h) r≤z+o) (ba:min (r+z) (4*d+3*o)≤o+2*b)
  (pn:min (d+(d+r-1)) (a+b+cd)≤p)
  (pv:r+min b (o+z+(d+r-1))≤3*d+4*o+p)
  (dc:r+z≤4*d+3*o+cd+1) (cp:0≤cd) (ap:0≤a) (en:0≤e)
  (pell:min (2*(2*o+d+b-1)) (h+o)≤a+e)
  (tr:0<v→v=1∧3≤e∧1≤a∧(e = 3 → o = 0∧1≤d+b∧d+b≤2∧2≤d+r)): r+4*v≤p+2*o+e:=by
 have ub:r≤p+2*o+1:=by
  by_cases dz:d=0
  ·omega
  by_cases q:r≤2*d
  ·omega
  omega
 by_cases t:0<v
 ·obtain ⟨ht,he,ha,slot⟩:=tr t
  by_cases eq:e=3
  ·obtain ⟨oo1,lo,hi,dq⟩:=slot eq
   by_cases dz:d=0
   ·omega
   omega
  by_cases dz:d=0
  ·omega
  by_cases q:r≤2*d<;>omega
 by_cases g:0<e
 ·omega
 by_cases dz:d=0
 ·omega
 by_cases q:r≤2*d
 ·omega
 omega
namespace Twin
variable {S:KerD45Syzygy D}
private theorem translated67 (f:Twin S) (y:K):
  op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (highPlaneSites S)^4*f.E:=by
 obtain ⟨Δ,hd⟩:=(derivative_eq_zero_iff_sq _).mp
  (show (delta S).derivative=0 from derivative_comp_square _)
 have dd:Δ^2=delta S:=hd.symm
 rw[←f.oe]
 unfold OpSite
 change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*Ndom) by
      rw[add_pow_char _ _ 2,←dd]
      linear_combination Ndom*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_aM _ _ _ f.mh,mul_zero,add_zero]
variable {S:KerD45Syzygy D} (f:Twin S) {F:Type*} [Field F] (i:K →+* F) (x:F)
/-- A triple site is also a zero of the leading coefficient.
    This is the extra unit in the local V estimate. -/
theorem tripleLeading64 (hit:0<v4 i x (loc (Frame.triple49 D))):
    1≤v4 i x (D.gj 2):=by
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 have jk:3≤D.k j:=(Finset.mem_filter.mp hj).2
 let L:=X-C (BinaryIRSProfile.domain j)
 have ad:L∣D.gj 2:=by
  rw[←pow_one L]
  exact (pow_dvd_pow _ (by omega:1≤2*D.k j-5)).trans (D.pow_dvd_g2_of_k j)
 have ln:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (vroot i x ln).mpr
  rw[hx,veval];simp[L]
 have h:=vdvd i x D.g2_ne_zero ad
 omega
theorem tE60 (hit:0<v4 i x (loc (Frame.triple49 D))):
 3≤v4 i x f.E:=by
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 have jk:3≤D.k j:=(Finset.mem_filter.mp hj).2
 let L:=X-C (BinaryIRSProfile.domain j)
 have ln:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (vroot i x ln).mpr
  rw[hx,veval];simp[L]
 have h:=frame_op_triple60 S f.κ f.mh j jk
 rw[f.oe] at h
 have op:=vdvd i x (mul_ne_zero (pow_ne_zero 4 (loc_nonzero _)) f.en) h
 rw[vpow i x ln,vmul i x (pow_ne_zero 4 (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at op
 have hb:=vnode i x
 have hc:=vsplit i x S
 have hl:=vnn i x (loc (low D))
 have ho:=vnn i x (loc (off S))
 by_cases g:j∈highPlaneSites S
 ·rw[if_pos g] at op;norm_num at op;omega
 ·have ht:v4 i x (loc (highPlaneSites S))≤0:=by
   by_contra! hh
   obtain ⟨k,hk,e⟩:=vloc i x hh
   have kj:k=j:=BinaryIRSProfile.domain.injective (i.injective (e.symm.trans hx))
   exact g (kj ▸ hk)
  rw[if_neg g] at op;norm_num at op;omega
theorem dc60 (nz:f.C0.derivative≠0):
  v4 i x f.q1+v4 i x f.Z0≤4*v4 i x f.Δ+3*v4 i x (loc (off S))+v4 i x f.C0.derivative+1:=by
 have a:At4 i x (f.Q*f.Y)
   (v4 i x f.Δ+v4 i x f.q1+v4 i x (loc (low D))+
    (v4 i x f.Δ+v4 i x (loc (low D))+v4 i x (loc (off S))+v4 i x f.Z0)):=by
  rw[Q,«Y»,f.qd]
  exact (((a4 i x _).mul (a4 i x _)).mul (a4 i x _)).mul
   ((((a4 i x _).mul (a4 i x _)).mul (a4 i x _)).mul (a4 i x _))
 have c:=a.deriv
 rw[f.YQ] at c
 have dn:=pow_ne_zero 3 (delta_nonzero S)
 have ln:=pow_ne_zero 2 (loc_nonzero (low D))
 have onz:=pow_ne_zero 4 (loc_nonzero (off S))
 have q:=c (mul_ne_zero (mul_ne_zero (mul_ne_zero dn ln) onz) nz)
 rw[vmul i x (mul_ne_zero (mul_ne_zero dn ln) onz) nz,vmul i x (mul_ne_zero dn ln) onz,
    vmul i x dn ln,vpow i x (delta_nonzero _),vpow i x (loc_nonzero _),vpow i x (loc_nonzero _),f.vΔ] at q
 norm_num at q
 omega
theorem pell60:
 min (2*(2*v4 i x (loc (off S))+v4 i x f.Δ+v4 i x f.B-1))
    (v4 i x (loc (highPlaneSites S))+v4 i x (loc (off S)))≤v4 i x (D.gj 2)+v4 i x f.E:=by
 have hd:At4 i x f.H (2*v4 i x (loc (off S))+v4 i x f.Δ+v4 i x f.B-1):=by
  rw[H]
  exact (((a4 i x _).pow 2).mul ((((a40 i x _).mul (a4 i x _)).mul (a40 i x _)).mul (a4 i x _)).deriv).weaken (by omega)
 have h:=hd f.Hn
 have t:=(vtri i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en)
  (pow_ne_zero 2 f.Hn) (mul_ne_zero ndomN (pow_ne_zero 2 f.Jn)) f.Hsq).1
 rw[vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
  vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst,vpow i x f.Hn,
  vmul i x ndomN (pow_ne_zero _ f.Jn),vpow i x f.Jn] at t
 have:=vnn i x f.J
 have:=vsplit i x S
 have:=vnn i x (loc (low D))
 norm_num at t
 omega
theorem triplePay73 [CharP F 2] (hit:0<v4 i x (loc (Frame.triple49 D)))
    (te:v4 i x f.E=3):
    v4 i x (D.gj 2)=1:=by
 obtain ⟨nv,tv⟩:=Frame.vtriple49 i x hit
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 obtain ⟨r,c,b,a⟩:=Frame.shiftCore52 (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 let P:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ P=loc (highPlaneSites S)^4*f.E:=f.translated67 (D.y j)
 have hn:op (D.gj 2) f.κ P≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en
 have jn:P≠0:=by intro z;simp[z,op] at hn
 have va:=vnn i x (loc (low D))
 have vb:=vnn i x (loc (off S))
 have vc:=vnn i x (loc (highPlaneSites S))
 have vs:=vsplit i x S
 have vj:4+2*v4 i x (loc (highPlaneSites S))≤v4 i x P:=by
  have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have c2:=c.mul ((a40 i x (delta S)).pow 2)
  have hv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
  unfold P
  norm_num at hv
  omega
 have vo:=vop i x (D.gj 2) f.κ P hn
 have eq:=congrArg (v4 i x) he
 rw[vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at eq
 norm_num at eq
 omega
private theorem triple_slot67 [CharP F 2] (hit:0<v4 i x (loc (Frame.triple49 D)))
    (te:v4 i x f.E=3):
    v4 i x (loc (off S))=0 ∧
    1≤v4 i x f.Δ+v4 i x f.B ∧ v4 i x f.Δ+v4 i x f.B≤2 ∧
    2≤v4 i x f.Δ+v4 i x f.q1:=by
 obtain ⟨nv,tv⟩:=Frame.vtriple49 i x hit
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 obtain ⟨r,c,b,a⟩:=Frame.shiftCore52 (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 let P:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ P=loc (highPlaneSites S)^4*f.E:=f.translated67 (D.y j)
 have hn:op (D.gj 2) f.κ P≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en
 have jn:P≠0:=by intro z;simp[z,op] at hn
 have va:=vnn i x (loc (low D))
 have vb:=vnn i x (loc (off S))
 have vc:=vnn i x (loc (highPlaneSites S))
 have vs:=vsplit i x S
 have vj:4+2*v4 i x (loc (highPlaneSites S))≤v4 i x P:=by
  have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have c2:=c.mul ((a40 i x (delta S)).pow 2)
  have hv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
  unfold P
  norm_num at hv
  omega
 have vo:=vop i x (D.gj 2) f.κ P hn
 have eq:=congrArg (v4 i x) he
 rw[vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at eq
 norm_num at eq
 have al:v4 i x (D.gj 2)=1:=by omega
 have ol:v4 i x (loc (off S))=0:=by omega
 have ll:v4 i x (loc (low D))=0:=by omega
 have qq:2≤v4 i x f.Δ+v4 i x f.q1:=by
  have t:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv
  rw[←f.q2] at t
  have v:=t (pow_ne_zero 2 f.qn)
  rw[vpow i x f.qn,f.qd,vmul i x f.dn f.q1n] at v
  norm_num at v;omega
 have hd:v4 i x f.H=2:=by
  have t:=(vtri i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en)
   (pow_ne_zero 2 f.Hn) (mul_ne_zero ndomN (pow_ne_zero 2 f.Jn)) f.Hsq).2
  rw[vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
   vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst,vpow i x f.Hn,
   vmul i x ndomN (pow_ne_zero _ f.Jn),vpow i x f.Jn] at t
  norm_num at t
  omega
 let W:=D.gj 2*f.Δ*loc (low D)*f.B
 have wn:W≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero D.g2_ne_zero f.dn) (loc_nonzero _)) f.Bn
 have wd:W.derivative≠0:=right_ne_zero_of_mul (show loc (off S)^2*W.derivative≠0 from f.Hn)
 have hW:v4 i x W.derivative=2:=by
  change v4 i x (loc (off S)^2*W.derivative)=2 at hd
  rw[vmul i x (pow_ne_zero _ (loc_nonzero _)) wd,vpow i x (loc_nonzero _)] at hd
  omega
 have wv:v4 i x W=1+v4 i x f.Δ+v4 i x f.B:=by
  unfold W
  rw[vmul i x (mul_ne_zero (mul_ne_zero D.g2_ne_zero f.dn) (loc_nonzero _)) f.Bn,
   vmul i x (mul_ne_zero D.g2_ne_zero f.dn) (loc_nonzero _),vmul i x D.g2_ne_zero f.dn,al,ll]
  omega
 have dlo:=vnn i x f.Δ
 have blo:=vnn i x f.B
 have val:1<v4 i x W:=(vtwo i x wn).mpr
   ⟨(vroot i x wn).mp (by omega),(vroot i x wd).mp (by omega)⟩
 have deg:=(a4 i x W).deriv wd
 omega

theorem vlocal [CharP F 2] (nz:f.C0.derivative≠0) (vn:f.V≠0):
  v4 i x f.q1+4*v4 i x (loc (Frame.triple49 D))≤v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E:=by
 have g:=vnn i x (loc (highPlaneSites S))
 have o:=vnn i x (loc (off S))
 have r:=vnn i x f.q1
 have b:=vnn i x f.B
 have z:=vnn i x f.Z0
 have p:=vnn i x f.V
 have d:=vnn i x f.Δ
 have s:v4 i x (loc (highPlaneSites S))+v4 i x (loc (off S))≤1:=by
  have:=vsplit i x S
  have:=vnode i x
  have:=vnn i x (loc (low D))
  omega
 have pn:min (v4 i x f.Δ+(v4 i x f.Δ+v4 i x f.q1-1))
   (v4 i x (D.gj 2)+v4 i x f.B+v4 i x f.C0.derivative)≤v4 i x f.V:=by
  have c:=((a4 i x f.Δ).mul (a40 i x f.C0)).mul (f.vk i x)
  have f0:=((a40 i x (C f.γ)).mul (a4 i x (D.gj 2))).mul (a40 i x (loc (low D)))
  have h:=(f0.mul (a4 i x f.B)).mul (a4 i x f.C0.derivative)
  exact ((c.weaken (by omega)).add (h.weaken (by omega))) vn
 have pv:v4 i x f.q1+min (v4 i x f.B) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1-1)) ≤
   3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
  have a:=(a4 i x f.B).mul (a40 i x f.W)
  have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul (f.vk i x)
  have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (loc_nonzero (off S)))) vn
  have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
    (v4 i x f.q1+min (v4 i x f.B) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1-1))):=by
   rw[f.price]
   exact (a4 i x f.q1).mul ((a.weaken (by omega)).add (u.weaken (by omega)))
  have n:=h v
  rw[vmul i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (loc_nonzero _))) vn,
    vmul i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (loc_nonzero _)),
    vpow i x f.dn,vpow i x (loc_nonzero _)] at n
  omega
 exact v_price60 g o d r z b p s (f.vz i x) (f.vb i x) pn pv (f.dc60 i x nz)
   (vnn i x _) (vnn i x _) (vnn i x _) (f.pell60 i x)
   (fun hit=>⟨(Frame.vtriple49 i x hit).2,f.tE60 i x hit,tripleLeading64 i x hit,f.triple_slot67 i x hit⟩)
theorem Vlo [CharP F 2] [IsAlgClosed F] (i:K →+* F) (nz:f.C0.derivative≠0) (vn:f.V≠0):
  f.q1.natDegree+4*D.n3≤f.V.natDegree+2*(loc (off S)).natDegree+f.E.natDegree:=by
 let s:=(f.q1.map i).roots.toFinset ∪ ((loc (Frame.triple49 D)).map i).roots.toFinset
 have h:=Finset.sum_le_sum (s:=s) (fun x _=> f.vlocal i x nz vn)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h
 rw[vFull i f.q1 s Finset.subset_union_left,
   vFull i (loc (Frame.triple49 D)) s Finset.subset_union_right,Frame.triple_degree49] at h
 have p:=vSum i f.V s
 have z:=vSum i f.E s
 have o:=vSum i (loc (off S)) s
 omega
end Twin
section
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
theorem Cdagger53 (nz:f.C0.derivative≠0):
  3*(delta S).natDegree+2*(loc (low D)).natDegree+4*(loc (off S)).natDegree+f.C0.derivative.natDegree ≤
  f.Q.natDegree+f.Y.natDegree:=by
 have v:=prodD47 f.Q f.Y
 have d:=pow_ne_zero 3 (delta_nonzero S)
 have l:=pow_ne_zero 2 (loc_nonzero (low D))
 have o:=pow_ne_zero 4 (loc_nonzero (off S))
 rw[f.YQ,natDegree_mul (mul_ne_zero (mul_ne_zero d l) o) nz,natDegree_mul (mul_ne_zero d l) o,
  natDegree_mul d l,natDegree_pow,natDegree_pow,natDegree_pow] at v
 omega
theorem degV:
  f.V.natDegree≤ max (f.Δ.natDegree+f.C0.natDegree+f.K0.natDegree)
   (cost D+(loc (low D)).natDegree+f.B.natDegree+f.C0.derivative.natDegree):=by
 unfold V
 apply (natDegree_add_le _ _).trans
 apply max_le_max
 ·exact natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
 ·have d:=(degABC D).1
  have a:=(natDegree_mul_le (p:=C f.γ) (q:=D.gj 2))
  rw[natDegree_C] at a
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ le_rfl)
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (a.trans (by omega)) le_rfl)) le_rfl
theorem degB:
  (loc (off S)).natDegree+2*f.B.natDegree≤
   max (f.q1.natDegree+f.Z0.natDegree) (2*(delta S).natDegree+3*(loc (off S)).natDegree+f.C0.natDegree):=by
 have v:=natDegree_add_le (f.q1*f.Z0) ((delta S)^2*loc (off S)^3*f.C0)
 rw[←f.bz,natDegree_mul (loc_nonzero _) (pow_ne_zero _ f.Bn),natDegree_pow] at v
 have d:=pow_ne_zero 2 (delta_nonzero S)
 have o:=pow_ne_zero 3 (loc_nonzero (off S))
 rw[natDegree_mul f.q1n f.zn,natDegree_mul (mul_ne_zero d o) f.cn,natDegree_mul d o,
  natDegree_pow,natDegree_pow] at v
 exact v
end Twin
end
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
private theorem clear73 {h o d r z b p a c w v : ℤ}
 (hn:0≤h) (on:0≤o) (dn:0≤d) (rn:0≤r) (zn:0≤z) (bn:0≤b) (pn:0≤p) (wn:0≤w)
 (an:0≤a) (cn:0≤c) (vn:0≤v) (vx:v≤1) (s:h+o≤1)
 (za:min (4*d-2*h) r≤z+o) (ba:min (r+z) (4*d+3*o)≤o+2*b)
 (dc:r+z≤4*d+3*o+c+1)
 (win:a=0 → 0<h+o → 0<r → 1≤w)
 (tr:0<v → 1≤a ∧ 2≤w ∧ 2≤d+r)
 (first:min (d+(d+r+v-1)) (a+b+c)≤p)
 (next:r+min (b+w) (o+z+(d+r+v-1))≤3*d+4*o+p):
 r+v≤p+2*o:=by
 by_cases hit:v=1
 ·obtain ⟨va,ww,dr⟩:=tr (by omega)
  by_cases dz:d=0
  ·omega
  by_cases q:r≤2*d
  ·omega
  omega
 by_cases dz:d=0
 ·omega
 by_cases q:r≤2*d
 ·omega
 omega
theorem sharpW73: f.W^2=C f.μ*(f.m*f.E).derivative:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 D.g2_ne_zero)
 rw[←mul_pow,←f.PW,f.Psq]
 ring
private theorem wLower73 (n m:ℤ) (nn:n≤v4 i x f.m)
    (en:2*m≤n+v4 i x f.E-1):At4 i x f.W m:=by
 intro wn
 have d:=((a40 i x (C f.μ)).mul (((a4 i x f.m).mul (a4 i x f.E)).deriv))
 rw[←f.sharpW73] at d
 have u:=d (pow_ne_zero 2 wn)
 rw[vpow i x wn] at u
 omega
private theorem tripleExtra73 [CharP F 2] (hit:0<v4 i x (loc (Frame.triple49 D))):
 1≤v4 i x (D.gj 2) ∧ 1≤v4 i x f.g ∧ 2≤v4 i x f.Δ+v4 i x f.q1 ∧ At4 i x f.W 2:=by
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 obtain ⟨_,_,b,a⟩:=Frame.shiftCore52 (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 have eq:=congrArg (v4 i x) f.mm
 rw[vmul i x bn (pow_ne_zero _ (loc_nonzero _)),vpow i x (loc_nonzero _),
  vmul i x ndomN f.m0] at eq
 have n:=(Frame.vtriple49 i x hit).1
 have l:=vnn i x (loc (low D))
 have m:2≤v4 i x f.m:=by omega
 refine ⟨a,?_,?_,f.wLower73 i x 2 2 m (by have:=f.tE60 i x hit;omega)⟩
 ·have h:=((a4 i x (D.gj 2)).mul (a4 i x f.m)).deriv
  rw[←f.gg] at h
  have k:=h (pow_ne_zero 2 f.gn)
  rw[vpow i x f.gn] at k
  omega
 ·have t:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv
  rw[←f.q2] at t
  have u:=t (pow_ne_zero 2 f.qn)
  rw[vpow i x f.qn,f.qd,vmul i x f.dn f.q1n] at u
  omega
private theorem ordinaryW73 (ep:0<v4 i x f.E) (aa:v4 i x (D.gj 2)=0)
 (ho:0<v4 i x (loc (highPlaneSites S))+v4 i x (loc (off S))) (rr:0<v4 i x f.q1):
 At4 i x f.W 1:=by
 have u:1≤v4 i x Ndom:=by
  have:=vsplit i x S
  have:=vnn i x (loc (low D))
  omega
 have qq:v4 i x f.Q≥1:=by
  rw[Q,f.qd,vmul i x (mul_ne_zero f.dn f.q1n) (loc_nonzero _),vmul i x f.dn f.q1n]
  have:=vnn i x f.Δ
  have:=vnn i x (loc (low D))
  omega
 have m:1≤v4 i x f.m:=by
  have eq:C f.μ*D.gj 2*f.m=f.Q^2+Ndom*f.g^2:=by
   rw[f.Qsq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have aa1:=((a4 i x f.Q).pow 2).weaken (show (1:ℤ)≤_ by omega)
  have aa2:=((a4 i x Ndom).mul (a40 i x (f.g^2))).weaken (show (1:ℤ)≤_ by omega)
  have hh:=aa1.add aa2
  rw[←eq] at hh
  have hh1:=hh (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.m0)
  rw[vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.m0,
    vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst] at hh1
  omega
 intro wn
 have d:=((a40 i x (C f.μ)).mul (((a4 i x f.m).mul (a4 i x f.E)).deriv))
 rw[←f.sharpW73] at d
 have s:=d (pow_ne_zero 2 wn)
 rw[vpow i x wn] at s
 omega
theorem vlocal73 [CharP F 2] (nz:f.C0.derivative≠0) (vn:f.V≠0):
  v4 i x f.q1+v4 i x (loc (Frame.triple49 D))≤v4 i x f.V+2*v4 i x (loc (off S)):=by
 have g:=vnn i x (loc (highPlaneSites S))
 have o:=vnn i x (loc (off S))
 have r:=vnn i x f.q1
 have b:=vnn i x f.B
 have z:=vnn i x f.Z0
 have p:=vnn i x f.V
 have d:=vnn i x f.Δ
 have s:v4 i x (loc (highPlaneSites S))+v4 i x (loc (off S))≤1:=by
  have:=vsplit i x S
  have:=vnode i x
  have:=vnn i x (loc (low D))
  omega
 let tr:=v4 i x (loc (Frame.triple49 D))
 have tv:0≤tr:=vnn i x (loc (Frame.triple49 D))
 have tx:tr≤1:=by
  by_cases e:0<tr
  ·exact le_of_eq (Frame.vtriple49 (D:=D) i x e).2
  omega
 by_cases ep:0<v4 i x f.E
 case neg=>
  have old:=f.vlocal i x nz vn
  change 0≤v4 i x (loc (Frame.triple49 D)) at tv
  clear * - ep tv old
  omega
 have ex:∃w:ℤ, 0≤w ∧ At4 i x f.W w ∧
   (v4 i x (D.gj 2)=0 → 0<v4 i x (loc (highPlaneSites S))+v4 i x (loc (off S)) → 0<v4 i x f.q1 → 1≤w) ∧
   (0<tr → 1≤v4 i x (D.gj 2) ∧ 2≤w ∧ 2≤v4 i x f.Δ+v4 i x f.q1):=by
  by_cases hit:0<tr
  ·have hh:=f.tripleExtra73 i x hit
   exact ⟨2,by decide,hh.2.2.2,fun _ _ _ => by decide,fun _=>⟨hh.1,le_rfl,hh.2.2.1⟩⟩
  by_cases ww:1≤v4 i x f.W ∨ f.W=0
  ·exact ⟨1,by decide,fun n=>ww.resolve_right n,fun _ _ _=>le_rfl,fun q=>False.elim (hit q)⟩
  refine ⟨0,le_rfl,a40 i x _,?_,fun q=>False.elim (hit q)⟩
  intro aa ho rr
  exact False.elim (ww (.inl (f.ordinaryW73 i x ep aa ho rr (fun a=>ww (.inr a)))))
 obtain ⟨w,wn,wpay,ordinary,triple⟩:=ex
 have vk:At4 i x f.K0 (v4 i x f.Δ+v4 i x f.q1+tr-1):=by
  have gn:tr≤v4 i x f.g:=by
   by_cases hit:0<tr
   ·exact tx.trans (f.tripleExtra73 i x hit).2.1
   have:=vnn i x f.g
   omega
  rw[K0,Q,f.qd]
  exact ((a4 i x f.g).mul (((a4 i x f.Δ).mul (a4 i x f.q1)).mul (a40 i x (loc (low D))))).deriv.weaken (by clear * - gn;omega)
 have pn:min (v4 i x f.Δ+(v4 i x f.Δ+v4 i x f.q1+tr-1))
   (v4 i x (D.gj 2)+v4 i x f.B+v4 i x f.C0.derivative)≤v4 i x f.V:=by
  have c:=((a4 i x f.Δ).mul (a40 i x f.C0)).mul vk
  have f0:=((a40 i x (C f.γ)).mul (a4 i x (D.gj 2))).mul (a40 i x (loc (low D)))
  have h:=(f0.mul (a4 i x f.B)).mul (a4 i x f.C0.derivative)
  simp only [zero_add,add_zero] at c h
  exact ((c.weaken (min_le_left _ _)).add (h.weaken (min_le_right _ _))) vn
 have pv:v4 i x f.q1+min (v4 i x f.B+w) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1+tr-1)) ≤
   3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
  have a:=(a4 i x f.B).mul wpay
  have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul vk
  have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (loc_nonzero (off S)))) vn
  have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
    (v4 i x f.q1+min (v4 i x f.B+w) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1+tr-1))):=by
   rw[f.price]
   exact (a4 i x f.q1).mul ((a.weaken (min_le_left _ _)).add (u.weaken (min_le_right _ _)))
  have n:=h v
  rw[vmul i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (loc_nonzero _))) vn,
    vmul i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (loc_nonzero _)),
    vpow i x f.dn,vpow i x (loc_nonzero _)] at n
  clear * - n
  omega
 exact clear73 g o d r z b p wn (vnn i x (D.gj 2)) (vnn i x f.C0.derivative) tv tx s (f.vz i x) (f.vb i x)
   (f.dc60 i x nz) ordinary triple pn pv
theorem Vlo73 [CharP F 2] [IsAlgClosed F] (i:K →+* F) (nz:f.C0.derivative≠0) (vn:f.V≠0):
  f.q1.natDegree+D.n3≤f.V.natDegree+2*(loc (off S)).natDegree:=by
 let s:=(f.q1.map i).roots.toFinset ∪ ((loc (Frame.triple49 D)).map i).roots.toFinset
 have h:=Finset.sum_le_sum (s:=s) (fun x _=> f.vlocal73 i x nz vn)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h
 rw[vFull i f.q1 s Finset.subset_union_left,
   vFull i (loc (Frame.triple49 D)) s Finset.subset_union_right,Frame.triple_degree49] at h
 have p:=vSum i f.V s
 have z:=vSum i f.E s
 have o:=vSum i (loc (off S)) s
 omega
private theorem V_arith73 {t l v d u T e c z b g q r R k p y h dc:ℕ}
  (cap:Caps t l v (2*d:ℕ) u T e)
  (cd:c+2*d+2*u+T+5≤2*t+2*l)
  (zd:2*z+2097158≤2*t+3*(2*d+T)+4*l+2*u)
  (qq:q+l=1048576+g) (qr:q=d+r) (rd:R≤2*d+1048575+T)
  (kk:k≤ g+t+l)
  (rr:y≤3145725+t) (hh:h+l+u=2097152)
  (za:d+2*h+u+z≤ max (y+4*d) (q+2*R))
  (der:dc≤c) (cdag:6*d+2*l+4*u+dc≤ q+l+(d+l+u+z))
  (bb:u+2*b≤ max (r+z) (4*d+3*u+c))
  (vp:p≤ max (d+c+k) (t+l+b+dc)):p+2*u+1048581≤r+3*t+4*l:=by
 rcases cap with ⟨t0,l0,v0,D0,u0,T0,hg,sh,sr,rw⟩
 rcases le_max_iff.mp vp with a|a
 ·have hq:=qq
  zify at cd zd hq qr kk a ⊢
  push_cast at D0 sr rw
  linarith only[l0,T0,hg,cd,zd,qr,kk,hq,a]
 rcases le_max_iff.mp za with az|az<;>rcases le_max_iff.mp bb with ab|ab
 all_goals
  zify at cd zd qr rr rd hh der cdag a az ab ⊢
  push_cast at D0 sr rw
  linarith only[l0,T0,hg,cd,zd,qr,rr,rd,der,cdag,hh,a,az,ab]
theorem Vcost73 (nz:f.C0.derivative≠0):
  f.V.natDegree+2*(loc (off S)).natDegree+1048581≤f.q1.natDegree+3*cost D+4*(loc (low D)).natDegree:=by
 have qq:f.Q.natDegree=f.q.natDegree+(loc (low D)).natDegree:=by
  rw[Q,natDegree_mul f.qn (loc_nonzero _)]
 have qr:f.q.natDegree=f.Δ.natDegree+f.q1.natDegree:=by rw[f.qd,natDegree_mul f.dn f.q1n]
 have dd:(delta S).natDegree=2*f.Δ.natDegree:=by rw[←f.dd,natDegree_pow]
 have h:(loc (highPlaneSites S)).natDegree+(loc (low D)).natDegree+
   (loc (off S)).natDegree=2097152:=by rw[loc_deg,loc_deg,loc_deg];have:=loc_sum S;omega
 have rd:f.r.natDegree≤3145725+cost D:=by
  have r:=prodD47 (D.gj 1) (D.gj 0)
  rw[←f.r2,natDegree_pow] at r
  have a:=(degABC D).2
  norm_num[wY] at a
  omega
 have z:=f.za_deg
 have b:=f.degB
 have ca:=f.cap
 have dc:=f.cd
 have dz:=f.zd
 have v:=f.Cdagger53 nz
 have y:f.Y.natDegree=f.Δ.natDegree+(loc (low D)).natDegree+(loc (off S)).natDegree+f.Z0.natDegree:=by
  rw[«Y»,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _)) f.zn,
   natDegree_mul (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _),natDegree_mul f.dn (loc_nonzero _)]
 rw[dd] at z b ca dc dz v
 rw[qq] at v
 have r:S.R.natDegree≤2*f.Δ.natDegree+1048575+over47 S:=by
  unfold over47;rw[dd];norm_num[wY];clear * - f;omega
 rw[y,show 3*(2*f.Δ.natDegree)=6*f.Δ.natDegree by ring] at v
 rw[show 2*(2*f.Δ.natDegree)=4*f.Δ.natDegree by ring] at z b
 exact V_arith73 ca dc dz (qq.symm.trans (f.deg_Q f.gn)) qr r f.degK0 rd h z ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) v b f.degV
theorem Vlimit73 (nz:f.C0.derivative≠0) (vn:f.V≠0):
 1048581+D.n3≤3*cost D+4*(loc (low D)).natDegree:=by
 have h:=f.Vlo73 (algebraMap K (AlgebraicClosure K)) nz vn
 have g:=f.Vcost73 nz
 omega
theorem Vwindow73 (nz:f.C0.derivative≠0) (vn:f.V≠0)
 (wide:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)≤315435000+1186*D.n3):
 39618≤D.n3 ∧ D.n3≤41096 ∧ (loc (low D)).natDegree≤4631 ∧
 356558≤cost D ∧ cost D≤364175 ∧ f.E.natDegree≤3*D.n3+3005 ∧
 3*cost D+4*(loc (low D)).natDegree≤1051430+D.n3:=by
 have g:=f.Vlimit73 nz vn
 have c:=f.cap
 have sy:=c.syz
 have hi:=c.high
 have raw:=c.raw
 clear * - g sy hi raw wide
 omega
open B6407HighThreeProfile
private theorem spatial_shift_coeff73 {F:Type*} [Field F] (f:BiPoly F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(shiftBi x y f).coeff j:=by
 let j₀:=compRingHom (C x+X)
 have inside:(X+C (C y):BiPoly F).map j₀=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map j₀=shiftBi x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:BiPoly F=> p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem shifted_f0_coefficients (D:KerD45Data) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y ∧
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j:=by
  have e:=spatial_shift_coeff73 D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.shiftBi_f0_eq,Fin.sum_univ_three]
 constructor <;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
  norm_num[gj_derivative,KerD45Data.A0sh,KerD45Data.Bsh,add_comp,mul_comp,C_comp]<;>ring
private theorem strictTriple73 [CharP F 2] (hit:0<v4 i x (loc (Frame.triple49 D)))
 (te:v4 i x f.E=3): v4 i x f.Δ=0:=by
 obtain ⟨oo,_,db,qq⟩:=f.triple_slot67 i x hit te
 have z0:=vnn i x f.Δ
 by_contra nd
 obtain ⟨nr,lr⟩:=dR_mul i x S (by rw[f.vΔ];omega)
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 have jk:3≤D.k j:=(Finset.mem_filter.mp hj).2
 let y:=C (D.y j)
 let A:=(taylor y D.f0).coeff 2
 let B:=(taylor y D.f0).coeff 4
 have shifted:f.q1^2*S.R=D.gj 2*A+D.gj 1*B+f.q^2*y:=by
  have sy (n:Fin 3): (D.gj n).derivative*S.R+D.gj n*S.R.derivative=
      delta S*(D.Pj n).comp (X^2):=by rw[←derivative_mul];exact syzygy_derivative S n
  have e:f.q1^2*S.R=D.gj 2*(D.Pj 1).comp (X^2)+D.gj 1*(D.Pj 2).comp (X^2):=by
   apply mul_left_cancel₀ (delta_nonzero S)
   rw[←mul_assoc,←f.dd,←mul_pow,←f.qd,f.q2,derivative_mul,f.dd]
   linear_combination (D.gj 1)*(sy 2)+(D.gj 2)*(sy 1)-
     D.gj 2*D.gj 1*S.R.derivative*CharTwo.two_eq_zero (R:=K[X])
  unfold A B y
  rw[e,(shifted_f0_coefficients D (D.y j)).1,(shifted_f0_coefficients D (D.y j)).2,
   f.q2,derivative_mul]
  linear_combination -(D.gj 2*(D.gj 1).derivative+D.gj 1*(D.gj 2).derivative)*C (D.y j)*CharTwo.two_eq_zero (R:=K[X])
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨_,_,b,a⟩:=Frame.shiftCore52 (S:=S) i x bn j hx jk
 let l:=X-C (BinaryIRSProfile.domain j)
 have ln:l≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x l:=by
  apply (vroot i x ln).mpr
  rw[hx,veval];simp[l]
 have div (n:ℕ) (g:K[X]) (d:l^n∣g):At4 i x g (n:ℤ):=by
  intro gn
  have:=vdvd i x gn d
  rw[vpow i x ln] at this
  exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 have aa:=div 4 A ((pow_dvd_pow _ (by omega:4≤2*D.k j-2)).trans
  (native_even_ordinate_contact (D:=D) j 2 (.inr (.inl rfl))))
 have bb:=div 2 B ((pow_dvd_pow _ (by omega:2≤2*D.k j-4)).trans
  (native_even_ordinate_contact (D:=D) j 4 (.inr (.inr rfl))))
 have val:At4 i x (f.q1^2*S.R) 4:=by
  rw[shifted]
  have l1:At4 i x (D.gj 2*A) 4:=((a4 i x _).mul aa).weaken (by omega)
  have l2:At4 i x (D.gj 1*B) 4:=((a4 i x _).mul bb).weaken (by omega)
  have l3:At4 i x (f.q^2*y) 4:=by
   rw[f.qd]
   exact ((((a4 i x _).mul (a4 i x _)).pow 2).mul (a40 i x _)).weaken (by omega)
  exact (l1.add l2).add l3
 have lowerQ:=val (mul_ne_zero (pow_ne_zero 2 f.q1n) nr)
 rw[vmul i x (pow_ne_zero _ f.q1n) nr,vpow i x f.q1n] at lowerQ
 have bound:v4 i x (loc (highPlaneSites S))≤1:=by
  have:=vnode i x
  have:=vsplit i x S
  have:=vnn i x (loc (low D))
  omega
 have vz0:=f.vz i x
 have vb0:=f.vb i x
 clear * - vz0 vb0 lowerQ lr oo db nd z0 bound
 omega
theorem vgain73 [CharP F 2] (nz:f.C0.derivative≠0) (vn:f.V≠0):
  v4 i x f.q1+5*v4 i x (loc (Frame.triple49 D))≤v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E:=by
 have g:=vnn i x (loc (highPlaneSites S))
 have o:=vnn i x (loc (off S))
 have r:=vnn i x f.q1
 have b:=vnn i x f.B
 have z:=vnn i x f.Z0
 have p:=vnn i x f.V
 have d:=vnn i x f.Δ
 have s:v4 i x (loc (highPlaneSites S))+v4 i x (loc (off S))≤1:=by
  have:=vsplit i x S
  have:=vnode i x
  have:=vnn i x (loc (low D))
  omega
 let tr:=v4 i x (loc (Frame.triple49 D))
 have base:=f.vlocal73 i x nz vn
 by_cases hit:0<tr
 case neg=>
  have ee:=vnn i x f.E
  change v4 i x f.q1+tr≤v4 i x f.V+2*v4 i x (loc (off S)) at base
  change v4 i x f.q1+5*tr≤v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E
  clear * - hit base ee
  omega
 have tee:=f.tE60 i x hit
 have one:tr=1:=(Frame.vtriple49 i x hit).2
 by_cases te:v4 i x f.E=3
 case neg=>
  change v4 i x f.q1+tr≤v4 i x f.V+2*v4 i x (loc (off S)) at base
  change v4 i x f.q1+5*tr≤v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E
  clear * - one base tee te
  omega
 have dz:=f.strictTriple73 i x hit te
 obtain ⟨oo,_,_,dr⟩:=f.triple_slot67 i x hit te
 have wpay:At4 i x f.W 2:=(f.tripleExtra73 i x hit).2.2.2
 have vk:At4 i x f.K0 (v4 i x f.q1):=by
  have gn:1≤v4 i x f.g:=(f.tripleExtra73 i x hit).2.1
  rw[K0,Q,f.qd]
  exact ((a4 i x f.g).mul (((a4 i x f.Δ).mul (a4 i x f.q1)).mul (a40 i x (loc (low D))))).deriv.weaken (by clear * - gn dz;omega)
 have pv:v4 i x f.q1+min (v4 i x f.B+2) (v4 i x (loc (off S))+v4 i x f.Z0+v4 i x f.q1) ≤
   3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
  have a:=(a4 i x f.B).mul wpay
  have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul vk
  have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (loc_nonzero (off S)))) vn
  have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
    (v4 i x f.q1+min (v4 i x f.B+2) (v4 i x (loc (off S))+v4 i x f.Z0+v4 i x f.q1)):=by
   rw[f.price]
   exact (a4 i x f.q1).mul ((a.weaken (min_le_left _ _)).add (u.weaken (min_le_right _ _)))
  have n:=h v
  rw[vmul i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (loc_nonzero _))) vn,
    vmul i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (loc_nonzero _)),
    vpow i x f.dn,vpow i x (loc_nonzero _)] at n
  clear * - n
  omega
 change v4 i x f.q1+5*tr≤v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E
 clear * - one te pv oo dr dz b z
 omega
theorem Vgain73 [CharP F 2] [IsAlgClosed F] (i:K →+* F) (nz:f.C0.derivative≠0) (vn:f.V≠0):
  f.q1.natDegree+5*D.n3≤f.V.natDegree+2*(loc (off S)).natDegree+f.E.natDegree:=by
 let s:=(f.q1.map i).roots.toFinset ∪ ((loc (Frame.triple49 D)).map i).roots.toFinset
 have h:=Finset.sum_le_sum (s:=s) (fun x _=> f.vgain73 i x nz vn)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h
 rw[vFull i f.q1 s Finset.subset_union_left,
   vFull i (loc (Frame.triple49 D)) s Finset.subset_union_right,Frame.triple_degree49] at h
 have p:=vSum i f.V s
 have z:=vSum i f.E s
 have o:=vSum i (loc (off S)) s
 omega
theorem Vzero73 (nz:f.C0.derivative≠0)
 (wide:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)≤315435000+1186*D.n3):f.V=0:=by
 by_contra vn
 have win:=f.Vwindow73 nz vn wide
 have gain:=f.Vgain73 (algebraMap K (AlgebraicClosure K)) nz vn
 have upper:=f.Vcost73 nz
 omega
end
theorem Vzero (nz:f.C0.derivative≠0):f.V=0:=f.Vzero73 nz f.width63
theorem KC (nz:f.C0.derivative≠0):
  f.Δ*f.C0*f.K0=C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative:=
 (eq_neg_of_add_eq_zero_left (show _+_=0 from f.Vzero nz)).trans (CharTwo.neg_eq _)
theorem Kn (nz:f.C0.derivative≠0):f.K0≠0:=by
 intro z
 have v:=f.KC nz
 rw[z,mul_zero] at v
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero f.γn D.g2_ne_zero) (loc_nonzero _)) f.Bn) nz v.symm
theorem HK (nz:f.C0.derivative≠0):
  C f.γ*f.H=loc (off S)^2*delta S*f.K0:=by
 have eq:delta S*f.C0*f.K0=C f.γ*(D.gj 2*f.Δ*loc (low D)*f.B)*f.C0.derivative:=by
  rw[←f.dd];linear_combination f.Δ*f.KC nz
 have hd:=congrArg derivative eq
 have kd:f.K0.derivative=0:=derivative_twice_zero _
 have dd:(delta S).derivative=0:=derivative_comp_square _
 rw[derivative_mul,kd,derivative_mul,dd,derivative_mul,derivative_twice_zero,
  derivative_mul,derivative_C] at hd
 apply mul_right_cancel₀ nz
 unfold H
 linear_combination -loc (off S)^2*hd
theorem BW (nz:f.C0.derivative≠0):f.B*f.W=loc (off S)*f.Z0*f.K0:=by
 have v:=f.price
 rw[f.Vzero nz,mul_zero] at v
 exact (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp v.symm).resolve_left f.q1n)).trans (CharTwo.neg_eq _)
theorem WZ (nz:f.C0.derivative≠0):
  f.Δ*f.C0*f.W=C f.γ*D.gj 2*loc (low D)*loc (off S)*f.Z0*f.C0.derivative:=by
 apply mul_right_cancel₀ (f.Kn nz)
 linear_combination f.W*f.KC nz+C f.γ*D.gj 2*loc (low D)*f.C0.derivative*f.BW nz
end Twin
section
theorem twin47 (cross73:ShortCross64 D) (S:KerD45Syzygy D) (p q r κ:K[X])
  (p0:S.P0≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (mid:D.gj 1≠0) (qn:q≠0)
  (sh:1000*cost D+1278*(D.n0+D.n1)≤315050000+1210*D.n3)
  (wrBound:1000*cost D+1275*(D.n0+D.n1)≤315140000+1200*D.n3)
  (sh63:1000*cost D+1266*(D.n0+D.n1)≤315435000+1186*D.n3)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0)
  (ne:OpSite S κ≠0):Nonempty (Twin S):=by
 obtain ⟨md,mn,_⟩:=locator_structure
 obtain ⟨E,en,oe,eh⟩:=get_residual S κ mh ne
 obtain ⟨cap,slack⟩:=residual_caps S κ E kd en oe eh sh
 obtain ⟨Δ,de⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_comp_square S.p)
 have dd:Δ^2=delta S:=de.symm
 have dn:Δ≠0:=by intro z;apply delta_nonzero S;rw[←dd,z,zero_pow (by decide:2≠0)]
 obtain ⟨q1,qd⟩:=delta_qq S q Δ dd q2
 obtain ⟨C0,cn,ck,cd⟩:=split_Q47 S p q r p2 q2 r2
 obtain ⟨Z0,zn,za,zd⟩:=split_A47 S q r Δ p0 dd q2 r2
 obtain ⟨B,by0,bz⟩:=split_B47 _ _ _ _ _ _ _ _ _ _ _ dn (loc_nonzero _) dd qd ck za
 obtain ⟨m,mm⟩:=middle_m D
 have m0:m≠0:=by intro z;rw[z,mul_zero] at mm;exact mul_ne_zero mid (pow_ne_zero _ (loc_nonzero _)) mm
 obtain ⟨g,gg,qq⟩:=middle_g47 Ndom _ _ q m _ _ md mm q2
 let μ:=Ndom.coeff 1
 obtain ⟨γ0,γe⟩:=(derivative_eq_zero_iff_sq (C μ)).mp derivative_C
 let γ:=γ0.eval 0
 have mg:γ^2=μ:=by rw[show γ=γ0.eval 0 from rfl,←eval_pow,←γe,eval_C]
 have ff:=polyFt _ _ _ (delta S) S.R p q r p2 q2 r2
 rw[by0,za] at ff
 obtain ⟨J,jq,js,jd,hj⟩:=twin_flat47 κ Ndom (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R q (q*loc (low D)) q1 E (loc (highPlaneSites S)) (loc (off S)) (loc (low D)) B g m Δ C0 Z0 μ γ
  mn md mh mg dd (delta_nonzero S) (loc_nonzero _) (mul_ne_zero qn (loc_nonzero _))
  (loc_split S) mm rfl qd qq bz ff oe
 exact ⟨⟨cross73,μ,γ,κ,E,B,p,q,r,m,g,J,Δ,q1,C0,Z0,mn,mg,md,mh,kd,en,oe,q2,p2,r2,
  p0,qn,m0,mm,gg,qq,dd,dn,qd,cn,ck,cd,zn,za,zd,by0,bz,jq,js,jd,hj,cap,slack,by rw[loc_deg,low_card];exact_mod_cast sh63,by rw[loc_deg,low_card];exact_mod_cast wrBound⟩⟩
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
section
noncomputable def ph (S:KerD45Syzygy D):=
  polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
theorem ph_at (S:KerD45Syzygy D) (j:I) (h:2≤ D.k j):
  (ph S).eval (BinaryIRSProfile.domain j) =
    (D.gj 2).eval (BinaryIRSProfile.domain j)*(S.U_eval j)^4:=by
 let z:=BinaryIRSProfile.domain j
 have b:(D.gj 1).eval z=0:=by
  apply dvd_iff_isRoot.mp
  rw[←pow_one (X-C z)]
  exact (pow_dvd_pow _ (by omega:1≤2*D.k j-3)).trans
   (B6407HighThreeProfile.native_middle_contact (D:=D) j)
 have f:(D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0).eval z=0:=by
  apply dvd_iff_isRoot.mp
  rw[←pow_one (X-C z)]
  exact (pow_dvd_pow _ (by omega:1≤2*D.k j-1)).trans (recv47 D j)
 simp only[eval_add,eval_mul,eval_pow,eval_C,b,zero_mul,add_zero] at f
 have c:=(eq_neg_of_add_eq_zero_right f).trans (CharTwo.neg_eq _)
 have ue:S.U_eval j=(delta S).eval z*D.y j+S.R.eval z:=by
  rw[U_eval,delta,eval_comp,eval_pow,eval_X]
 apply Eq.trans _ (congrArg (fun y:K=> (D.gj 2).eval z*y^4) ue.symm)
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow]
 unfold ph polyF
 change _=(D.gj 2).eval z*_
 simp only[eval_add,eval_mul,eval_pow,←show z=BinaryIRSProfile.domain j from rfl,
  c,b,zero_mul,add_zero,show (2:ℕ)^2=4 from rfl]
 ring
theorem vout (S:KerD45Syzygy D) (u:0< v4 i x (loc (off S))) (a:v4 i x (D.gj 2)=0):
  v4 i x (ph S)=0:=by
 obtain ⟨j,eq,k,no⟩:=voffroot i x S u
 have hz:((D.gj 2).map i).eval x≠0:=by
  intro z;have:=(vroot i x D.g2_ne_zero).mpr z;omega
 apply vunit
 rw[eq,veval] at hz ⊢
 rw[ph_at S j k,map_mul,map_pow]
 exact mul_ne_zero hz (pow_ne_zero _ ((_root_.map_ne_zero i).mpr no))
theorem vpole (S:KerD45Syzygy D) (fn:ph S≠0) (d:0< v4 i x (delta S))
  (le:v4 i x (D.gj 2)<2*(v4 i x (delta S)-v4 i x S.R)):
  v4 i x (ph S)=v4 i x (D.gj 2)+4*v4 i x S.R:=by
 let w:=v4 i x (D.gj 2)+4*v4 i x S.R
 have r:=(dR_mul i x S d).1
 let B:=D.gj 1*delta S^2*S.R^2+D.gj 0*delta S^4
 have av:v4 i x (D.gj 2*S.R^4)=w:=by
  rw[vmul i x D.g2_ne_zero (pow_ne_zero _ r),vpow i x r]
  unfold w;omega
 have bv:At4 i x B (w+1):=by
  have d4:=a4 i x (delta S)
  have r4:=a4 i x S.R
  have a4n:=vnn i x (D.gj 2)
  unfold w
  exact ((((a40 i x _).mul (d4.pow 2)).mul (r4.pow 2)).weaken (by omega)).add
    (((a40 i x _).mul (d4.pow 4)).weaken (by omega))
 have eq:ph S=D.gj 2*S.R^4+B:=add_assoc _ _ _
 by_cases z:B=0
 ·rw[eq,z,add_zero];exact av
 have b:=bv z
 have t:=(vtri i x fn (mul_ne_zero D.g2_ne_zero (pow_ne_zero 4 r)) z eq).2 (by omega)
 exact t.trans ((min_eq_left (by omega)).trans av)
theorem vparity (S:KerD45Syzygy D) (d:0< v4 i x (delta S)):
  v4 i x (D.gj 2)+v4 i x S.R≠1:=by
 have rn:=(dR_mul i x S d).1
 have n:=mul_ne_zero D.g2_ne_zero rn
 intro one
 rw[←vmul i x D.g2_ne_zero rn] at one
 have g:=(vroot i x n).mp (by omega)
 have dg:((D.gj 2*S.R).derivative.map i).eval x=0:=by
  have z:=(vroot i x (delta_nonzero S)).mp d
  unfold delta at z
  rw[syzygy_derivative S 2,Polynomial.map_mul,eval_mul,z,zero_mul]
 have:=(vtwo i x n).mpr ⟨g,dg⟩
 omega
end
section
noncomputable def tags47 (D:KerD45Data):=Finset.univ.filter
  (fun j=> 2≤ D.k j∧(D.gj 2).eval (BinaryIRSProfile.domain j)=0)
noncomputable def marked47 (D:KerD45Data):=
  (tags47 D).image (fun j=> i (BinaryIRSProfile.domain j))
theorem marked_site (n:v4 i x Ndom=1) (l:v4 i x (loc (low D))=0)
  (a:1≤ v4 i x (D.gj 2)):x∈marked47 i D:=by
 obtain ⟨j,_,eq⟩:=vloc i x (A:=Finset.univ) (by rw[←v_univ47];omega)
 apply Finset.mem_image.mpr
 refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,eq.symm⟩
 ·by_contra! h
  have d:=loc_factor j (low D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have z:(loc (low D)).eval (BinaryIRSProfile.domain j)=0:=dvd_iff_isRoot.mp d
  have v:=(vroot i x (loc_nonzero (low D))).mpr (by rw[eq,veval,z,map_zero])
  omega
 ·have z:=(vroot i x D.g2_ne_zero).mp (by omega)
  rw[eq,veval] at z
  exact i.injective (z.trans (map_zero i).symm)
namespace Frame
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
variable [CharP F 2]
set_option maxHeartbeats 1950000
/-- The shift bound uses only the differential equation. It applies both to
    a panel and to a twin before the exceptional derivative is eliminated. -/
theorem op_shift64 {κ E:K[X]} (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
   (oe:OpSite S κ=loc (highPlaneSites S)^4*E) (y:K):
  op (D.gj 2) κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (highPlaneSites S)^4*E:=by
 obtain ⟨Δ,hd⟩:=(derivative_eq_zero_iff_sq _).mp
  (show (delta S).derivative=0 from derivative_comp_square _)
 have dd:Δ^2=delta S:=hd.symm
 rw[←oe]
 unfold OpSite
 change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*Ndom) by
      rw[add_pow_char _ _ 2,←dd]
      linear_combination Ndom*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_aM _ _ _ mh,mul_zero,add_zero]
theorem v_bound64 {κ E:K[X]} (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
   (oe:OpSite S κ=loc (highPlaneSites S)^4*E) (en:E≠0) (bn:D.gj 1≠0)
   (h:0< v4 i x (loc (triple49 D))):
  1≤ v4 i x (D.gj 2)∧3≤ v4 i x (D.gj 1) ∧
  2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (highPlaneSites S)))
   (5+2*v4 i x (delta S))≤4*v4 i x (loc (highPlaneSites S))+v4 i x E:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h
 obtain ⟨r,c,b,a⟩:=shiftCore52 (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 refine ⟨a,b,?_⟩
 let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) κ J=loc (highPlaneSites S)^4*E:=op_shift64 mh oe (D.y j)
 have hn:op (D.gj 2) κ J ≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) en
 have jn:J≠0:=by intro z;simp[z,op] at hn
 have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
 have c2:=c.mul ((a4 i x (delta S)).pow 2)
 have jv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
 have ov:=vop i x (D.gj 2) κ J hn
 rw[he,vmul i x (pow_ne_zero _ (loc_nonzero _)) en,vpow i x (loc_nonzero _)] at ov
 have:=vtriple49 i x h
 unfold J at ov
 norm_num at jv ov
 omega
include p in
theorem extra52 (A B:K[X]) (an:A≠0) (bn:B≠0)
  (eq:C f.μ*D.gj 2*f.E=A^4+Ndom*B^4)
  (ht:0<v4 i x (loc (triple49 D))):
  v4 i x (loc (triple49 D))=1∧1≤v4 i x B∧3+v4 i x (loc (off S))≤v4 i x f.E ∧
   v4 i x Ndom=1∧1≤v4 i x (D.gj 2):=by
 obtain ⟨av,bv,ov⟩:=v_bound64 i x f.mh f.oe f.en
  (left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by rw[p.mm];exact mul_ne_zero ndomN p.mn)) ht
 obtain ⟨vn,vt⟩:=vtriple49 i x ht
 have l:=vnn i x (loc (low D))
 have o:=vnn i x (loc (off S))
 have g:=vnn i x (loc (highPlaneSites S))
 have hs:=vsplit i x S
 have d:=vnn i x (delta S)
 have ta:=vtri i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en)
  (pow_ne_zero 4 an) (mul_ne_zero ndomN (pow_ne_zero 4 bn)) eq
 rw[vpow i x an,vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
   vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst,vmul i x ndomN (pow_ne_zero _ bn),vpow i x bn] at ta
 norm_num at ta
 omega
end Frame
namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
include p
theorem ph_nz:ph S≠0:=by
 have t:=mul_ne_zero (mul_ne_zero (mul_ne_zero ndomN p.mn) (pow_ne_zero 4 (delta_nonzero S))) (pow_ne_zero 2 f.pn)
 rw[←p.ff] at t
 exact right_ne_zero_of_mul t
theorem vPhi (rel:f.Q^2*f.E=p.m*f.H^2) (hn:f.H≠0):
  2*v4 i x f.H=v4 i x f.E+3*v4 i x Ndom+2*(v4 i x f.B-v4 i x (loc (low D)))-
   (v4 i x (ph S)-4*v4 i x (delta S)):=by
 have a:=congrArg (v4 i x) rel
 rw[vmul i x (pow_ne_zero _ p.nQ) f.en,vmul i x p.mn (pow_ne_zero _ hn),
   vpow i x p.nQ,vpow i x hn] at a
 have b:=congrArg (v4 i x) (show f.Q^2*ph S=_ from p.ff)
 rw[vmul i x (pow_ne_zero _ p.nQ) p.ph_nz,vpow i x p.nQ,
   vmul i x (mul_ne_zero (mul_ne_zero ndomN p.mn) (pow_ne_zero _ (delta_nonzero _))) (pow_ne_zero _ f.pn),
   vmul i x (mul_ne_zero ndomN p.mn) (pow_ne_zero _ (delta_nonzero _)),
   vmul i x ndomN p.mn,vpow i x (delta_nonzero _),vpow i x f.pn] at b
 have c:=congrArg (v4 i x) f.pe
 rw[vmul i x (mul_ne_zero (loc_nonzero _) (loc_nonzero _)) f.bn,vmul i x (loc_nonzero _) (loc_nonzero _)] at c
 have d:=vsplit i x S
 omega
end Panel
namespace Frame
variable {S:KerD45Syzygy D} (f:Frame S)
theorem vdiff (hn:f.H≠0):
  v4 i x (delta S)+2*(v4 i x (loc (off S))+v4 i x (loc (low D)))+
  v4 i x (D.gj 2)+(v4 i x f.B-v4 i x (loc (low D)))-1≤v4 i x f.H:=by
 have a:=(a4 i x (delta S)).mul ((a4 i x (loc (off S))).pow 2)
 have b:=((a4 i x (D.gj 2)).mul (a4 i x (loc (low D)))).mul (a4 i x f.B)
 have h:=(a.mul b.deriv) hn
 change _≤v4 i x f.H at h
 omega
theorem vh:
  v4 i x (delta S)+2*v4 i x (loc (off S))-2*v4 i x (loc (low D)) ≤
   2*(v4 i x f.B-v4 i x (loc (low D))):=by
 have h:=vdvd i x (pow_ne_zero _ f.bn) f.bd
 rw[vmul i x (delta_nonzero _) (pow_ne_zero _ (loc_nonzero _)),
  vpow i x (loc_nonzero _),vpow i x f.bn] at h
 omega
end Frame
end
namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
include p
theorem onSites [CharP F 2] (A B:K[X]) (h:f.H=A^2)
  (hn:f.H≠0) (rel:f.Q^2*f.E=p.m*f.H^2):
  ∃ b r y:ℤ,Site (v4 i x (delta S)) b (v4 i x f.E) (v4 i x Ndom)
   (v4 i x (loc (low D))) (v4 i x (loc (off S))) (v4 i x (D.gj 2)) r
   (v4 i x A) (v4 i x B) y (if x∈marked47 i D then 1 else 0):=by
 have a:A≠0:=by intro z;simp[h,z] at hn
 have ah:=congrArg (v4 i x) h
 rw[vpow i x a] at ah
 refine ⟨v4 i x f.B-v4 i x (loc (low D)),v4 i x S.R,v4 i x (ph S)-4*v4 i x (delta S),
  vnn i x _,veven i x S,f.vh i x,vnn i x _,⟨vnn i x _,vnode i x⟩,
  vnn i x _,vnn i x _,?_,vnn i x _,vnn i x _,vnn i x _,vnn i x _,?_,?_,
  fun d=> (dR_mul i x S d).2,dR_off i x S,?_,?_,?_,?_,f.ve_bound i x,?_,?_⟩
 ·rw[vsplit i x S]
  exact le_add_of_nonneg_right (vnn i x _)
 ·have:=f.vdiff i x hn;omega
 ·have:=p.vPhi i x rel hn;omega
 ·intro d l
  have:=vpole i x S p.ph_nz d l
  omega
 ·intro u d a
  have:=vout i x S (by omega) a
  omega
 ·intro d r
  have:=vparity i x S d
  have h:=vnn i x (D.gj 2)
  omega
 ·intro d r
  have:=vparity i x S d
  omega
 ·split<;>omega
 ·intro n l a
  rw[if_pos (marked_site i x n l a)]
/-- If the excess degree is large, compare both products with the
    polynomial on the syzygy. Its first term has strictly largest degree.
    Otherwise the smaller actual degree of the leading coefficient
    already saves two more copies of the excess in the old estimate. -/
theorem paid_excess65 (hn:f.H≠0) (rel:f.Q^2*f.E=p.m*f.H^2) :
    2*f.H.natDegree+3*over47 S≤2*(delta S).natDegree+
    4*((loc (low D)).natDegree+(loc (off S)).natDegree)+4*cost D:=by
 by_cases large:cost D<(D.gj 2).natDegree+2*over47 S
 ·have t:=(degABC D).1
  have dr:S.R.natDegree=(delta S).natDegree+wY+over47 S:=by unfold over47 at *;omega
  have dg:=polyF_deg _ _ _ _ _ (cost D) (over47 S) D.g2_ne_zero (degABC D).2.1 (degABC D).2.2 dr large
  let Fp:=polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
  have fn:Fp≠0:=by
   intro h;change Fp.natDegree=_ at dg
   rw[h,natDegree_zero] at dg;norm_num[wY] at dr;omega
  have ff:f.H^2*Fp=Ndom*f.E*(delta S)^4*f.P^2:=by
   apply mul_left_cancel₀ p.mn
   unfold Fp
   linear_combination f.E*p.ff-polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R*rel
  have eq:=congrArg natDegree ff
  rw[natDegree_mul (pow_ne_zero _ hn) fn,natDegree_pow,
    natDegree_mul (mul_ne_zero (mul_ne_zero ndomN f.en) (pow_ne_zero _ (delta_nonzero S))) (pow_ne_zero _ f.pn),
    natDegree_mul (mul_ne_zero ndomN f.en) (pow_ne_zero _ (delta_nonzero S)),
    natDegree_mul ndomN f.en,locator_degree,natDegree_pow,natDegree_pow] at eq
  have ub:=f.Pbd
  have ee:=f.slack
  change Fp.natDegree=_ at dg
  norm_num[wY] at dr
  clear * - t dr dg eq ub ee
  omega
 ·have h:=prodD47 (D.gj 2*loc (low D)) f.B
  have l:=natDegree_mul_le (p:=D.gj 2) (q:=loc (low D))
  have b:=f.bh
  have hb:=natDegree_mul_le (p:=delta S*loc (off S)^2) (q:=(D.gj 2*loc (low D)*f.B).derivative)
  rw[natDegree_mul (delta_nonzero _) (pow_ne_zero 2 (loc_nonzero _)),natDegree_pow] at hb
  unfold Frame.H flatH
  omega
theorem noPanel [CharP F 2] [IsAlgClosed F] (i:K →+* F) (wrBound:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)≤315140000+1200*(D.n3:ℤ)) (small:(952198*cost D+1268503*(D.n0+D.n1)+86192*(tags47 D).card≤310356000000+1095192*D.n3 ∧
    925547*cost D+1208279*(D.n0+D.n1)+33295*(tags47 D).card≤292812000000+1140998*D.n3 ∧
    945612*cost D+1241240*(D.n0+D.n1)+71620*(tags47 D).card≤305279000000+1097186*D.n3)):
  False:=by
 obtain ⟨hn,jn,rel⟩:=p.wr_consequence (p.wr_zero i wrBound)
 obtain ⟨A,h⟩:=(derivative_eq_zero_iff_sq _).mp f.hflat
 obtain ⟨B,j⟩:=(derivative_eq_zero_iff_sq _).mp p.jd
 have an:A≠0:=by intro z;simp[h,z] at hn
 have bn:B≠0:=by intro z;simp[j,z] at jn
 have id:=p.hj
 rw[h,j,←pow_mul,←pow_mul] at id
 have pell:=congrArg (Polynomial.map i) id
 simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_add] at pell
 refine route73 i ((delta S).map i) ((loc (low D)).map i) ((loc (off S)).map i) (f.E.map i)
  ((D.gj 2).map i) (A.map i) (B.map i) (i f.μ) (marked47 i D)
  (mapN i an) (mapN i bn) (mapN i D.g2_ne_zero) (mapN i f.en) ((_root_.map_ne_zero i).mpr f.mn)
  pell (t:=cost D) (v:=D.n3) (T:=over47 S) ?_ ?_ ?_ ?_ ?_
  ((loc (Frame.triple49 D)).map i) (by rw[mapD47,Frame.triple_degree49])
  (fun x ht=> Frame.extra52 i x p A B an bn id ht)
  (fun z=> p.onSites i z A B h hn rel)
 ·simp only[mapD47];exact f.cap
 ·rw[mapD47];exact p.boundT
 ·rw[mapD47];exact Int.ofNat_le.mpr (degABC D).1
 ·simp only[mapD47]
  have d:=p.paid_excess65 hn rel
  rw[h,natDegree_pow] at d
  omega
 ·have less:(marked47 i D).card≤(tags47 D).card:=Finset.card_image_le
  rw[mapD47,loc_deg,low_card]
  unfold Jet73.Band
  omega
end Panel
end
namespace Twin
section
section
variable {S:KerD45Syzygy D} (f:Twin S) {F:Type*} [Field F] (i:K →+* F) (x:F)
include f
theorem ve_bound [CharP F 2]:
  2*v4 i x (D.gj 2)-2+v4 i x Ndom-4*(v4 i x Ndom-v4 i x (loc (off S))-v4 i x (loc (low D))) ≤
   v4 i x f.E:=by
 have eq:=f.oe
 have nz:=mul_ne_zero (pow_ne_zero 4 (loc_nonzero (highPlaneSites S))) f.en
 let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have vn:At4 i x J (v4 i x Ndom):=by
  intro n
  exact vdvd i x n (dvd_mul_right _ _)
 have e:At4 i x (OpSite S f.κ) (2*v4 i x (D.gj 2)-2+v4 i x Ndom):=by
  intro n
  have jn:J≠0:=by
   change op (D.gj 2) f.κ J ≠0 at n
   intro z;simp[z,op] at n
  exact (add_le_add_right (vn jn) _).trans (vop i x (D.gj 2) f.κ J n)
 rw[eq] at e
 have b:=e nz
 rw[vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at b
 have locs:=vsplit i x S
 omega
end
end
end Twin
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthTwinEndLoc47
