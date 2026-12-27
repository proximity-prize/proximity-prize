import ProximityPrize.SubmissionBinaryLower.AffineRank71
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row9_72378
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
open B6444Field Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
variable (q:F[X]) (dq:q.natDegree≤2) (v:I → F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private theorem solved0: v (Sum.inl 0)=v (Sum.inr 0)*η (elt 1074522060908590840) + v (Sum.inr 1)*η (elt 387041488522666014) + v (Sum.inr 2)*η (elt 5045339243370053203):=by
 have h:=base η q dq v hz d0 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const0_0,const0_1,const0_2,const0_3,const0_4,const0_5,const0_6,const0_7] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem solved1: v (Sum.inl 1)=v (Sum.inr 0)*η (elt 9171667138452022502) + v (Sum.inr 1)*η (elt 8337153309588274670) + v (Sum.inr 2)*η (elt 8339226412449236583):=by
 have h:=base η q dq v hz d1 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const1_0,const1_1,const1_2,const1_3,const1_4,const1_5,const1_6,const1_7] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem solved2: v (Sum.inl 2)=v (Sum.inr 0)*η (elt 7881991909562764362) + v (Sum.inr 1)*η (elt 622622259724323154) + v (Sum.inr 2)*η (elt 12458551827283060433):=by
 have h:=base η q dq v hz d2 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const2_0,const2_1,const2_2,const2_3,const2_4,const2_5,const2_6,const2_7] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem solved3: v (Sum.inl 3)=v (Sum.inr 0)*η (elt 17853402738240792278) + v (Sum.inr 1)*η (elt 7174997710184244808) + v (Sum.inr 2)*η (elt 2434451355739278868):=by
 have h:=base η q dq v hz d3 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const3_0,const3_1,const3_2,const3_3,const3_4,const3_5,const3_6,const3_7] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem solved4: v (Sum.inl 4)=v (Sum.inr 0)*η (elt 12691879768217242245) + v (Sum.inr 1)*η (elt 15050033436942468185) + v (Sum.inr 2)*η (elt 2548378003630840658):=by
 have h:=base η q dq v hz d4 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const4_0,const4_1,const4_2,const4_3,const4_4,const4_5,const4_6,const4_7] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem check0: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row0:=by
 have h:=late η q dq v hz d5 rfl 0
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const5_0,const5_1,const5_2,const5_3,const5_4,const5_5,const5_6,const5_7] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[solved0 η q dq v hz] at h
 simp only[cond,row0,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check1: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row1:=by
 have h:=late η q dq v hz d6 rfl 1
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const6_0,const6_1,const6_2,const6_3,const6_4,const6_5,const6_6,const6_7] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=(q.coeff 2^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[solved0 η q dq v hz,solved1 η q dq v hz] at h
 simp only[cond,row1,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check2: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row2:=by
 have h:=late η q dq v hz d7 rfl 2
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const7_0,const7_1,const7_2,const7_3,const7_4,const7_5,const7_6,const7_7] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=(q.coeff 2^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[solved1 η q dq v hz,solved2 η q dq v hz] at h
 simp only[cond,row2,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check3: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row3:=by
 have h:=late η q dq v hz d8 rfl 3
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const8_0,const8_1,const8_2,const8_3,const8_4,const8_5,const8_6,const8_7] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=(q.coeff 2^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[solved2 η q dq v hz,solved3 η q dq v hz] at h
 simp only[cond,row3,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check4: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row4:=by
 have h:=late η q dq v hz d9 rfl 4
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const9_0,const9_1,const9_2,const9_3,const9_4,const9_5,const9_6,const9_7] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=(q.coeff 2^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[solved3 η q dq v hz,solved4 η q dq v hz] at h
 simp only[cond,row4,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check5: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row5:=by
 have h:=late η q dq v hz d10 rfl 5
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,const10_0,const10_1,const10_2,const10_3,const10_4,const10_5,const10_6,const10_7] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=(q.coeff 2^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[solved4 η q dq v hz] at h
 simp only[cond,row5,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
theorem independent (ne:v≠0):False:=by
 have g:=onlyZero η _ _ _ _ _
  (check0 η q dq v hz)
  (check1 η q dq v hz)
  (check2 η q dq v hz)
  (check3 η q dq v hz)
  (check4 η q dq v hz)
  (check5 η q dq v hz)
 apply ne
 funext j
 obtain ⟨g0,g1,g2⟩:=g
 rcases j with j|j
 ·fin_cases j
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! solved0 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! solved1 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! solved2 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! solved3 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! solved4 η q dq v hz
 ·fin_cases j
  ·exact g0
  ·exact g1
  ·exact g2
omit dq hz in
theorem rank72x73 {S:Source F} {p:F[X]}
 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
 (e0:S.e.natDegree=0) (dp:p.natDegree≤2):Cut S 128:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 have top1:2^4*S.U.natDegree≤2^(7+7):=by omega
 have top2:2^2*S.J.natDegree≤2^(7+7):=by omega
 change Frame S (2^9) 4096 _ _ _ at f
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η low7+q^(2^9)
 let v:=linear η high7+q
 apply sparse_cut S (orbit 4 2 u v) 7 7
 ·rintro (i|i)
  ·exact ((sparse_linear η low7).add ((sparse_small (dq.trans dp)).twist 9)).twist _
  ·exact ((sparse_linear η high7).add (sparse_small (dq.trans dp))).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ 4 by omega))).trans top1
  ·change (v^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ 2 by omega))).trans top2
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·intro v ne hz
  exact independent η q (dq.trans dp) v hz ne
 ·simp
end ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
