import ProximityPrize.SubmissionBinaryLower.ConstJoint73
import ProximityPrize.SubmissionBinaryLower.MinorJoint73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (x y:F)
variable (q:F[X]) (dq:q.natDegree<=2) (v:I ->F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private theorem F9w:v (Sum.inl 0)=v (Sum.inr 0)*η (HE 1074522060908590840)+v (Sum.inr 1)*η (HE 387041488522666014)+v (Sum.inr 2)*η (HE 5045339243370053203):=by
 have h:=base η q dq v hz d0 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,JkC,JkD,JkE,JkF,JkG,JkH,JkI,JkJ] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem F9x:v (Sum.inl 1)=v (Sum.inr 0)*η (HE 9171667138452022502)+v (Sum.inr 1)*η (HE 8337153309588274670)+v (Sum.inr 2)*η (HE 8339226412449236583):=by
 have h:=base η q dq v hz d1 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,JkS,JkT,JkU,JkV,JkW,JkX,JkY,JkZ] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem GAg:v (Sum.inl 2)=v (Sum.inr 0)*η (HE 7881991909562764362)+v (Sum.inr 1)*η (HE 622622259724323154)+v (Sum.inr 2)*η (HE 12458551827283060433):=by
 have h:=base η q dq v hz d2 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,Jka,Jkb,Jkc,Jkd,Jke,Jkf,Jkg,Jkh] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem GAh:v (Sum.inl 3)=v (Sum.inr 0)*η (HE 17853402738240792278)+v (Sum.inr 1)*η (HE 7174997710184244808)+v (Sum.inr 2)*η (HE 2434451355739278868):=by
 have h:=base η q dq v hz d3 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,Jki,Jkj,Jkk,Jkl,Jkm,Jkn,Jko,Jkp] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem GAi:v (Sum.inl 4)=v (Sum.inr 0)*η (HE 12691879768217242245)+v (Sum.inr 1)*η (HE 15050033436942468185)+v (Sum.inr 2)*η (HE 2548378003630840658):=by
 have h:=base η q dq v hz d4 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,Jkq,Jkr,Jks,Jkt,Jku,Jkv,Jjx,Jjy] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem GXu:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) BFT:=by
 have h:=BN9 η q dq v hz d5 rfl 0
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,Jjz,Jj0,Jj1,Jj2,Jj3,Jj4,Jj5,Jj6] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[F9w η q dq v hz] at h
 simp only[cond,BFT,A2O,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private theorem GXv:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) Azr:=by
 have h:=BN9 η q dq v hz d6 rfl 1
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,Jk2,Jk3,Jk4,Jk5,Jk6,Jk7,Jk8,Jk9] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=(q.coeff 2^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[F9w η q dq v hz,F9x η q dq v hz] at h
 simp only[cond,Azr,A2O,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private theorem Dav:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) A6v:=by
 have h:=BN9 η q dq v hz d7 rfl 2
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,JlA,JlB,JlC,JlD,JlE,JlF,JlG,JlH] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=(q.coeff 2^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[F9x η q dq v hz,GAg η q dq v hz] at h
 simp only[cond,A6v,A2O,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private theorem GXw:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) Ayb:=by
 have h:=BN9 η q dq v hz d8 rfl 3
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,JlI,JlJ,JlK,JlL,JlM,JlN,JlO,JlP] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=(q.coeff 2^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[GAg η q dq v hz,GAh η q dq v hz] at h
 simp only[cond,Ayb,A2O,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private theorem GXx:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) A3p:=by
 have h:=BN9 η q dq v hz d9 rfl 4
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,JlQ,JlR,JlS,JlT,JlU,JlV,JlW,JlX] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=(q.coeff 2^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[GAh η q dq v hz,GAi η q dq v hz] at h
 simp only[cond,A3p,A2O,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private theorem GXy:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) Awc:=by
 have h:=BN9 η q dq v hz d10 rfl 5
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,JkK,JkL,JkM,JkN,JkO,JkP,JkQ,JkR] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=(q.coeff 2^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[e0,e1,e2,e3,e4,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[GAi η q dq v hz] at h
 simp only[cond,Awc,A2O,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
theorem independent (ne:v≠0):False:=by
 have g:=IfJ η _ _ _ _ _
  (GXu η q dq v hz)
  (GXv η q dq v hz)
  (Dav η q dq v hz)
  (GXw η q dq v hz)
  (GXx η q dq v hz)
  (GXy η q dq v hz)
 apply ne
 funext j
 obtain ⟨g0,g1,g2⟩:=g
 rcases j with j|j
 .fin_cases j
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! F9w η q dq v hz
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! F9x η q dq v hz
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! GAg η q dq v hz
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! GAh η q dq v hz
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! GAi η q dq v hz
 .fin_cases j
  .exact g0
  .exact g1
  .exact g2
omit dq hz in
theorem ShL {S:Source F} {p:F[X]}
 (f:Frame S 512 4096 (linear η AG6) (linear η AHr) p)
 (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 128:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 have Ef3:2^4*S.U.natDegree<=2^(7+7):=by omega
 have Ef4:2^2*S.J.natDegree<=2^(7+7):=by omega
 change Frame S (2^9) 4096 _ _ _ at f
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η AHr+q^(2^9)
 let v:=linear η AG6+q
 apply GTH S (orbit 4 2 u v) 7 7
 .rintro (i|i)
  .exact ((ueW η AHr).add ((u1C (dq.trans dp)).ASe 9)).ASe _
  .exact ((ueW η AG6).add (u1C (dq.trans dp))).ASe _
 .rintro (i|i)
  .change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=4 by omega))).trans Ef3
  .change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=2 by omega))).trans Ef4
 .rintro (i|i) R _ _ σ x y nil hJ hU he
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 .intro v ne hz
  exact independent η q (dq.trans dp) v hz ne
 .simp
end ProximityPrize.SubmissionBinaryLower.ucG.utT
