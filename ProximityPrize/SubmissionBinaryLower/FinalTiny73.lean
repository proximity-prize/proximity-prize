import ProximityPrize.SubmissionBinaryLower.ConstTiny73
import ProximityPrize.SubmissionBinaryLower.MinorTiny73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
variable (q:F[X]) (dq:q.natDegree<=1) (v:I->F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private theorem a7: v (Sum.inl 0)=v (Sum.inr 0)*η (elt 0x4957a42163d02944)+v (Sum.inr 1)*η (elt 0x8613a057820cf752)+v (Sum.inr 2)*η (elt 0x2b2fd16944269610):=by
 have h:=base η q dq v hz d0 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbG,uAbH,uAbI,uAbJ,uAbK,uAbL,uAbM,uAbN,kSt] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem a8: v (Sum.inl 1)=v (Sum.inr 0)*η (elt 0x3ecda15d9e5e0a45)+v (Sum.inr 1)*η (elt 0x9cc1eceb5055a313)+v (Sum.inr 2)*η (elt 0xe206672c13c8d31c):=by
 have h:=base η q dq v hz d1 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbW,uAbX,uAbY,uAbZ,uAba,uAbb,uAbc,uAbd,kSu] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem a9: v (Sum.inl 2)=v (Sum.inr 0)*η (elt 0x2aae7194e5710c8a)+v (Sum.inr 1)*η (elt 0x7e8403eaee2298c7)+v (Sum.inr 2)*η (elt 0x42fa2cb1dc735082):=by
 have h:=base η q dq v hz d2 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbe,uAbf,uAbg,uAbh,uAbi,uAbj,uAbk,uAbl,kSv] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem ab: v (Sum.inl 3)=v (Sum.inr 0)*η (elt 0xf5f15e5558ec7d59)+v (Sum.inr 1)*η (elt 0x3994f574d0059b09)+v (Sum.inr 2)*η (elt 0x40f0c3c55d4b4351):=by
 have h:=base η q dq v hz d3 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbm,uAbn,uAbo,uAbp,uAbq,uAbr,uAbs,uAbt,kSw] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem ai: v (Sum.inl 4)=v (Sum.inr 0)*η (elt 0x7f05363a283ae44d)+v (Sum.inr 1)*η (elt 0x511761c708a4a9a3)+v (Sum.inr 2)*η (elt 0x47eefbebde9044d6):=by
 have h:=base η q dq v hz d4 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbu,uAbv,uAbw,uAbx,uAby,uAbz,uAb0,uAb1,kSx] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem aj: v (Sum.inl 5)=v (Sum.inr 0)*η (elt 0xd26336e6dc0a895b)+v (Sum.inr 1)*η (elt 0xbf40ebc8abdb30a)+v (Sum.inr 2)*η (elt 0xb5b84afb444ce89e):=by
 have h:=base η q dq v hz d5 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAb2,uAb3,uAb4,uAb5,uAb6,uAb7,uAb8,uAb9,kSy] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem check0: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row0:=by
 have h:=late η q dq v hz d6 rfl 0
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcA,uAcB,uAcC,uAcD,uAcE,uAcF,uAcG,uAcH,kSz] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[a7 η q dq v hz] at h
 simp only[cond,row0,kze,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check1: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row1:=by
 have h:=late η q dq v hz d7 rfl 1
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcI,uAcJ,uAcK,uAcL,uAcM,uAcN,uAcO,uAcP,kSA] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[a8 η q dq v hz] at h
 simp only[cond,row1,kze,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check2: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row2:=by
 have h:=late η q dq v hz d8 rfl 2
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcQ,uAcR,uAcS,uAcT,uAcU,uAcV,uAcW,uAcX,kSB] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[a9 η q dq v hz] at h
 simp only[cond,row2,kze,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check3: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row3:=by
 have h:=late η q dq v hz d9 rfl 3
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcY,uAcZ,uAca,uAcb,uAcc,uAcd,uAce,uAcf,kSC] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[ab η q dq v hz] at h
 simp only[cond,row3,kze,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check4: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row4:=by
 have h:=late η q dq v hz d10 rfl 4
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbO,uAbP,uAbQ,uAbR,uAbS,uAbT,uAbU,uAbV,kSD] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[ai η q dq v hz] at h
 simp only[cond,row4,kze,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check5: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row5:=by
 have h:=late η q dq v hz d11 rfl 5
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,kSE,kSF,kSG,kSH,kSI,kSJ,kSK,kSL,kSM] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 5=(q.coeff 1^(2^9))^32:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[aj η q dq v hz] at h
 simp only[cond,row5,kze,pow_zero,map_one,mul_one,add_zero]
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
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! a7 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! a8 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! a9 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! ab η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! ai η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! aj η q dq v hz
 ·fin_cases j
  ·exact g0
  ·exact g1
  ·exact g2
omit dq hz in
theorem KdL {S:Source F} {p:F[X]}
 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
 (e0:S.e.natDegree=0) (dp:p.natDegree<=1):Cut S 64:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 have ak:2^5*S.U.natDegree<=2^(6+8):=by omega
 have al:2^2*S.J.natDegree<=2^(6+8):=by omega
 change Frame S (2^9) 4096 _ _ _ at f
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η low7+q^(2^9)
 let v:=linear η high7+q
 apply sparse_cut S (orbit 5 2 u v) 6 8
 ·rintro (i|i)
  ·exact ((ueW η low7).add ((u1C ((dq.trans dp).trans (by decide:(1:ℕ)<=2))).twist 9)).twist _
  ·exact ((ueW η high7).add (u1C ((dq.trans dp).trans (by decide:(1:ℕ)<=2)))).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=5 by omega))).trans ak
  ·change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=2 by omega))).trans al
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·intro v ne hz
  exact independent η q (dq.trans dp) v hz ne
 ·simp
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
