import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false

set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.JointTiny73
open B6444Field Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
abbrev I := Fin 6 ⊕ Fin 3
noncomputable def orb (q:F[X]):I → F[X]:=
 orbit 5 2 (linear η low7+q^(2^9)) (linear η high7+q)
def err (i j:ℕ):F:=
 (if i=j then x^(2^j) else 0) + (if i=j+1 then y^(2^j) else 0)
theorem extract (q:F[X]) (dq:q.natDegree≤2) (i j:ℕ):
 ((q^(2^9))^(2^j)).coeff (2^(9+i)) =
 err (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) i j:=by
 unfold err
 rw[←pow_mul,←pow_add]
 have co (n:ℕ): (q^(2^(9+j))).coeff (n*2^(9+j)) = q.coeff n^(2^(9+j)):=by
  rw[←map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),
   iterateFrobenius_def]
 by_cases h:i=j
 ·subst i
  simpa only[one_mul,ite_true,ite_false,Nat.left_eq_add,one_ne_zero,
   add_zero,pow_add,pow_mul] using co 1
 rw[if_neg h]
 by_cases g:i=j+1
 ·subst i
  rw[if_pos rfl,zero_add,←Nat.add_assoc,pow_succ',co 2,pow_add,pow_mul]
 rw[if_neg g,zero_add]
 rcases lt_or_gt_of_ne h with l|l
 ·by_contra ne
  obtain ⟨r,hr,_⟩:=support_pow _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^(9+i)).ne' hr
  have lt:2^(9+i)<2^(9+j):=Nat.pow_lt_pow_right (by decide) (by omega)
  have:=Nat.le_mul_of_pos_left (2^(9+j)) (Nat.pos_of_ne_zero nz)
  omega
 ·apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow]
  have le:q.natDegree*2^(9+j)≤2*2^(9+j):=Nat.mul_le_mul_right _ dq
  rw[←pow_succ'] at le
  rw[Nat.mul_comm]
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show 9+j+1<9+i by omega))
theorem quiet (q:F[X]) (dq:q.natDegree≤1) (j:Fin 3) (k:ℕ) (le:3≤k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_pow]
 have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val≤2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) le
 have:=Nat.mul_le_mul a dq
 omega
theorem base (q:F[X]) (dq:q.natDegree≤1) (v:I → F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=6):
 ∑ j,v j*η (dot 3 w (labels 5 2 low7 high7 j))=0:=by
 have h:=congrArg (readVec η 3 w) hz
 rw[read_zero,read_sum] at h
 refine Eq.trans (Finset.sum_congr rfl ?_) h
 intro j _
 rw[read_scale,←read_linear]
 congr 1
 apply read_agree
 intro k lo hi
 symm
 rcases j with j|j
 ·rw[orb,orbit,labels,←linear_shift,add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
  by_contra ne
  rw[←pow_mul,Nat.mul_comm,pow_mul] at ne
  obtain ⟨r,hr,_⟩:=support_pow _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^k).ne' hr
  have:=Nat.le_mul_of_pos_left (2^9) (Nat.pos_of_ne_zero nz)
  have low:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show k<9 by omega)
  omega
 ·rw[orb,orbit,labels,←linear_shift,add_pow_char_pow _ _ 2,coeff_add,quiet q dq j k lo,add_zero]
def offset : I → ℕ → F
 | .inl j,k => err x y k j.val
 | .inr _,_ => 0
def fixTerm (k:ℕ) (w:List BF64) (j:I):BF64 :=
 dot 3 w (labels 5 2 low7 high7 j) + atIndex (labels 5 2 low7 high7 j) (9+k)
theorem late (q:F[X]) (dq:q.natDegree≤1) (v:I → F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=6) (k:ℕ):
 ∑ j,v j*(η (fixTerm k w j)+offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) j k)=0:=by
 have h:=congrArg (fun p:F[X] => p.coeff (2^(9+k))) hz
 rw[coeff_zero,finsetSum_coeff] at h
 have h0:=base η q dq v hz w len
 have h1:=congrArg₂ (·+·) h0 h
 rw[zero_add,←Finset.sum_add_distrib] at h1
 refine Eq.trans (Finset.sum_congr rfl ?_) h1
 intro j _
 rw[coeff_C_mul,←mul_add,fixTerm,map_add,add_assoc]
 congr 2
 rcases j with j|j
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,linear_shift,coeff_linear,
    extract q (show q.natDegree≤2 by omega),offset]
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,linear_shift,coeff_linear,
    quiet q dq j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.B6444Jet.JointTiny73

