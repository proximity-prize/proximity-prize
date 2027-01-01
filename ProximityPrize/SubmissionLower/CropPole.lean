import ProximityPrize.SubmissionLower.LegacyPart174
import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.LegacyPart181
import ProximityPrize.SubmissionLower.LegacyPart182
import ProximityPrize.SubmissionLower.LegacyPart168
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.SubmissionLower.CropCover
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7054.Columns
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def layer(q w:ℕ):Finset (ℕ×ℕ):=
 ((range (min q w+1)) ×ˢ (range (w/2+1))).filter fun s=>
  s.2≤ s.1∧s.1+s.2≤w
lemma layer_mem{i:ℕ×ℕ}:
  i∈layer q w↔i.2≤ i.1∧i.1≤q∧i.1+i.2≤w:=by
 simp only[layer,mem_filter,mem_product,mem_range];omega
def depth(s:ℕ×ℕ):=s.1+s.2
lemma colcount:
  cCount w w (w/2) (D+w) q k =
  ((layer q w).filter (fun s=>w≤k+depth s∧k+depth s<w+(D+w))).card:=by
 unfold cCount
 congr 1
 ext i
 simp only[layer,mem_filter,depth,add_assoc,and_assoc]
lemma row_ge(hs:w+(D+w)≤k+w+q):
  rCount w (D+w) 0 q k =
  ((layer q w).filter (fun s=>k+depth s+q<w+(D+w))).card:=by
 unfold rCount
 refine Finset.card_bij (fun i _=>(i.1+i.2,i.2)) ?_ ?_ ?_
 · intro i hi
   rw[mem_filter,mem_product,mem_range,mem_range] at hi
   simp only[mem_filter,layer_mem,depth];omega
 · intro i hi j hj h
   simp only[Prod.mk.injEq] at h
   ext<;>omega
 · intro i hi
   simp only[mem_filter,layer_mem,depth] at hi
   exact⟨(i.1-i.2,i.2),by simp only[mem_filter,mem_product,mem_range];omega,
    Prod.ext (by simp only;omega) rfl⟩
lemma row_small(hs:k+w+q<w+(D+w)):
  cCount w w (w/2) (D+w) q k≤rCount w (D+w) 0 q k:=by
 rw[colcount,rCount]
 refine Finset.card_le_card_of_injOn (fun i=>(i.1-i.2,i.2)) ?_ ?_
 · intro i hi
   simp only[SetLike.mem_coe,mem_filter,layer_mem,depth] at hi
   simp only[SetLike.mem_coe,mem_filter,mem_product,mem_range]
   omega
 · intro i hi j hj h
   simp only[SetLike.mem_coe,mem_filter,layer_mem,depth] at hi hj
   simp only[Prod.mk.injEq] at h
   ext<;>omega
end
end
section
set_option maxHeartbeats 412000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def saving(D w q k:ℕ)(i:ℕ×ℕ):ℕ:=
 if k+depth i<w+(D+w)∧w+(D+w)≤k+depth i+q then 1 else 0
def activeCol(D w k:ℕ)(i:ℕ×ℕ):ℕ:=
 if w≤k+depth i∧k+depth i<w+(D+w) then 1 else 0
lemma cols(D w q k:ℕ):
  cCount w w (w/2) (D+w) q k= ∑i∈layer q w,activeCol D w k i:=by
 rw[colcount]
 simp[activeCol,←Finset.sum_filter]
lemma residual(hq:q≤D):
  uCount w w (w/2) (D+w) 0 q k= ∑i∈layer q w,saving D w q k i:=by
 unfold uCount
 by_cases h:k+w+q<w+(D+w)
 · rw[Nat.sub_eq_zero_of_le (row_small h)]
   symm
   refine Finset.sum_eq_zero fun i hi=> ?_
   rw[layer_mem] at hi
   unfold saving depth
   split<;>omega
 rw[row_ge (le_of_not_gt h),colcount]
 have he:
   ((layer q w).filter fun s=>w≤k+depth s∧k+depth s<w+(D+w)).card =
   ((layer q w).filter fun s=>k+depth s+q<w+(D+w)).card +
   ∑i∈layer q w,saving D w q k i:=by
  rw[Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_filter,
   ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold saving
  split_ifs<;>omega
 rw[he,Nat.add_sub_cancel_left]
lemma graded_savings{i:ℕ×ℕ}(hq:q≤D)(hi:i∈layer q w):
  ∑k∈range (w+(D+w)),saving D w q k i=q:=by
 have hr:depth i≤w:=(layer_mem.mp hi).2.2
 have he:
   ((range (w+(D+w))).filter (fun k=>k+depth i<w+(D+w)∧w+(D+w)≤k+depth i+q)) =
    Ico (w+(D+w)-depth i-q) (w+(D+w)-depth i):=by
  ext k
  simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
 simp only[saving,←Finset.sum_filter,he,Finset.sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
 omega
end
end
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
section
lemma layer_sum{R:Type} [AddCommMonoid R](q w:ℕ)(f:ℕ×ℕ→R):
  ∑s∈layer q w,f s =
   ∑i∈range (min (min q w) (min (w/2) (w/2))+1),
    ∑j∈range (min (min q w-i) (w-2*i)+1),f (j+i,i):=by
 rw[Finset.sum_sigma']
 symm
 refine Finset.sum_bij (fun ij _=>(ij.2+ij.1,ij.1)) ?_ ?_ ?_ ?_
 · intro ij hij
   rw[mem_sigma,mem_range,mem_range] at hij
   rw[layer_mem]
   dsimp only
   omega
 · intro x _ y _ h
   obtain⟨i,j⟩:=x
   obtain⟨a,b⟩:=y
   simp only[Prod.mk.injEq] at h
   have hi:i=a:=h.2
   have hj:j=b:=by omega
   rw[hi,hj]
 · intro x hx
   rw[layer_mem] at hx
   refine⟨⟨x.2,x.1-x.2⟩,?_,?_⟩
   · simp only[mem_sigma,mem_range];omega
   · exact Prod.ext (by simp only;omega) rfl
 · intros;rfl
lemma layer_card(q w:ℕ):(layer q w).card=triLayerCount q w w (w/2):=by
 rw[Finset.card_eq_sum_ones,layer_sum]
 simp[triLayerCount]
lemma layer_depth(q w:ℕ):
  ∑s∈layer q w,depth s=triLayerIndex q w w (w/2):=by
 rw[layer_sum,triLayerIndex]
 apply Finset.sum_congr rfl
 intro i _
 dsimp only
 set v:=min (min q w-i) (w-2*i)
 have hx:∀j,depth (j+i,i)=j+2*i:=by intro j;unfold depth;dsimp;omega
 simp only[hx,Finset.sum_add_distrib,Finset.sum_range_id,Finset.sum_const,card_range,
  smul_eq_mul,Nat.add_sub_cancel]
 ring_nf
lemma units(D w:ℕ):
  pluckerU D w w (w/2) (D+w) 0=triDegreeSum D w w (w/2):=by
 unfold pluckerU gradeU triDegreeSum
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro q hq
 have hd:=Nat.le_of_lt_succ (Finset.mem_range.mp hq)
 simp only[residual hd]
 rw[Finset.sum_comm]
 rw[Finset.sum_congr rfl (fun i hi=>graded_savings hd hi)]
 rw[Finset.sum_const,layer_card,smul_eq_mul,mul_comm]
end
section
lemma greedy_lower(c:ℕ→ℕ)(s a q z:ℕ)
  (h:z≤ ∑i∈range s,c (q+i)):
  a*z≤greedyFillGo c s q z + ∑i∈range s,(a-(q+i))*c (q+i):=by
 induction s generalizing q z with
 | zero=>
  simp only[range_zero,sum_empty,Nat.le_zero] at h
  simp[h]
 | succ s ih=>
  rw[Finset.sum_range_succ'] at h ⊢
  simp only[Nat.add_zero] at h ⊢
  have he (f:ℕ→ℕ):(∑i∈range s,f (q+(i+1)))=(∑i∈range s,f (q+1+i)):=
   Finset.sum_congr rfl (fun i _=>by congr 1;omega)
  rw[he c] at h
  rw[he (fun z=>(a-z)*c z)]
  rw[greedyFillGo]
  let y:=min z (c q)
  have hy:y≤c q:=min_le_right _ _
  have hz:y≤z:=min_le_left _ _
  have hr:=ih (q+1) (z-y) (by unfold y;omega)
  have hw:a*y≤q*y+(a-q)*c q:=by
   calc
    _≤(q+(a-q))*y:=Nat.mul_le_mul_right _ (by omega)
    _≤_:=by rw[add_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hy) _
  have hsplit:a*z=a*y+a*(z-y):=by rw[←mul_add,Nat.add_sub_of_le hz]
  unfold y at *
  omega
lemma grade_dual(D w t u L g k a:ℕ):
  gradeG D w t u L g k+a*gradeU D w t u L g k ≤
   gradeNum D w t u L g k + ∑q∈range (D+1),(a-q)*cCount w t u L q k:=by
 have h:=greedy_lower (fun q=>cCount w t u L q k) (D+1) a 0 (gradeU D w t u L g k)
  (by exact Finset.sum_le_sum fun i _=>by simp only[zero_add,uCount];omega)
 simp only[zero_add] at h
 have he:=greedyFill_le_gradeNum D w t u L g k
 unfold gradeG greedyFill at *
 omega
end
end
end
section
set_option maxHeartbeats 580000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def charge(D w q k:ℕ)(i:ℕ×ℕ):ℤ:=
  ((q:ℤ)-((k-w:ℕ):ℤ))*(saving D w q k i:ℤ) +
   ((k-w-q:ℕ):ℤ)*(activeCol D w k i:ℤ)
lemma grade_bound(D w k:ℕ):
  (gradeG D w w (w/2) (D+w) 0 k:ℤ) ≤
   ∑q∈range (D+1), ∑i∈layer q w,charge D w q k i:=by
 have h:=Int.ofNat_le.mpr (grade_dual D w w (w/2) (D+w) 0 k (k-w))
 rw[gradeU,gradeNum] at h
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h
 apply le_trans (le_sub_iff_add_le.mpr h)
 rw[Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
 apply Finset.sum_le_sum
 intro q hq
 rw[residual (Nat.le_of_lt_succ (mem_range.mp hq)),cols,Nat.cast_sum,Nat.cast_sum]
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
 apply Finset.sum_le_sum
 intro i _
 unfold charge
 exact le_of_eq (by ring)
lemma tail_sum(t a:ℕ):
  2*(∑i∈range t,((i-a:ℕ):ℤ)) =
   ((t-a:ℕ):ℤ)*(((t-a:ℕ):ℤ)-1):=by
 induction t with
 | zero=>simp
 | succ t ih=>
  rw[sum_range_succ,mul_add,ih]
  by_cases ha:a≤t
  · rw[show t+1-a=(t-a)+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  · rw[Nat.sub_eq_zero_of_le (by omega:t+1≤a),Nat.sub_eq_zero_of_le (by omega:t≤a)]
    simp
lemma pay_first{i:ℕ×ℕ}(hq:q≤D)(hi:i∈layer q w):
  ∑k∈range (w+(D+w)),((q:ℤ)-((k-w:ℕ):ℤ))*(saving D w q k i:ℤ) =
   (q:ℤ)*q-((∑k∈range (w+(D+w)-depth i),((k-w:ℕ):ℤ)) -
    ∑k∈range (w+(D+w)-depth i-q),((k-w:ℕ):ℤ)):=by
 have hi':depth i≤w:=(layer_mem.mp hi).2.2
 have he:
   ((range (w+(D+w))).filter (fun k=>k+depth i<w+(D+w)∧w+(D+w)≤k+depth i+q)) =
    Ico (w+(D+w)-depth i-q) (w+(D+w)-depth i):=by
  ext k
  simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
 simp only[saving,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero,
  ←Finset.sum_filter,he]
 rw[Finset.sum_sub_distrib,sum_const,Finset.sum_Ico_eq_sub _ (by omega)]
 rw[Nat.card_Ico,show w+(D+w)-depth i-(w+(D+w)-depth i-q)=q by omega]
 simp[nsmul_eq_mul]
end
end
section
set_option maxHeartbeats 519000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
lemma pay_last{i:ℕ×ℕ}(hi:i∈layer q w):
  ∑k∈range (w+(D+w)),((k-w-q:ℕ):ℤ)*(activeCol D w k i:ℤ) =
   ∑k∈range (w+(D+w)-depth i),((k-(w+q):ℕ):ℤ):=by
 have hr:depth i≤w:=(layer_mem.mp hi).2.2
 have hx:=Nat.sub_le (w+(D+w)) (depth i)
 rw[←Finset.sum_subset (Finset.range_mono hx)
  (f:=fun k=>((k-w-q:ℕ):ℤ)*(activeCol D w k i:ℤ)) (by
   intro k hk he
   simp only[mem_range] at hk he
   rw[activeCol,if_neg (by omega),Nat.cast_zero,mul_zero])]
 refine Finset.sum_congr rfl fun k hk=> ?_
 rw[mem_range] at hk
 rw[activeCol]
 split
 · rw[Nat.cast_one,mul_one,Nat.sub_sub]
 · rw[Nat.cast_zero,mul_zero,Nat.sub_eq_zero_of_le (by omega:k≤w+q),Nat.cast_zero]
def price(D w q r:ℕ):ℤ:=
 let z:ℤ:=2*q+r-D-w
 z*(z+1)
lemma charge_sum{i:ℕ×ℕ}(hq:q≤D)(hi:i∈layer q w):
  2*(∑k∈range (w+(D+w)),charge D w q k i)=price D w q (depth i):=by
 have hr:depth i≤w:=(layer_mem.mp hi).2.2
 unfold charge price
 rw[Finset.sum_add_distrib,pay_first hq hi,pay_last hi,mul_add,mul_sub,mul_sub,
  tail_sum,tail_sum,tail_sum]
 have h1:((w+(D+w)-depth i-w:ℕ):ℤ)=(D:ℤ)+w-depth i:=by omega
 have h2:((w+(D+w)-depth i-q-w:ℕ):ℤ)=(D:ℤ)+w-depth i-q:=by omega
 have h3:((w+(D+w)-depth i-(w+q):ℕ):ℤ)=(D:ℤ)+w-depth i-q:=by omega
 rw[h1,h2,h3]
 ring
lemma penalty(D w:ℕ):
  2*(pluckerG D w w (w/2) (D+w) 0:ℤ) ≤
   ∑q∈range (D+1), ∑i∈layer q w,price D w q (depth i):=by
 unfold pluckerG
 rw[Nat.cast_sum]
 have ht:=Finset.sum_le_sum (s:=range (w+(D+w))) (fun k _=>grade_bound D w k)
 refine(mul_le_mul_of_nonneg_left ht (by decide:(0:ℤ)≤2)).trans_eq ?_
 rw[Finset.sum_comm,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro q hq
 rw[Finset.sum_comm,Finset.mul_sum]
 exact Finset.sum_congr rfl fun i hi=>charge_sum (Nat.le_of_lt_succ (mem_range.mp hq)) hi
end
end
section
set_option maxHeartbeats 530000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def radius(w a:ℕ):=min a (w-a)
lemma layer_by_sum{R:Type} [AddCommMonoid R](q w:ℕ)(f:ℕ×ℕ→R):
  ∑s∈layer q w,f s =
  ∑a∈range (min q w+1), ∑i∈range (radius w a+1),f (a,i):=by
 rw[Finset.sum_sigma']
 refine Finset.sum_bij (fun x _=>⟨x.1,x.2⟩) ?_ ?_ ?_ ?_
 · intro x hx
   rw[layer_mem] at hx
   simp only[mem_sigma,mem_range,radius]
   omega
 · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
   have hi:i=a:=congrArg Sigma.fst h
   have hj:j=b:=congrArg (fun t=>t.2) h
   rw[hi,hj]
 · rintro ⟨a,i⟩ hx
   simp only[mem_sigma,mem_range,radius] at hx
   exact⟨(a,i),by simp only[layer_mem];omega,rfl⟩
 · intros;rfl
lemma by_column{R:Type} [AddCommMonoid R](D w:ℕ)(f:ℕ→ℕ→ℕ→R):
  (∑q∈range (D+1), ∑a∈range (min q w+1), ∑i∈range (radius w a+1),f q a i) =
  ∑a∈range (w+1), ∑i∈range (radius w a+1), ∑q∈Ico a (D+1),f q a i:=by
 have he (q:ℕ):range (min q w+1)=(range (w+1)).filter (fun a=>a≤q):=by
  ext a;simp only[mem_range,mem_filter];omega
 simp only[he,Finset.sum_filter]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro a ha
 rw[←Finset.sum_filter,Finset.sum_comm (s:=range (radius w a+1))]
 have hx:(range (D+1)).filter (fun q=>a≤q)=Ico a (D+1):=by
  ext k;simp[and_comm]
 rw[hx]
lemma strip_sum{R:Type} [AddCommMonoid R](D w:ℕ)(f:ℕ→ℕ×ℕ→R):
  (∑q∈range (D+1), ∑s∈layer q w,f q s) =
  ∑a∈range (w+1), ∑i∈range (radius w a+1), ∑q∈Ico a (D+1),f q (a,i):=by
 simp only[layer_by_sum]
 exact by_column D w (fun q a i=>f q (a,i))
def atoms(D w a:ℕ):ℕ:=(radius w a+1)*(D+1-a)
lemma support_count(D w:ℕ):
  triCount D w w (w/2)= ∑a∈range (w+1),atoms D w a:=by
 unfold triCount
 simp only[←layer_card,Finset.card_eq_sum_ones]
 rw[strip_sum]
 simp[Finset.sum_const,Nat.card_Ico,atoms]
end
end
section
set_option maxHeartbeats 670000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def quadratic(x y:ℤ)(n:ℕ):ℤ:=
 let k:=(n:ℤ)
 k*(6*x*(x+1)+3*y*(2*x+1)*(k-1)+y^2*(k-1)*(2*k-1))
lemma quadratic_sum(x y:ℤ)(n:ℕ):
  6*(∑i∈range n,(x+y*i)*(x+y*i+1))=quadratic x y n:=by
 induction n with
 | zero=>simp[quadratic]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold quadratic
  push_cast
  ring
lemma affine_sum(x y:ℤ)(n:ℕ):
  2*(∑i∈range n,(x+y*i))=n*(2*x+y*(n-1)):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[sum_range_succ,mul_add,ih];push_cast;ring
lemma interval_sum(ha:a≤D):
  2*(∑q∈Ico a (D+1),(q:ℤ))=((D:ℤ)+1-a)*(D+a):=by
 rw[Finset.sum_Ico_eq_sum_range]
 have h:=affine_sum a 1 (D+1-a)
 simp only[one_mul,Nat.cast_add] at h ⊢
 rw[h,Nat.cast_sub (by omega:a≤D+1)]
 push_cast
 ring
lemma as_columns(D w:ℕ)(f:ℕ→ℤ):
  (∑q∈range (D+1),f q*(triLayerCount q w w (w/2):ℤ)) =
   ∑a∈range (w+1), ∑i∈range (radius w a+1), ∑q∈Ico a (D+1),f q:=by
 rw[←strip_sum (f:=fun q _=>f q)]
 simp[layer_card,mul_comm]
lemma support_degree(h:w≤D):
  2*(triDegreeSum D w w (w/2):ℤ) =
   ∑a∈range (w+1),(atoms D w a:ℤ)*(D+a):=by
 unfold triDegreeSum
 push_cast
 rw[as_columns D w (fun x=>x),Finset.mul_sum]
 refine Finset.sum_congr rfl fun a ha=> ?_
 have hx:=(Nat.le_of_lt_succ (mem_range.mp ha)).trans h
 rw[Finset.mul_sum]
 simp only[interval_sum hx,Finset.sum_const,card_range,nsmul_eq_mul,atoms,
  Nat.cast_mul,Nat.cast_sub (by omega:a≤D+1)]
 push_cast
 ring
lemma support_index(D w:ℕ):
  2*(triIndexSum D w w (w/2):ℤ) =
   ∑a∈range (w+1),(atoms D w a:ℤ)*(2*a+radius w a):=by
 unfold triIndexSum
 simp only[←layer_depth,Nat.cast_sum]
 rw[strip_sum (f:=fun _ x=>(depth x:ℤ)),Finset.mul_sum]
 refine Finset.sum_congr rfl fun a ha=> ?_
 simp only[depth,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_add,
  ←Finset.mul_sum]
 have h:=affine_sum a 1 (radius w a+1)
 simp only[one_mul,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h
 unfold atoms
 rw[Nat.cast_mul,Nat.cast_add,Nat.cast_one]
 linear_combination ((D+1-a:ℕ):ℤ)*h
end
end
section
set_option maxHeartbeats 840000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
lemma price_interval(ha:a≤D)(w i:ℕ):
  3*(∑q∈Ico a (D+1),price D w q (depth (a,i))) =
   ((D:ℤ)+1-a)*(((D:ℤ)-a)*(D-a+2)+3*((2*(a:ℤ)+i-w)*(2*a+i-w+1))):=by
 rw[Finset.sum_Ico_eq_sum_range]
 have h:=quadratic_sum (3*a+i-D-w) 2 (D+1-a)
 have H (j:ℕ):price D w (a+j) (depth (a,i)) =
   (3*(a:ℤ)+i-D-w+2*j)*(3*(a:ℤ)+i-D-w+2*j+1):=by
  unfold depth price
  push_cast
  ring
 simp only[H]
 unfold quadratic at h
 rw[Nat.cast_sub (by omega:a≤D+1)] at h
 push_cast at h
 apply mul_left_cancel₀ (by decide:(2:ℤ)≠0)
 linear_combination h
def spread(D w a:ℕ):ℤ:=
 let r:ℤ:=radius w a
 let d:ℤ:=(D:ℤ)-a
 let z:ℤ:=4*a+r-2*w
 (atoms D w a:ℤ)*(4*d*(d+2)+r*(r+2)+3*z*(z+2))
lemma price_column(ha:a≤D)(w:ℕ):
  12*(∑i∈range (radius w a+1), ∑q∈Ico a (D+1),price D w q (depth (a,i))) =
   spread D w a:=by
 rw[show(12:ℤ)=4*3 by decide,mul_assoc,Finset.mul_sum]
 simp only[price_interval ha,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
  nsmul_eq_mul,card_range]
 have h:=quadratic_sum (2*a-w) 1 (radius w a+1)
 simp only[one_mul,sub_add_eq_add_sub] at h ⊢
 unfold quadratic at h
 unfold spread atoms
 rw[Nat.cast_mul,Nat.cast_sub (by omega:a≤D+1)]
 push_cast at h ⊢
 linear_combination 2*((D:ℤ)+1-a)*h
lemma price_bound(h:w≤D):
  24*(pluckerG D w w (w/2) (D+w) 0:ℤ) ≤
   ∑a∈range (w+1),spread D w a:=by
 have b:=penalty D w
 rw[strip_sum] at b
 rw[show(24:ℤ)=12*2 by decide,mul_assoc]
 apply(mul_le_mul_of_nonneg_left b (by decide:(0:ℤ)≤12)).trans_eq
 rw[Finset.mul_sum]
 exact Finset.sum_congr rfl fun a ha=>price_column ((Nat.le_of_lt_succ (mem_range.mp ha)).trans h) w
end
end
section
set_option maxHeartbeats 670000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def rowTop(S w a i:ℕ):ℤ:=(S:ℤ)+w-2*a+radius w a-2*i
def rowLow(w a i:ℕ):ℤ:=(w:ℤ)-radius w a+i
def rowRank(S w q a i:ℕ):ℤ:=
 (((rowTop S w a i-q).toNat):ℤ)-((rowLow w a i-q).toNat:ℤ)
lemma rank_part{S i:ℕ}(hs:2*w≤S)(ha:a≤w)(hi:i≤radius w a):
  ((((S:ℤ)-q+w-2*a+radius w a-2*i -
     max 0 ((w:ℤ)-min q w-radius w a+i)).toNat):ℤ)=rowRank S w q a i:=by
 unfold rowRank rowTop rowLow radius
 unfold radius at hi
 omega
lemma rank_rows{S:ℕ}(hs:2*w≤S)(q:ℕ):
  (triLayerRank S q w w (w/2):ℤ) =
   ∑a∈range (min q w+1), ∑i∈range (radius w a+1),rowRank S w q a i:=by
 have h (a:ℕ):min a (min (w-a) (w/2))=radius w a:=by
  unfold radius;omega
 simp only[triLayerRank,min_assoc,min_self,h,Nat.cast_sum]
 refine Finset.sum_congr rfl fun a ha=>Finset.sum_congr rfl fun i hi=> ?_
 rw[mem_range] at ha hi
 exact rank_part hs (by omega) (by omega)
lemma rank_columns{S:ℕ}(hs:2*w≤S)(D:ℕ):
  (triRank S D w w (w/2):ℤ) =
   ∑a∈range (w+1), ∑i∈range (radius w a+1),
    ∑q∈Ico a (D+1),rowRank S w q a i:=by
 simp only[triRank,Nat.cast_sum,rank_rows hs,by_column]
def sqPlus(x:ℤ):ℤ:=(x.toNat:ℤ)*(x.toNat+1:ℤ)
lemma sqPlus_step(x:ℤ):sqPlus x-sqPlus (x-1)=2*(x.toNat:ℤ):=by
 unfold sqPlus
 by_cases hx:x≤0
 · rw[show x.toNat=0 by omega,show(x-1).toNat=0 by omega];simp
 rw[show((x-1).toNat:ℤ)=x-1 by omega,show(x.toNat:ℤ)=x by omega]
 ring
lemma sqPlus_sum(x:ℤ)(ha:a≤D+1):
  2*(∑q∈Ico a (D+1),((x-q).toNat:ℤ))=sqPlus (x-a)-sqPlus (x-D-1):=by
 rw[Finset.sum_Ico_eq_sum_range]
 have h (n:ℕ):
   2*(∑i∈range n,((x-(a+i:ℕ)).toNat:ℤ))=sqPlus (x-a)-sqPlus (x-a-n):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[sum_range_succ,mul_add,ih,←sqPlus_step]
   push_cast
   rw[←sub_sub,←sub_sub]
   ring
 rw[h,Nat.cast_sub ha]
 push_cast
 rw[show x-a-((D:ℤ)+1-a)=x-D-1 by ring]
end
end
section
set_option maxHeartbeats 570000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
lemma sqPlus_eq{x:ℤ}(h:0≤x):sqPlus x=x*(x+1):=by
 simp only[sqPlus,Int.toNat_of_nonneg h]
lemma sqPlus_zero{x:ℤ}(h:x≤0):sqPlus x=0:=by
 simp[sqPlus,show x.toNat=0 by omega]
lemma row_sum{i S:ℕ}(hi:i≤radius w a)(ha:a≤w)(hw:w≤D)
  (hs:2*w≤S):
  2*(∑q∈Ico a (D+1),rowRank S w q a i) =
   (rowTop S w a i-a)*(rowTop S w a i-a+1) -
   sqPlus (rowTop S w a i-D-1) -
   (rowLow w a i-a)*(rowLow w a i-a+1):=by
 have h:a≤D+1:=by omega
 unfold rowRank
 rw[Finset.sum_sub_distrib,mul_sub,sqPlus_sum _ h,sqPlus_sum _ h]
 unfold rowLow rowTop radius
 unfold radius at hi
 rw[sqPlus_eq (x:=(S:ℤ)+w-2*a+min a (w-a)-2*i-a) (by omega),
   sqPlus_eq (x:=(w:ℤ)-min a (w-a)+i-a) (by omega),
   sqPlus_zero (x:=(w:ℤ)-min a (w-a)+i-D-1) (by omega),sub_zero]
lemma clip_sum(x:ℤ)(m:ℕ):
  6*(∑i∈range m,sqPlus (x-2*i)) =
   quadratic x (-2) (min m ((x+1).toNat/2)):=by
 let n:=min m ((x+1).toNat/2)
 have h:range n⊆range m:=range_mono (min_le_left _ _)
 have he: ∑i∈range n,sqPlus (x-2*i)= ∑i∈range m,sqPlus (x-2*i):=by
  apply Finset.sum_subset h
  intro i hi hi'
  simp only[mem_range,n] at hi hi'
  exact sqPlus_zero (by omega)
 rw[←he,←quadratic_sum]
 congr 1
 apply Finset.sum_congr rfl
 intro i hi
 simp only[n,mem_range] at hi
 rw[sqPlus_eq (by omega)]
 ring
end
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def columnRank(S D w a:ℕ):ℤ:=
 let r:=radius w a
 let x:ℤ:=(S:ℤ)+w-3*a+r
 let y:ℤ:=(S:ℤ)+w-D-2*a+r-1
 let z:ℤ:=(w:ℤ)-a-r
 quadratic x (-2) (r+1)-quadratic y (-2) (min (r+1) ((y+1).toNat/2)) -
  quadratic z 1 (r+1)
lemma rank_column{S:ℕ}(ha:a≤w)(hw:w≤D)(hs:2*w≤S):
  12*(∑i∈range (radius w a+1), ∑q∈Ico a (D+1),rowRank S w q a i) =
   columnRank S D w a:=by
 let r:=radius w a
 let x:ℤ:=(S:ℤ)+w-3*a+r
 let y:ℤ:=(S:ℤ)+w-D-2*a+r-1
 let z:ℤ:=(w:ℤ)-a-r
 have h (i:ℕ) (hi:i∈range (r+1)):
   2*(∑q∈Ico a (D+1),rowRank S w q a i) =
    (x + -2*i)*(x + -2*i+1)-sqPlus (y-2*i)-(z+1*i)*(z+1*i+1):=by
  have ht:rowTop S w a i-a=x + -2*i:=by unfold rowTop x r;ring
  have hp:rowTop S w a i-D-1=y-2*i:=by unfold rowTop y r;ring
  have hb:rowLow w a i-a=z+1*i:=by unfold rowLow z r;ring
  rw[row_sum (Nat.le_of_lt_succ (mem_range.mp hi)) ha hw hs,ht,hp,hb]
 rw[show(12:ℤ)=6*2 by decide,mul_assoc,Finset.mul_sum,Finset.sum_congr rfl h,
   Finset.sum_sub_distrib,Finset.sum_sub_distrib,mul_sub,mul_sub,quadratic_sum,clip_sum,
   quadratic_sum]
 rfl
lemma rank_formula{S:ℕ}(hw:w≤D)(hs:2*w≤S):
  12*(triRank S D w w (w/2):ℤ) =
   ∑a∈range (w+1),columnRank S D w a:=by
 rw[rank_columns hs,Finset.mul_sum]
 exact Finset.sum_congr rfl fun a ha=>rank_column (Nat.le_of_lt_succ (mem_range.mp ha)) hw hs
end
end
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def tally(f:ℕ→ℤ):ℕ→ℤ
 | 0=>0
 | n+1=>tally f n+f n
lemma tally_eq(f:ℕ→ℤ)(n:ℕ):
  tally f n= ∑a∈range n,f a:=by
 induction n with
 | zero=>simp[tally]
 | succ n ih=>rw[tally,ih,sum_range_succ]
structure Table where
 count:ℤ
 degree:ℤ
 income:ℤ
 loss:ℤ
deriving DecidableEq
def table(D w:ℕ):Table:=
 let n:=w+1
 { count:=tally (fun a=>atoms D w a) n
   degree:=tally (fun a=>(atoms D w a:ℤ)*(D+a)) n
   income:=tally (fun a=>(atoms D w a:ℤ)*(2*a+radius w a)) n
   loss:=tally (spread D w) n }
def nodeFee(D w S:ℕ):=tally (columnRank S D w) (w+1)
lemma table_count(D w:ℕ):
  (table D w).count=(triCount D w w (w/2):ℤ):=by
 simp[table,support_count,tally_eq]
lemma table_degree(hw:w≤D):
  (table D w).degree=2*(triDegreeSum D w w (w/2):ℤ):=by
 simp only[table,tally_eq,support_degree hw]
lemma table_income(D w:ℕ):
  (table D w).income=2*(triIndexSum D w w (w/2):ℤ):=by
 simp only[table,tally_eq,support_index]
lemma table_loss(hw:w≤D):
  24*(pluckerG D w w (w/2) (D+w) 0:ℤ)≤(table D w).loss:=by
 simp only[table,tally_eq]
 exact price_bound hw
lemma table_rank{S:ℕ}(hw:w≤D)(hs:2*w≤S):
  nodeFee D w S=12*(triRank S D w w (w/2):ℤ):=by
 simp only[nodeFee,tally_eq,rank_formula hw hs]
end
end
end Koala7054.Columns
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7014.CascadePair
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal gradedIdeal_homogeneous diagonal_hilbert)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (n7014 lamMode1 Kcost1 IsolatedCurve22J_7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4 zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 nag9 na6z ray2 leCap4 leClass4 J4 M4 M4Z cap4Z I4 chamber4_zero chamber4_unit chamber4_U naW6 na8b chamber4_add chamber4_scale M4_diag nbf6 nbf7 M4_add_left M4_scale_left na1M nbf3 nbf4 I4_add_left I4_scale_left nag2 family4 family4_castSucc family4_last zero_mem_family4 CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_pow sumClass4 nb9h na65 mixedDeg4_nonneg naZ1 na8d na2v na66 curveDeg4 na2I curveDeg4_add curveDeg4_zero curveDeg4_scale na8e)
open Koala7000.Bezout3Cap (ext5 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7000.StaticDiff (n7000 b7000 mixedDeg4_comp_equiv dimLE4_iff_hilbert_le natDegree_ext5_principalCut na68 one_le_curveDeg4_U_of_domZ zCoeff)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 emb34 hasseZ4 hasseZ5 isolatedCurve22J_of_minimalPrime)
open scoped Polynomial BigOperators Pointwise
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable local instance:CommRing Poly4:=inferInstance
noncomputable section
private lemma finrank_restrictSupport_mono_mod_X4'(I:Ideal Poly4){S T:Set Exponent}
  [Finite S][Finite T](hsub:∀m∈S,m 4=0→m∈T):
  Module.finrank GeoField
   ((MvPolynomial.restrictSupport GeoField S).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) ≤
  Module.finrank GeoField
   ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap):=by
 have hfinT:Module.Finite GeoField (MvPolynomial.restrictSupport GeoField T):=
  Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField T)
 haveI:Module.Finite GeoField
   ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap):=
  Module.Finite.map _ _
 refine Submodule.finrank_mono ?_
 rintro _ ⟨p,hp,rfl⟩
 let q:GeoJets5:= ∑m∈p.support.filter (fun m=>m 4=0),MvPolynomial.monomial m (p.coeff m)
 refine⟨q, ?_, ?_⟩
 · rw[SetLike.mem_coe,MvPolynomial.mem_restrictSupport_iff]
   intro m hm
   have hsup:q.support⊆p.support.filter (fun m=>m 4=0):=by
    intro k hk
    rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_sum] at hk
    obtain⟨k',hk',hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hk
    rw[MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · exact heq ▸ hk'
    · exact(hne rfl).elim
   have hms:=Finset.mem_filter.mp (hsup hm)
   exact hsub m (((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp)) hms.1) hms.2
 · change Ideal.Quotient.mk (ext5 I) q=Ideal.Quotient.mk (ext5 I) p
   symm
   rw[←sub_eq_zero, ←map_sub,Ideal.Quotient.eq_zero_iff_mem,Koala7000.Bezout3Cap.mem_ext5_iff,map_sub]
   have hpq:Koala7000.Bezout3Cap.proj54 p=Koala7000.Bezout3Cap.proj54 q:=by
    conv_lhs=>rw[←p.support_sum_monomial_coeff]
    rw[map_sum,map_sum, ←Finset.sum_filter_add_sum_filter_not p.support (fun m=>m 4=0)]
    have hzero: ∑m∈p.support.filter (fun m=> ¬m 4=0),
      Koala7000.Bezout3Cap.proj54 (MvPolynomial.monomial m (p.coeff m))=0:=
     Finset.sum_eq_zero fun m hm=>by
      have hm4:m 4≠0:=(Finset.mem_filter.mp hm).2
      rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod,map_prod]
      have h4mem:(4:Fin 5)∈m.support:=Finsupp.mem_support_iff.mpr hm4
      rw[←Finset.mul_prod_erase _ _ h4mem,map_pow,Koala7000.Bezout3Cap.na8O,
       zero_pow hm4,zero_mul,mul_zero]
    rw[hzero,add_zero]
   rw[hpq,sub_self];exact Submodule.zero_mem _
private lemma m4_zero_of_mem_support4Cap5_add_last'{c:Class4}{k:ℕ}{m:Exponent}
  (hm:m∈nag2 c+k•Koala7000.Bezout3Cap.lastSlotSet)(hm4:m 4=0):
  m∈nag2 c:=by
 rcases hm with ⟨a,ha,b,hb,rfl⟩
 have hlast:∀(n:ℕ) {b:Exponent},b∈n•Koala7000.Bezout3Cap.lastSlotSet→ ∀i:Fin 4,b i.castSucc=0:=by
  intro n
  induction n with
  | zero=>intro b hb i;simp only[zero_smul,Set.mem_zero] at hb;subst hb;simp
  | succ n ih=>
   intro b hb i;rw[succ_nsmul] at hb
   rcases hb with ⟨x,hx,y,hy,rfl⟩
   rw[Finsupp.add_apply,ih hx i,zero_add]
   rcases hy with rfl | rfl
   · simp
   · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
 have hb4:b 4=0:=by rw[Finsupp.add_apply,ha.2.2.2.2.2,zero_add] at hm4;exact hm4
 have hb0:b=0:=by ext i;exact Fin.lastCases hb4 (fun j=>hlast k hb j) i
 simpa[hb0] using ha
private lemma quad_coeff2_le_of_eventually_le{a0 b0 c0 a1 b1 c1:ℚ}{N0:ℕ}
  (hle:∀N:ℕ,N0≤N→a0*(N:ℚ)^2+b0*N+c0≤a1*(N:ℚ)^2+b1*N+c1):
  a0≤a1:=by
 by_contra hgt;push Not at hgt
 have hdiff:0<a0-a1:=sub_pos.mpr hgt
 obtain⟨K,hK⟩:=exists_nat_gt ((|b1-b0| + |c1-c0| + 1)/(a0-a1))
 let N:ℕ:=max (max N0 K) 1
 have hN1:(1:ℚ)≤(N:ℚ):=by exact_mod_cast le_max_right (max N0 K) 1
 have hNK:(K:ℚ)≤(N:ℚ):=by exact_mod_cast (le_max_right N0 K).trans (le_max_left _ 1)
 have hN0:N0≤N:=(le_max_left N0 K).trans (le_max_left _ 1)
 have h1:=hle N hN0
 have hmul: |b1-b0| + |c1-c0| + 1<(a0-a1)*(N:ℚ):=by
  have:=(div_lt_iff₀ hdiff).mp (hK.trans_le hNK)
  linarith
 have hNsq:(a0-a1)*(N:ℚ)^2≥(a0-a1)*(N:ℚ)*(N:ℚ):=by linarith [sq (N:ℚ)]
 have hb:(b1-b0)*(N:ℚ)≤ |b1-b0| * (N:ℚ):=
  mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
 have hc:c1-c0≤ |c1-c0| * (N:ℚ):=
  (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hN1)
 nlinarith
private def grade5'(a0 a1 a2 a3 a4:ℕ):Grade:=
 Finsupp.equivFunOnFinite.symm ![a0,a1,a2,a3,a4]
@[simp] private lemma grade5'_0 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 0=a0:=rfl
@[simp] private lemma grade5'_1 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 1=a1:=rfl
@[simp] private lemma grade5'_2 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 2=a2:=rfl
@[simp] private lemma grade5'_3 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 3=a3:=rfl
@[simp] private lemma grade5'_4 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 4=a4:=rfl
@[simp] private lemma grade5'_cs0 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (0:Fin 4))=a0:=rfl
@[simp] private lemma grade5'_cs1 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (1:Fin 4))=a1:=rfl
@[simp] private lemma grade5'_cs2 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (2:Fin 4))=a2:=rfl
@[simp] private lemma grade5'_cs3 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (3:Fin 4))=a3:=rfl
private lemma finset_sum_mem_sum'{ι:Type*} [DecidableEq ι](s:Finset ι)
  {f:ι→Exponent}{S:ι→ Set Exponent}(h:∀i∈s,f i∈S i):
  (∑i∈s,f i)∈ ∑i∈s,S i:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih=>
  rw[Finset.sum_insert hi,Finset.sum_insert hi]
  exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
   (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
private lemma diagonalExponents_family4'(cs:Fin 4→ Class4)(hc:∀i,Chamber4 (cs i).1)
  (t:Grade):
  diagonalExponents (family4 cs) t =
   nag2 (scaleClass4 2 (sumClass4 cs (fun i=>t i.castSucc))) +
    (t (Fin.last 4))•Koala7000.Bezout3Cap.lastSlotSet:=by
 classical
 have hsum4:∀(s:Finset (Fin 4)),
   (∑i∈s,(t i.castSucc)•nag2 (scaleClass4 2 (cs i))) =
    nag2 (scaleClass4 2
     ((∑i∈s,t i.castSucc*(cs i).1.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.2.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.2.2),
      ∑i∈s,t i.castSucc*(cs i).2)):=by
  intro s
  induction s using Finset.induction_on with
  | empty=>
   simp only[Finset.sum_empty]
   simpa[scaleClass4,scaleCap4,zeroClass4,zeroCap4] using Koala7014.Bezout4Cap.nb5P.symm
  | insert i s hi ih=>
   rw[Finset.sum_insert hi,ih,Koala7014.Bezout4Cap.na1I (chamber4_scale (hc i) 2)]
   have hch1:Chamber4 (scaleClass4 (t i.castSucc) (scaleClass4 2 (cs i))).1:=
    chamber4_scale (chamber4_scale (hc i) 2) _
   have hch2:Chamber4 (scaleClass4 2
     ((∑j∈s,t j.castSucc*(cs j).1.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.2),
      ∑j∈s,t j.castSucc*(cs j).2)).1:=by
    apply chamber4_scale
    refine⟨Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hc j).1,
     Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hc j).2.1, ?_, ?_⟩
    · refine max_le (Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc j).2.2.1)) ?_
      rw[Finset.mul_sum]
      refine Finset.sum_le_sum fun j _=> ?_
      calc 2*(t j.castSucc*(cs j).1.2.2.1)=t j.castSucc*(2*(cs j).1.2.2.1):=by ring
       _≤t j.castSucc*(cs j).1.2.2.2:=Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc j).2.2.1)
    · rw[←Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _=> ?_
      rw[←Nat.mul_add]
      exact Nat.mul_le_mul_left _ (hc j).2.2.2
   rw[Koala7014.Bezout4Cap.na7U hch1 hch2]
   congr 1
   simp only[addClass4,addCap4,scaleClass4,scaleCap4,Finset.sum_insert hi]
   refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>ring
 have hdiag:diagonalExponents (family4 cs) t =
   ∑i:Fin 5,(t i)•family4 cs i:=by
  ext m
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hmem:∀i:Fin 5,(∑j:Fin (t i),u i j)∈(t i)•family4 cs i:=by
     intro i
     have hstep:∀(k:ℕ) (f:Fin k→Exponent),(∀j,f j∈family4 cs i) →
       (∑j:Fin k,f j)∈k•family4 cs i:=by
      intro k
      induction k with
      | zero=>intro f _;simp
      | succ k ih=>
       intro f hf
       rw[Fin.sum_univ_castSucc,succ_nsmul]
       exact Set.add_mem_add (ih _ fun j=>hf j.castSucc) (hf (Fin.last k))
     exact hstep (t i) (u i) (hu i)
    exact finset_sum_mem_sum' Finset.univ (fun i _=>hmem i)
  · intro hm
    have hex:∀(s:Finset (Fin 5)) {m:Exponent},m∈ ∑i∈s,(t i)•family4 cs i →
      ∃u:(i:Fin 5)→Fin (t i)→Exponent,
       (∀i∈s, ∀j,u i j∈family4 cs i)∧m= ∑i∈s, ∑j,u i j:=by
     intro s
     induction s using Finset.induction_on with
     | empty=>
      intro m hm;simp only[Finset.sum_empty,Set.mem_zero] at hm;subst hm
      exact⟨fun _ _=>0,fun _ h=>(Finset.notMem_empty _ h).elim,by simp⟩
     | insert i s hi ih=>
      intro m hm
      rw[Finset.sum_insert hi] at hm
      rcases hm with ⟨a,ha,b,hb,rfl⟩
      obtain⟨u,hu,rfl⟩:=ih hb
      have h1:∀(k:ℕ) {a:Exponent},a∈k•family4 cs i →
        ∃v:Fin k→Exponent,(∀j,v j∈family4 cs i)∧a= ∑j,v j:=by
       intro k
       induction k with
       | zero=>
        intro a ha;simp only[zero_smul,Set.mem_zero] at ha;subst ha
        exact⟨fun j=>j.elim0,fun j=>j.elim0,by simp⟩
       | succ k ihk=>
        intro a ha;rw[succ_nsmul] at ha
        rcases ha with ⟨a1,ha1,a2,ha2,rfl⟩
        obtain⟨v,hv,rfl⟩:=ihk ha1
        refine⟨Fin.snoc v a2,fun j=>Fin.lastCases (by simpa using ha2) (fun j'=>by simpa using hv j') j, ?_⟩
        rw[Fin.sum_univ_castSucc];simp
      obtain⟨v,hv,rfl⟩:=h1 (t i) ha
      refine⟨Function.update u i v, ?_, ?_⟩
      · intro k hk j
        rcases Finset.mem_insert.mp hk with rfl | hks
        · simp[hv j]
        · have hne:k≠i:=fun he=>hi (he ▸ hks)
          simp[Function.update_of_ne hne,hu k hks j]
      · rw[Finset.sum_insert hi,Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk=> ?_
        have hne:k≠i:=fun he=>hi (he ▸ hk)
        simp[Function.update_of_ne hne]
    obtain⟨u,hu,rfl⟩:=hex Finset.univ hm
    exact⟨u,fun i j=>hu i (Finset.mem_univ i) j,rfl⟩
 rw[hdiag,Fin.sum_univ_castSucc]
 have hcast:(∑i:Fin 4,(t i.castSucc)•family4 cs i.castSucc) =
   ∑i:Fin 4,(t i.castSucc)•nag2 (scaleClass4 2 (cs i)):=by
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[family4_castSucc]
 rw[hcast,hsum4 Finset.univ,family4_last]
 rfl
private lemma eval_quad_ray(P:MvPolynomial (Fin 5) ℚ)(hdeg:P.totalDegree≤2)
  (k c:ℕ):
  ∃b0 c0:ℚ, ∀N:ℕ,
   P.eval (fun i=>((grade5' N (k*N) c c c i:ℕ):ℚ)) =
    (P.coeff (Finsupp.single 0 2)+P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
     P.coeff (Finsupp.single 1 2)*(k:ℚ)^2)*(N:ℚ)^2+b0*(N:ℚ)+c0:=by
 let qN:Polynomial ℚ:=
  ∑α∈P.support,
   Polynomial.C (P.coeff α*(k:ℚ)^α 1*(c:ℚ)^(α 2+α 3+α 4)) *
    Polynomial.X^(α 0+α 1)
 have hqN_deg:qN.natDegree≤2:=by
  refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun α hα=> ?_)
  have hle:=(MvPolynomial.le_totalDegree hα).trans hdeg
  rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_five] at hle
  exact(Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
 have hqN_ev:∀N:ℕ,qN.eval (N:ℚ)=P.eval (fun i=>((grade5' N (k*N) c c c i:ℕ):ℚ)):=fun N=>by
  dsimp only[qN];rw[←Polynomial.coe_evalRingHom,map_sum,MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α _=> ?_
  simp only[Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X,Fin.prod_univ_five,
   grade5'_0,grade5'_1,grade5'_2,grade5'_3,grade5'_4,Nat.cast_mul]
  rw[mul_pow,pow_add,pow_add,pow_add];ring
 have hqN_c2:qN.coeff 2 =
   P.coeff (Finsupp.single 0 2)+P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
    P.coeff (Finsupp.single 1 2)*(k:ℚ)^2:=by
  dsimp only[qN];rw[Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  let e20:Fin 5 →₀ ℕ:=Finsupp.single 0 2
  let e11:Fin 5 →₀ ℕ:=Finsupp.single 0 1+Finsupp.single 1 1
  let e02:Fin 5 →₀ ℕ:=Finsupp.single 1 2
  have hsub:P.support.filter (fun α=>α 0+α 1=2)⊆({e20,e11,e02}:Finset (Fin 5 →₀ ℕ)):=by
   intro α hα
   obtain⟨hαs,h01⟩:=Finset.mem_filter.mp hα
   have hle:=(MvPolynomial.le_totalDegree hαs).trans hdeg
   rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_five] at hle
   have h2:α 2=0:=by omega
   have h3:α 3=0:=by omega
   have h4:α 4=0:=by omega
   have hcases:(α 0=2∧α 1=0)∨(α 0=1∧α 1=1)∨(α 0=0∧α 1=2):=by omega
   rcases hcases with ⟨ha0,ha1⟩ | ⟨ha0,ha1⟩ | ⟨ha0,ha1⟩
   · have hEq:α=e20:=by ext j;fin_cases j<;>simp[e20,ha0,ha1,h2,h3,h4]
     rw[hEq];exact Finset.mem_insert_self _ _
   · have hEq:α=e11:=by ext j;fin_cases j<;>simp[e11,ha0,ha1,h2,h3,h4]
     rw[hEq];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
   · have hEq:α=e02:=by ext j;fin_cases j<;>simp[e02,ha0,ha1,h2,h3,h4]
     rw[hEq];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hsplit: ∑α∈P.support,P.coeff α*(k:ℚ)^α 1*(c:ℚ)^(α 2+α 3+α 4) *
    (if 2=α 0+α 1 then (1:ℚ) else 0) =
    ∑α∈P.support.filter (fun α=>α 0+α 1=2),
     P.coeff α*(k:ℚ)^α 1*(c:ℚ)^(α 2+α 3+α 4):=by
   rw[Finset.sum_filter]
   refine Finset.sum_congr rfl fun α _=> ?_
   by_cases h:α 0+α 1=2
   · rw[ite_eq_left h.symm,ite_eq_left h,mul_one]
   · rw[ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero]
  rw[hsplit]
  rw[Finset.sum_subset hsub (fun α _ hnot=>by
   have h0:P.coeff α=0:=by
    by_contra hne
    have hmem:α∈P.support:=MvPolynomial.mem_support_iff.mpr hne
    have h01:α 0+α 1=2:=by
     rcases Finset.mem_insert.mp ‹_› with rfl | h'
     · simp[e20]
     · rcases Finset.mem_insert.mp h' with rfl | h''
       · simp[e11]
       · rw[Finset.mem_singleton.mp h''];simp[e02]
    exact hnot (Finset.mem_filter.mpr ⟨hmem,h01⟩)
   simp[h0])]
  have hne1:e20≠e11:=fun h=>by have:=congrArg (fun f:Fin 5 →₀ ℕ=>f 0) h;simp[e20,e11] at this
  have hne2:e20≠e02:=fun h=>by have:=congrArg (fun f:Fin 5 →₀ ℕ=>f 0) h;simp[e20,e02] at this
  have hne3:e11≠e02:=fun h=>by have:=congrArg (fun f:Fin 5 →₀ ℕ=>f 0) h;simp[e11,e02] at this
  rw[Finset.sum_insert (by simp[hne1,hne2]),Finset.sum_insert (by simp[hne3]),Finset.sum_singleton]
  simp only[e20,e11,e02,Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq, ↓reduceIte,
   add_zero,zero_add,pow_zero,pow_one,mul_one];ring
 refine⟨qN.coeff 1,qN.coeff 0,fun N=> ?_⟩
 rw[←hqN_ev N,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqN_deg),Finset.sum_range_succ,
  Finset.sum_range_succ,Finset.sum_range_one,hqN_c2]
 simp only[pow_zero,pow_one,mul_one];ring
theorem mixedDeg4_surf_indep{S:Ideal Poly4}(hdim:DimLE4 S 2)
  {c0 c1 p1 p2:Class4}(hc0:Chamber4 c0.1)(hc1:Chamber4 c1.1)
  (hp1:Chamber4 p1.1)(hp2:Chamber4 p2.1)
  (hcov:leClass4 unitClass4 (addClass4 p1 p2)):
  mixedDeg4 ![c0,c1,unitClass4,unitClass4] S {0,1} =
   mixedDeg4 ![p1,p2,c0,c1] S {2,3}:=by
 let e:Fin 4 ≃ Fin 4:=
  { toFun:= ![2,3,0,1]
    invFun:= ![2,3,0,1]
    left_inv:=fun i=>by fin_cases i<;>rfl
    right_inv:=fun i=>by fin_cases i<;>rfl }
 have hswap:mixedDeg4 ![p1,p2,c0,c1] S {2,3}=mixedDeg4 ![c0,c1,p1,p2] S {0,1}:=by
  have hcomp:(![p1,p2,c0,c1]:Fin 4→ Class4) ∘ e= ![c0,c1,p1,p2]:=by
   funext i;fin_cases i<;>rfl
  have himg:({2,3}:Finset (Fin 4)).map e.symm.toEmbedding={0,1}:=by decide
  have h:=mixedDeg4_comp_equiv e ![p1,p2,c0,c1] S {2,3}
  rw[hcomp,himg] at h;exact h.symm
 rw[hswap]
 let cs0:Fin 4→ Class4:= ![c0,c1,unitClass4,unitClass4]
 let cs1:Fin 4→ Class4:= ![c0,c1,p1,p2]
 have hch0:∀i,Chamber4 (cs0 i).1:=fun i=>by
  fin_cases i<;>first | exact hc0 | exact hc1 | exact chamber4_unit
 have hch1:∀i,Chamber4 (cs1 i).1:=fun i=>by
  fin_cases i<;>first | exact hc0 | exact hc1 | exact hp1 | exact hp2
 have hex_poly:∀(cs:Fin 4→ Class4),
   ∃(P:MvPolynomial (Fin 5) ℚ) (N0:ℕ),
    P.totalDegree≤2 ∧
    mixedDeg4 cs S {0,1}=P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)/4 ∧
    ∀t:Grade,(∀i,N0≤t i) →
     P.eval (fun i=>(t i:ℚ)) =
      (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs) t)).map
       (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap):ℚ):=fun cs=>by
  obtain⟨P,_,hp,_,_⟩:=K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
   (Low48BentCycle.Generator (family4 cs)) (Low48BentCycle.slot (family4 cs))
   (gradedIdeal (family4 cs) (ext5 S)) (gradedIdeal (family4 cs) (ext5 S))
   (gradedIdeal_homogeneous (family4 cs) (ext5 S))
   (gradedIdeal_homogeneous (family4 cs) (ext5 S)) le_rfl
  have hdiag (t:Grade) (_:∀j,0<t j) (n:ℕ):=
   diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t n
  have hP_deg:P.totalDegree≤2:=
   Low48BentCycle.gradedIdeal_degree_le (family4 cs) (ext5 S) hdim hp hdiag
  obtain⟨N0,hN0⟩:=hp
  have hmd_eq:mixedDeg4 cs S {0,1}=P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)/4:=by
   unfold mixedDeg4
   rw[Low48BentCycle.mixedDegree_eq (family4 cs) (ext5 S) _ ⟨N0,hN0⟩ hdiag]
   have hcard:(({0,1}:Finset (Fin 4)).image Fin.castSucc).card=2:=by decide
   have hsq:K1_13_6_2_4_1.squarefree (({0,1}:Finset (Fin 4)).image Fin.castSucc) =
     Finsupp.single 0 1+Finsupp.single 1 1:=by
    have himg:(({0,1}:Finset (Fin 4)).image Fin.castSucc)=({0,1}:Finset (Fin 5)):=by decide
    rw[himg,K1_13_6_2_4_1.squarefree,Finset.sum_pair (by decide)];rfl
   rw[hcard,hsq];norm_num
  refine⟨P,N0,hP_deg,hmd_eq,fun t ht=> ?_⟩
  rw[hN0 t ht]
  have h1:=diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t 1
  rw[one_smul] at h1
  have haff:=K1_13_6_2_4_1_2.quotient_image_finrank
   (MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1)
   (diagonalIdeal (family4 cs) (ext5 S) t) (ext5 S)
   (MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) t)) le_rfl (fun _ _ h=>h)
  have hzero_d:(0:Exponent)∈diagonalExponents (family4 cs) t:=
   ⟨fun _ _=>0,fun i _=>zero_mem_family4 cs i,by simp⟩
  have himg:=K1_13_6_2_4_1_2.affine_image (diagonalExponents (family4 cs) t) hzero_d 1
  rw[one_smul] at himg
  change (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot (family4 cs)) (gradedIdeal (family4 cs) (ext5 S)) t:ℚ)=_
  rw[h1]
  change (Module.finrank GeoField
   ((MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1).map
    (Ideal.Quotient.mkₐ GeoField (diagonalIdeal (family4 cs) (ext5 S) t)).toLinearMap):ℚ)=_
  rw[haff,himg]
 obtain⟨P0,N0,hdeg0,hmd0,hev0⟩:=hex_poly cs0
 obtain⟨P1,N1,hdeg1,hmd1,hev1⟩:=hex_poly cs1
 let R:=addClass4 p1 p2
 let M:ℕ:=max (max R.1.1 (max R.1.2.2.2 R.2)) 1
 have hR_le:leClass4 R (scaleClass4 M unitClass4):=by
  have hchR:Chamber4 R.1:=chamber4_add hp1 hp2
  have h1:=hchR.1;have h2:=hchR.2.1;have h3:=hchR.2.2.1;have h4:=hchR.2.2.2
  simp only[leClass4,leCap4,scaleClass4,scaleCap4,unitClass4,unitCap4,M]
  omega
 let B0:ℕ:=max (max N0 N1) 1
 have hray_eq:∀k:ℕ,1≤k →
   P0.coeff (Finsupp.single 0 2)+P0.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
    P0.coeff (Finsupp.single 1 2)*(k:ℚ)^2 =
   P1.coeff (Finsupp.single 0 2)+P1.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
    P1.coeff (Finsupp.single 1 2)*(k:ℚ)^2:=fun k hk=>by
  apply le_antisymm
  · obtain⟨b0,d0,hq0⟩:=eval_quad_ray P0 hdeg0 k B0
    obtain⟨b1,d1,hq1⟩:=eval_quad_ray P1 hdeg1 k (2*B0)
    apply quad_coeff2_le_of_eventually_le (b0:=b0) (c0:=d0) (b1:=b1) (c1:=d1) (N0:=B0)
    intro N hN
    rw[←hq0 N, ←hq1 N]
    let t0:=grade5' N (k*N) B0 B0 B0
    let t1:=grade5' N (k*N) (2*B0) (2*B0) (2*B0)
    have hB0_N0:N0≤B0:=(le_max_left N0 N1).trans (le_max_left _ 1)
    have hB0_N1:N1≤B0:=(le_max_right N0 N1).trans (le_max_left _ 1)
    have ht0:∀i,N0≤t0 i:=fun i=>by
     fin_cases i
     · change N0≤N;omega
     · change N0≤k*N;nlinarith
     · change N0≤B0;omega
     · change N0≤B0;omega
     · change N0≤B0;omega
    have ht1:∀i,N1≤t1 i:=fun i=>by
     fin_cases i
     · change N1≤N;omega
     · change N1≤k*N;nlinarith
     · change N1≤2*B0;omega
     · change N1≤2*B0;omega
     · change N1≤2*B0;omega
    rw[hev0 t0 ht0,hev1 t1 ht1]
    exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4=>by
     rw[diagonalExponents_family4' cs0 hch0 t0] at hm
     rw[diagonalExponents_family4' cs1 hch1 t1]
     have hm0:=m4_zero_of_mem_support4Cap5_add_last' hm hm4
     have hle_sum:leClass4 (scaleClass4 2 (sumClass4 cs0 fun i=>t0 i.castSucc))
       (scaleClass4 2 (sumClass4 cs1 fun i=>t1 i.castSucc)):=by
      have h1:=hcov.1.1;have h2:=hcov.1.2.1;have h3:=hcov.1.2.2.1
      have h4:=hcov.1.2.2.2;have h5:=hcov.2
      simp only[addClass4,addCap4,unitClass4,unitCap4] at h1 h2 h3 h4 h5
      simp only[leClass4,leCap4,scaleClass4,scaleCap4,sumClass4,Fin.sum_univ_four,
       cs0,cs1,t0,t1,unitClass4,unitCap4,Matrix.cons_val_zero,Matrix.cons_val_one,
       Matrix.cons_val,grade5'_cs0,grade5'_cs1,grade5'_cs2,grade5'_cs3]
      refine⟨⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩,by nlinarith⟩
     simpa using Set.add_mem_add (Koala7014.Bezout4Cap.na5H hle_sum hm0)
      (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
  · obtain⟨b1,d1,hq1⟩:=eval_quad_ray P1 hdeg1 k B0
    obtain⟨b0,d0,hq0⟩:=eval_quad_ray P0 hdeg0 k (M*B0)
    apply quad_coeff2_le_of_eventually_le (b0:=b1) (c0:=d1) (b1:=b0) (c1:=d0) (N0:=B0)
    intro N hN
    rw[←hq1 N, ←hq0 N]
    let t1:=grade5' N (k*N) B0 B0 B0
    let t0:=grade5' N (k*N) (M*B0) (M*B0) (M*B0)
    have hM1:1≤M:=le_max_right _ 1
    have hB0_N0:N0≤B0:=(le_max_left N0 N1).trans (le_max_left _ 1)
    have hB0_N1:N1≤B0:=(le_max_right N0 N1).trans (le_max_left _ 1)
    have ht1:∀i,N1≤t1 i:=fun i=>by
     fin_cases i
     · change N1≤N;omega
     · change N1≤k*N;nlinarith
     · change N1≤B0;omega
     · change N1≤B0;omega
     · change N1≤B0;omega
    have ht0:∀i,N0≤t0 i:=fun i=>by
     fin_cases i
     · change N0≤N;omega
     · change N0≤k*N;nlinarith
     · change N0≤M*B0;nlinarith
     · change N0≤M*B0;nlinarith
     · change N0≤M*B0;nlinarith
    rw[hev1 t1 ht1,hev0 t0 ht0]
    exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4=>by
     rw[diagonalExponents_family4' cs1 hch1 t1] at hm
     rw[diagonalExponents_family4' cs0 hch0 t0]
     have hm0:=m4_zero_of_mem_support4Cap5_add_last' hm hm4
     have hle_sum:leClass4 (scaleClass4 2 (sumClass4 cs1 fun i=>t1 i.castSucc))
       (scaleClass4 2 (sumClass4 cs0 fun i=>t0 i.castSucc)):=by
      have h1:=hR_le.1.1;have h2:=hR_le.1.2.1;have h3:=hR_le.1.2.2.1
      have h4:=hR_le.1.2.2.2;have h5:=hR_le.2
      simp only[R,addClass4,addCap4,scaleClass4,scaleCap4,unitClass4,unitCap4] at h1 h2 h3 h4 h5
      simp only[leClass4,leCap4,scaleClass4,scaleCap4,sumClass4,Fin.sum_univ_four,
       cs0,cs1,t0,t1,unitClass4,unitCap4,Matrix.cons_val_zero,Matrix.cons_val_one,
       Matrix.cons_val,grade5'_cs0,grade5'_cs1,grade5'_cs2,grade5'_cs3]
      refine⟨⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩,by nlinarith⟩
     simpa using Set.add_mem_add (Koala7014.Bezout4Cap.na5H hle_sum hm0)
      (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
 have h1:=hray_eq 1 (by decide)
 have h2:=hray_eq 2 (by decide)
 have h3:=hray_eq 3 (by decide)
 rw[hmd0,hmd1]
 push_cast at h1 h2 h3
 linarith
private lemma lengthAt4_pow_ge{P1 P2:Poly4}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  {S:Ideal Poly4}(hmin:(Ideal.span {P1,P2}).IsMinimalPrime S)
  (w:ℕ)(h1:(w:ℕ∞)≤LengthAt4 (Ideal.span {P1,P2}) S hmin.isPrime):
  ∀N:ℕ,((N*w:ℕ):ℕ∞)≤LengthAt4 (Ideal.span {P1,P2^N}) S hmin.isPrime:=by
 have hP1_prime:(Ideal.span {P1}).IsPrime:=
  (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
 have hP2_not:P2∉Ideal.span {P1}:=fun h=>hndvd (Ideal.mem_span_singleton.mp h)
 intro N
 induction N with
 | zero=>simp
 | succ k ih=>
  have:=hmin.isPrime
  let A:=Localization.AtPrime S
  let f:Poly4 →+* A:=algebraMap Poly4 A
  have ha:∀x:Poly4,x*P2^k∈Ideal.span {P1,P2^(k+1)}↔x∈Ideal.span {P1,P2}:=fun x=>by
   constructor
   · intro hx
     rw[Ideal.mem_span_pair] at hx ⊢
     obtain⟨u,v,huv⟩:=hx
     have hmem1:(x-v*P2)*P2^k∈Ideal.span {P1}:=by
      rw[Ideal.mem_span_singleton]
      refine⟨u, ?_⟩
      rw[pow_succ'] at huv
      linear_combination -huv
     have hpow_not:P2^k∉Ideal.span {P1}:=fun hp=>hP2_not (hP1_prime.mem_of_pow_mem k hp)
     have hsub:x-v*P2∈Ideal.span {P1}:=(hP1_prime.mem_or_mem hmem1).resolve_right hpow_not
     obtain⟨w,hw⟩:=Ideal.mem_span_singleton.mp hsub
     exact⟨w,v,by linear_combination -hw⟩
   · intro hx
     rw[Ideal.mem_span_pair] at hx ⊢
     obtain⟨u,v,huv⟩:=hx
     refine⟨u*P2^k,v, ?_⟩
     rw[pow_succ']
     linear_combination huv*P2^k
  have hsup:Ideal.span {P1,P2^(k+1)}⊔Ideal.span {P2^k}=Ideal.span {P1,P2^k}:=by
   apply le_antisymm
   · refine sup_le ?_ ?_
     · rw[Ideal.span_le];rintro g (rfl | rfl)
       · exact Ideal.subset_span (by simp)
       · rw[pow_succ'];exact Ideal.mul_mem_left _ P2 (Ideal.subset_span (by simp))
     · rw[Ideal.span_singleton_le_iff_mem];exact Ideal.subset_span (by simp)
   · rw[Ideal.span_le];rintro g (rfl | rfl)
     · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
     · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hf:=K1_13_7_6_1.length_factor (K1_13_7_6_1.factor_localizes (S:=A) S.primeCompl ha)
  have hlen_eq:LengthAt4 (Ideal.span {P1,P2^(k+1)}) S hmin.isPrime =
    LengthAt4 (Ideal.span {P1,P2}) S hmin.isPrime +
    LengthAt4 (Ideal.span {P1,P2^k}) S hmin.isPrime:=by
   change Module.length A (A ⧸ (Ideal.span {P1,P2^(k+1)}).map f) =
    Module.length A (A ⧸ (Ideal.span {P1,P2}).map f) +
    Module.length A (A ⧸ (Ideal.span {P1,P2^k}).map f)
   rw[←hsup,Ideal.map_sup]
   rw[Ideal.map_span f {P2^k},Set.image_singleton]
   exact hf
  rw[hlen_eq,Nat.succ_mul,Nat.cast_add,add_comm]
  exact add_le_add h1 ih
lemma sum_surfs_weighted{x y E0 E1:Class4}
  (hx:Chamber4 x.1)(hy:Chamber4 y.1)(hE0:Chamber4 E0.1)(hE1:Chamber4 E1.1)
  {P1 P2:Poly4}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  (hP1_cap:HasCap4 P1 x)(hP2_cap:HasCap4 P2 y)
  (Surfs:Finset (Ideal Poly4))
  (hSurfs:∀S∈Surfs,(Ideal.span {P1,P2}).IsMinimalPrime S)
  (W:Ideal Poly4→ℕ)
  (hw:∀S, ∀hS:S∈Surfs,
   (W S:ℕ∞)≤LengthAt4 (Ideal.span {P1,P2}) S (hSurfs S hS).isPrime):
  ∑S∈Surfs,(W S:ℚ)*mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}≤(I4 x y E0 E1:ℚ):=by
 have hP1_prime:(Ideal.span {P1}).IsPrime:=
  (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
 have hP2_not:P2∉Ideal.span {P1}:=fun h=>hndvd (Ideal.mem_span_singleton.mp h)
 have hdim_P1:DimLE4 (Ideal.span {P1}) 3:=by
  have hr:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
  simpa using dimLE4_after_section hr dimLE4_bot
 have hstepN:∀N:ℕ,1≤N →
   (N:ℚ)*(∑S∈Surfs,(W S:ℚ)*mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}) ≤
    (N:ℚ)*(I4 x y E0 E1:ℚ)+(I4 x unitClass4 E0 E1:ℚ):=fun N hN=>by
  let yN:Class4:=addClass4 (scaleClass4 N y) unitClass4
  have hyN_ch:Chamber4 yN.1:=chamber4_add (chamber4_scale hy N) chamber4_unit
  have hcov_yN:leClass4 unitClass4 yN:=by
   simp only[yN,leClass4,leCap4,addClass4,addCap4,scaleClass4,scaleCap4,unitClass4,unitCap4];omega
  have hcov_xyN:leClass4 unitClass4 (addClass4 x yN):=by
   have h1:=hcov_yN.1.1;have h2:=hcov_yN.1.2.1;have h3:=hcov_yN.1.2.2.1
   have h4:=hcov_yN.1.2.2.2;have h5:=hcov_yN.2
   simp only[leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4] at h1 h2 h3 h4 h5 ⊢;omega
  let cs:Fin 4→ Class4:= ![x,yN,E0,E1]
  have hcov_cs:CoversCoords4 cs:=coversCoords4_of_unit (i:=1) hcov_yN
  have hch_cs:∀i,Chamber4 (cs i).1:=fun i=>by
   fin_cases i<;>first | exact hx | exact hyN_ch | exact hE0 | exact hE1
  have hP2N_not:P2^N∉Ideal.span {P1}:=fun hp=>hP2_not (hP1_prime.mem_of_pow_mem N hp)
  have hspan_eq:Ideal.span {P1,P2^N}=Ideal.span {P1}⊔Ideal.span {P2^N}:=by
   rw[Ideal.span_insert,sup_comm]
  have hdim_12N:DimLE4 (Ideal.span {P1,P2^N}) 2:=by
   rw[hspan_eq]
   have hr:IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2^N)):=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
   exact dimLE4_after_section hr hdim_P1
  have hmin_iff:∀Q:Ideal Poly4,Q.IsPrime →
    (Ideal.span {P1,P2^N}≤Q↔Ideal.span {P1,P2}≤Q):=fun Q hQ=>by
   simp only[Ideal.span_le,Set.subset_def,Set.mem_insert_iff,Set.mem_singleton_iff,forall_eq_or_imp,forall_eq]
   exact⟨fun ⟨h1,h2⟩=>⟨h1,hQ.mem_of_pow_mem N h2⟩,fun ⟨h1,h2⟩=>⟨h1,Q.pow_mem_of_mem h2 N (by omega)⟩⟩
  have hSurfsN:∀S∈Surfs,(Ideal.span {P1,P2^N}).IsMinimalPrime S:=fun S hS=>by
   have hm:=hSurfs S hS
   refine⟨⟨hm.isPrime,(hmin_iff S hm.isPrime).mpr hm.le⟩,fun Q ⟨hQp,hQle⟩ hQS=>
    hm.2 ⟨hQp,(hmin_iff Q hQp).mp hQle⟩ hQS⟩
  have hsum_eq:(N:ℚ)*(∑S∈Surfs,(W S:ℚ)*mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}) =
    ∑S∈Surfs,((N*W S:ℕ):ℚ)*mixedDeg4 cs S {2,3}:=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun S hS=> ?_
   rw[Nat.cast_mul,mul_assoc]
   congr 1
   congr 1
   exact mixedDeg4_surf_indep (dimLE4_of_le (hSurfsN S hS).le hdim_12N) hE0 hE1 hx hyN_ch hcov_xyN
  rw[hsum_eq]
  have hstep1:=na8d hcov_cs (Ideal.span {P1,P2^N}) {2,3} (by simpa using hdim_12N)
   Surfs id (fun S=>N*W S) (Set.injOn_id _)
   (fun S hS=>⟨hSurfsN S hS,lengthAt4_pow_ge hP1_irr hndvd (hSurfs S hS) (W S) (hw S hS) N⟩)
  have hP2N_cap:HasCap4 (P2^N) yN:=by
   have hp:=hasCap4_pow hP2_cap N
   exact hasCap4_mono (by
    simp only[yN,leClass4,leCap4,addClass4,addCap4,scaleClass4,scaleCap4,unitClass4,unitCap4];omega) hp
  have hstep2:mixedDeg4 cs (Ideal.span {P1,P2^N}) {2,3}≤ mixedDeg4 cs (Ideal.span {P1}) {1,2,3}:=by
   rw[hspan_eq]
   have hr:IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2^N)):=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
   simpa[show insert (1:Fin 4) ({2,3}:Finset (Fin 4))={1,2,3} by decide] using
    naZ1 cs (Ideal.span {P1}) {2,3} 1 (by decide) (by simpa using hdim_P1) (P2^N) (by simpa[cs] using hP2N_cap) hr
  have hstep3:mixedDeg4 cs (Ideal.span {P1}) {1,2,3}≤ mixedDeg4 cs ⊥ {0,1,2,3}:=by
   have hr:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1):=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
   simpa[show insert (0:Fin 4) ({1,2,3}:Finset (Fin 4))={0,1,2,3} by decide] using
    naZ1 cs ⊥ {1,2,3} 0 (by decide) (by simpa using dimLE4_bot) P1 (by simpa[cs] using hP1_cap) hr
  have hbot:mixedDeg4 cs ⊥ {0,1,2,3}=(I4 x yN E0 E1:ℚ):=by
   simpa[cs,show({0,1,2,3}:Finset (Fin 4))=Finset.univ by decide] using na65 cs hch_cs
  have hI4_lin:(I4 x yN E0 E1:ℚ)=(N:ℚ)*(I4 x y E0 E1:ℚ)+(I4 x unitClass4 E0 E1:ℚ):=by
   have hZ:I4 x yN E0 E1=(N:ℤ)*I4 x y E0 E1+I4 x unitClass4 E0 E1:=by
    rw[na1M x yN,I4_add_left,I4_scale_left,na1M y x,na1M unitClass4 x]
   exact_mod_cast hZ
  dsimp only[id] at hstep1
  linarith [hstep1,hstep2,hstep3,hbot,hI4_lin]
 by_contra hgt;push Not at hgt
 set S_val:= ∑S∈Surfs,(W S:ℚ)*mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}
 set diff:=S_val-(I4 x y E0 E1:ℚ)
 have hdiff_pos:0<diff:=sub_pos.mpr hgt
 obtain⟨N0,hN0⟩:=exists_nat_gt ((I4 x unitClass4 E0 E1:ℚ)/diff)
 let N:=max N0 1
 have hN_pos:(0:ℚ)<(N:ℚ):=by exact_mod_cast le_max_right N0 1
 have hN_gt:(I4 x unitClass4 E0 E1:ℚ)/diff<(N:ℚ):=
  hN0.trans_le (by exact_mod_cast le_max_left N0 1)
 have hmul:(I4 x unitClass4 E0 E1:ℚ)<(N:ℚ)*diff:=by
  have:=(div_lt_iff₀ hdiff_pos).mp hN_gt;linarith
 have hbd:=hstepN N (le_max_right N0 1)
 dsimp only[S_val,diff] at hmul
 linarith
lemma sum_surfs_mixedDeg4_le_I4{x y E0 E1:Class4}
  (hx:Chamber4 x.1)(hy:Chamber4 y.1)(hE0:Chamber4 E0.1)(hE1:Chamber4 E1.1)
  {P1 P2:Poly4}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  (hP1_cap:HasCap4 P1 x)(hP2_cap:HasCap4 P2 y)
  (Surfs:Finset (Ideal Poly4))
  (hSurfs:∀S∈Surfs,(Ideal.span {P1,P2}).IsMinimalPrime S):
  ∑S∈Surfs,mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1}≤(I4 x y E0 E1:ℚ):=by
 simpa using sum_surfs_weighted hx hy hE0 hE1 hP1_irr hndvd hP1_cap hP2_cap
  Surfs hSurfs (fun _=>1) (fun S hS=>by simpa using one_le_lengthAt4 (hSurfs S hS))
lemma minimalPrime_pair_dim2{P1 P2:Poly4}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  {S:Ideal Poly4}(hmin:(Ideal.span {P1,P2}).IsMinimalPrime S):
  DimLE4 S 2∧ ¬ DimLE4 S 1:=by
 have hP1_prime:(Ideal.span {P1}).IsPrime:=
  (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
 have hP2_not:P2∉Ideal.span {P1}:=fun h=>hndvd (Ideal.mem_span_singleton.mp h)
 have hdeg0:(MvPolynomial.affineHilbertPolynomial (ext5 (⊥ : Ideal Poly4))).natDegree=4:=by
  rw[Koala7000.StaticDiff.natDegree_affineHilbertPolynomial_ext5_eq,
   MvPolynomial.natDegree_affineHilbertPolynomial_bot]
  simp
 have hmin1:((⊥ : Ideal Poly4)⊔Ideal.span {P1}).IsMinimalPrime (Ideal.span {P1}):=by
  rw[bot_sup_eq]
  exact⟨⟨hP1_prime,le_rfl⟩,fun _ hQ _=>hQ.2⟩
 have hbot_prime:(⊥ : Ideal Poly4).IsPrime:=
  ⟨by simp,fun {a b} h=>by simpa using mul_eq_zero.mp (by simpa using h)⟩
 have hdeg1:=natDegree_ext5_principalCut hbot_prime
  (by simpa using hP1_irr.ne_zero:P1∉(⊥ : Ideal Poly4)) hmin1
 have hspan_eq:Ideal.span {P1,P2}=Ideal.span {P1}⊔Ideal.span {P2}:=by
  rw[Ideal.span_insert,sup_comm]
 rw[hspan_eq] at hmin
 have hdeg2:=natDegree_ext5_principalCut hP1_prime hP2_not hmin
 have hdegS:(MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree=2:=by omega
 rw[dimLE4_iff_hilbert_le hmin.isPrime.ne_top,dimLE4_iff_hilbert_le hmin.isPrime.ne_top]
 omega
lemma minimalPrime_surfCut_dim1{S C:Ideal Poly4}(hP:S.IsPrime)(hdim2:DimLE4 S 2)
  (hnd1:¬ DimLE4 S 1){D:Poly4}(hprop:D∉S)
  (hmin:(S⊔Ideal.span {D}).IsMinimalPrime C):
  DimLE4 C 1∧ ¬ DimLE4 C 0:=by
 have hdegS:(MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree=2:=by
  rw[dimLE4_iff_hilbert_le hP.ne_top] at hdim2 hnd1;omega
 have hdegC:=natDegree_ext5_principalCut hP hprop hmin
 rw[dimLE4_iff_hilbert_le hmin.isPrime.ne_top,dimLE4_iff_hilbert_le hmin.isPrime.ne_top]
 omega
end
end Koala7014.CascadePair
end
section
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop.Pole
noncomputable section
open MvPolynomial Finset
open scoped Classical Pointwise
abbrev J(R:Type*) [CommRing R]:=MvPolynomial (Fin 3) R
abbrev Exp:=Fin 3 →₀ ℕ
def wt(e:Exp):ℕ:=e 0+2*e 1+3*e 2
def idx(e:Exp):ℕ:=e 1+2*e 2
variable{R:Type*} [CommRing R]
def small(P:J R)(n:ℕ):Prop:= ∀e∈P.support,wt e≤n
theorem mon_eq(e:Exp)(c:R):
  monomial e c=C c*MvPolynomial.X 0^e 0*MvPolynomial.X 1^e 1*MvPolynomial.X 2^e 2:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_three]
 ring
theorem small_add{P Q:J R}{n:ℕ}(hp:small P n)(hq:small Q n):small (P+Q) n:=by
 intro e he
 rcases mem_union.mp (support_add he) with h | h
 · exact hp _ h
 · exact hq _ h
theorem small_mul{P Q:J R}{n m:ℕ}(hp:small P n)(hq:small Q m):
  small (P*Q) (n+m):=by
 intro e he
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ he)
 have ha':=hp _ ha
 have hb':=hq _ hb
 simp only[wt,Finsupp.add_apply] at ha' hb' ⊢
 omega
theorem small_c(c:R)(n:ℕ):small (C c) n:=by
 intro e he
 have he':e=0:=mem_singleton.mp (support_monomial_subset he)
 simp[he',wt]
theorem small_cx(c:R)(i:Fin 3)(n:ℕ)(h:i.val+1≤n):
  small (C c*MvPolynomial.X i) n:=by
 intro e he
 rw[MvPolynomial.X,C_mul_monomial] at he
 have he':e=Finsupp.single i 1:=mem_singleton.mp (support_monomial_subset he)
 subst e
 fin_cases i<;>simp[wt] at h ⊢<;>omega
theorem small_pow{P:J R}{n:ℕ}(h:small P n)(m:ℕ):
  small (P^m) (n*m):=by
 induction m with
 | zero=>simpa using small_c (1:R) 0
 | succ m ih=>
  rw[pow_succ,Nat.mul_succ]
  exact small_mul ih h
def transform(H A B G D E:R):Fin 3→J R:=
 ![C H*MvPolynomial.X 0+C G,
  C H*MvPolynomial.X 1+C A*MvPolynomial.X 0+C D,
  C H*MvPolynomial.X 2+C A*MvPolynomial.X 1+C B*MvPolynomial.X 0+C E]
def fwd(H A B G D E:R):J R →+* J R:=
 eval₂Hom C (transform H A B G D E)
theorem fwd_small(H A B G D E:R){P:J R}{L:ℕ}(hP:small P L):
  small (fwd H A B G D E P) L:=by
 have h0:small (transform H A B G D E 0) 1:=
  small_add (small_cx _ 0 1 (by decide)) (small_c _ _)
 have h1:small (transform H A B G D E 1) 2:=
  small_add (small_add (small_cx _ 1 2 (by decide)) (small_cx _ 0 2 (by decide))) (small_c _ _)
 have h2:small (transform H A B G D E 2) 3:=
  small_add (small_add (small_add (small_cx _ 2 3 (by decide))
   (small_cx _ 1 3 (by decide))) (small_cx _ 0 3 (by decide))) (small_c _ _)
 rw[P.as_sum,map_sum]
 intro e he
 obtain⟨x,hx,hx'⟩:=mem_biUnion.mp (support_sum he)
 simp only[mon_eq,fwd,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X'] at hx'
 have hm:=small_mul (small_mul (small_mul (small_c (P.coeff x) 0)
   (small_pow h0 (x 0))) (small_pow h1 (x 1))) (small_pow h2 (x 2))
 have h:=hm e hx'
 have hxl:=hP _ hx
 unfold wt at hxl
 omega
end
end Atlas71.Crop.Pole
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDonor71 -/
/-! Improve the Pluecker loss in the rank estimate by translating the
threshold in the dual bound. The displacement can be chosen after computing
the ordinary table. No new table of polynomial sums is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section
namespace Koala7054.Columns.Offset
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k j:ℕ}
def due(D w q k j:ℕ)(i:ℕ×ℕ):ℤ:=
  ((q:ℤ)-((k-(w-j):ℕ):ℤ))*(saving D w q k i:ℤ) +
   ((k-(w-j)-q:ℕ):ℤ)*(activeCol D w k i:ℤ)
lemma front(j:ℕ){i:ℕ×ℕ}(hq:q≤D)(hi:i∈layer q w):
  ∑k∈range (w+(D+w)),((q:ℤ)-((k-(w-j):ℕ):ℤ))*(saving D w q k i:ℤ) =
   (q:ℤ)*q-((∑k∈range (w+(D+w)-depth i),((k-(w-j):ℕ):ℤ)) -
    ∑k∈range (w+(D+w)-depth i-q),((k-(w-j):ℕ):ℤ)):=by
 have hi':depth i≤w:=(layer_mem.mp hi).2.2
 have he:
   ((range (w+(D+w))).filter (fun k=>k+depth i<w+(D+w)∧w+(D+w)≤k+depth i+q)) =
    Ico (w+(D+w)-depth i-q) (w+(D+w)-depth i):=by
  ext k
  simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
 simp only[saving,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero,
  ←Finset.sum_filter,he]
 rw[Finset.sum_sub_distrib,sum_const,Finset.sum_Ico_eq_sub _ (by omega)]
 rw[Nat.card_Ico,show w+(D+w)-depth i-(w+(D+w)-depth i-q)=q by omega]
 simp
lemma back(j:ℕ)(i:ℕ×ℕ):
  (∑k∈range (w+(D+w)),((k-(w-j)-q:ℕ):ℤ)*(activeCol D w k i:ℤ)) ≤
   ∑k∈range (w+(D+w)-depth i),((k-(w-j+q):ℕ):ℤ):=by
 have he:(range (w+(D+w))).filter (fun k=>k+depth i<w+(D+w)) =
   range (w+(D+w)-depth i):=by
  ext k
  simp only[mem_filter,mem_range];omega
 rw[←he,sum_filter]
 refine sum_le_sum fun k _=> ?_
 unfold activeCol
 rw[Nat.sub_sub]
 by_cases h:k+depth i<w+(D+w)
 · rw[ite_eq_left h]
   split
   · simp
   simp
 simp only[h,and_false,ite_false,Nat.cast_zero,mul_zero,le_refl]
def correction(D w j q r:ℕ):ℤ:=
 j*((2:ℤ)*(2*q+r-D-w)+1-j)
lemma payment{i:ℕ×ℕ}(hj:j≤w)(hq:q≤D)(hi:i∈layer q w):
  2*(∑k∈range (w+(D+w)),due D w q k j i) ≤
   price D w q (depth i)-correction D w j q (depth i):=by
 have hr:depth i≤w:=(layer_mem.mp hi).2.2
 unfold due price correction
 rw[Finset.sum_add_distrib,front j hq hi]
 refine(mul_le_mul_of_nonneg_left (add_le_add_right (back (D:=D) (w:=w) (q:=q) j i) _)
  (by decide:(0:ℤ)≤2)).trans_eq ?_
 rw[mul_add,mul_sub,mul_sub,tail_sum,tail_sum,tail_sum]
 have h1:((w+(D+w)-depth i-(w-j):ℕ):ℤ)=(D:ℤ)+w-depth i+j:=by omega
 have h2:((w+(D+w)-depth i-q-(w-j):ℕ):ℤ)=(D:ℤ)+w-depth i-q+j:=by omega
 have h3:((w+(D+w)-depth i-(w-j+q):ℕ):ℤ)=(D:ℤ)+w-depth i-q+j:=by omega
 rw[h1,h2,h3]
 ring
lemma total(D w j:ℕ):
  (∑q∈range (D+1), ∑i∈layer q w,correction D w j q (depth i)) =
  (j:ℤ)*(4*triDegreeSum D w w (w/2)+2*triIndexSum D w w (w/2) +
   (1-(j:ℤ)-2*D-2*w)*triCount D w w (w/2)):=by
 simp only[triDegreeSum,triCount,triIndexSum,Nat.cast_sum,Nat.cast_mul,
  ←layer_depth,←layer_card,Finset.mul_sum,←Finset.sum_add_distrib]
 refine sum_congr rfl fun q _=> ?_
 rw[show(fun i=>correction D w j q (depth i)) =
  (fun i=>(j:ℤ)*(4*q+1-j-2*D-2*w)+2*j*depth i) from
   funext fun i=>by unfold correction;ring]
 rw[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,←Finset.mul_sum]
 ring
variable{H a b:ℕ}
-- A lower sum for a power on the decreasing part of the support.
lemma dropSum(N d n m C:ℕ)(hd:N≤d*n)(hm:0< m)
  (step:∀x:ℕ,(x:ℤ)^m-((x-d:ℕ):ℤ)^m≤(C:ℤ)*x^(m-1)):
  (N:ℤ)^m≤C*∑i∈range n,((N-d*i:ℕ):ℤ)^(m-1):=by
 let f (i:ℕ):=((N-d*i:ℕ):ℤ)^m
 have h:(N:ℤ)^m= ∑i∈range n,(f i-f (i+1)):=by
  rw[sum_range_sub']
  simp[f,Nat.sub_eq_zero_of_le hd,hm.ne']
 rw[h,Finset.mul_sum]
 refine Finset.sum_le_sum fun i _=> ?_
 unfold f
 rw[Nat.mul_succ,←Nat.sub_sub]
 exact step _
lemma sumSq(n u:ℕ)(h:n≤u):
  (n:ℤ)^3≤3*∑q∈range u,((n-q:ℕ):ℤ)^2:=by
 simpa using dropSum n 1 u 3 3 (by omega) Dp (by
  intro x
  rcases x with _|x
  · norm_num
  simp only[Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.reduceSub,Nat.cast_ofNat]
  nlinarith [Int.natCast_nonneg x])
lemma sumCube(n u:ℕ)(h:n≤2*u):
  (n:ℤ)^4≤8*∑q∈range u,((n-2*q:ℕ):ℤ)^3:=by
 simpa using dropSum n 2 u 4 8 h Dp (by
  intro x
  by_cases hx:x<2
  · interval_cases x<;>norm_num
  obtain⟨y,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_gt hx)
  rw[Nat.add_sub_cancel_left]
  push_cast
  nlinarith [Int.natCast_nonneg y,sq_nonneg (y:ℤ)])
lemma sumFourth(n u:ℕ)(h:n≤3*u):
  (n:ℤ)^5≤15*∑q∈range u,((n-3*q:ℕ):ℤ)^4:=by
 simpa using dropSum n 3 u 5 15 h Dp (by
  intro x
  by_cases hx:x<3
  · interval_cases x<;>norm_num
  obtain⟨y,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_gt hx)
  rw[Nat.add_sub_cancel_left]
  push_cast
  nlinarith [Int.natCast_nonneg y,sq_nonneg (y:ℤ),show 0≤(y:ℤ)^3 from by positivity])
def extra(H q:ℕ)(i:ℕ×ℕ):ℤ:=((H-depth i-q:ℕ):ℤ)^2
lemma stripReverse(w:ℕ)(f:ℕ→ℕ→ℤ):
  (∑a∈range (w+1), ∑b∈range (radius w a+1),f a b) =
   ∑b∈range (w/2+1), ∑a∈Ico b (w-b+1),f a b:=by
 have h₁ (a:ℕ):range (radius w a+1) =
   (range (w/2+1)).filter (fun b=>b≤a∧b≤w-a):=by
  ext b
  simp only[mem_range,mem_filter,radius]
  omega
 simp only[h₁,sum_filter]
 rw[Finset.sum_comm]
 refine Finset.sum_congr rfl fun b hb=> ?_
 rw[←sum_filter]
 have he:(range (w+1)).filter (fun a=>b≤a∧b≤w-a)=Ico b (w-b+1):=by
  ext a
  simp only[mem_range,mem_filter,mem_Ico]
  omega
 rw[he]
lemma tapered(hD:H≤D)(hW:2*H≤3*w):
  (H:ℤ)^5≤360*∑q∈range (D+1), ∑i∈layer q w,extra H q i:=by
 rw[strip_sum,stripReverse,show(360:ℤ)=15*(8*3) by decide,mul_assoc]
 refine(sumFourth H (w/2+1) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ Dp)
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun b hb=> ?_
 rw[mem_range] at hb
 rw[sum_Ico_eq_sum_range,mul_assoc]
 refine(sumCube (H-3*b) (w-b+1-b) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ Dp)
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun r _=> ?_
 rw[sum_Ico_eq_sum_range]
 refine(sumSq (H-3*b-2*r) (D+1-(b+r)) (by omega)).trans_eq ?_
 congr 1
 refine Finset.sum_congr rfl fun q _=> ?_
 unfold extra depth
 dsimp
 rw[show H-3*b-2*r-q=H-(b+r+b)-(b+r+q) by omega]
/-- Whenever the translated threshold exceeds D, using D instead removes
the excess payment on every active column which is not a saving. -/
def rebate(D w q k j:ℕ)(i:ℕ×ℕ):ℤ:=
 if k+depth i+q<w+(D+w) then ((k-(w-j)-D:ℕ):ℤ) else 0
lemma ceilingDual(hw:w≤D)(k j:ℕ):
  (gradeG D w w (w/2) (D+w) 0 k:ℤ) ≤
   ∑q∈range (D+1), ∑i∈layer q w,(due D w q k j i-rebate D w q k j i):=by
 have h:=Int.ofNat_le.mpr (grade_dual D w w (w/2) (D+w) 0 k (min D (k-(w-j))))
 rw[gradeU,gradeNum] at h
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h
 apply le_trans (le_sub_iff_add_le.mpr h)
 rw[Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
 apply Finset.sum_le_sum
 intro q hq
 rw[mem_range] at hq
 rw[residual (Nat.le_of_lt_succ hq),cols,Nat.cast_sum,Nat.cast_sum]
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
 refine Finset.sum_le_sum fun i _=> ?_
 unfold due rebate saving activeCol
 split_ifs<;>simp only[Nat.cast_zero,Nat.cast_one,mul_zero,mul_one]<;>omega
lemma clippedPay(hj:j≤w)(q:ℕ)(i:ℕ×ℕ):
  extra (w+j-1) q i≤2 * ∑k∈range (w+(D+w)),rebate D w q k j i:=by
 have he:(range (w+(D+w))).filter (fun k=>k+depth i+q<w+(D+w)) =
   range (w+(D+w)-depth i-q):=by
  ext k
  simp only[mem_filter,mem_range]
  omega
 unfold rebate extra
 simp only[show ∀a:ℕ,a-(w-j)-D=a-(w-j+D) from fun _=>by omega]
 rw[←Finset.sum_filter,he,tail_sum]
 rw[show w+(D+w)-depth i-q-(w-j+D)=w+j-depth i-q by omega]
 by_cases hh:w+j≤depth i+q
 · rw[show w+j-1-depth i-q=0 by omega,show w+j-depth i-q=0 by omega]
   norm_num
 rw[show w+j-depth i-q=w+j-1-depth i-q+1 by omega]
 push_cast
 nlinarith [Int.natCast_nonneg (w+j-1-depth i-q)]
lemma trimmed(hw:w≤D)(hj:2*j≤w)(hd:w+j≤D):
  720*(pluckerG D w w (w/2) (D+w) 0:ℤ) +
   360*j*(2*(table D w).degree+(table D w).income +
    (1-(j:ℤ)-2*D-2*w)*(table D w).count)+((w+j-1:ℕ):ℤ)^5≤30*(table D w).loss:=by
 have hb:2*(pluckerG D w w (w/2) (D+w) 0:ℤ) ≤
   ∑q∈range (D+1), ∑i∈layer q w,
    (price D w q (depth i)-correction D w j q (depth i)-extra (w+j-1) q i):=by
  unfold pluckerG
  rw[Nat.cast_sum]
  have ht:=Finset.sum_le_sum (s:=range (w+(D+w))) (fun k _=>ceilingDual hw k j)
  refine(mul_le_mul_of_nonneg_left ht (by decide:(0:ℤ)≤2)).trans ?_
  rw[Finset.sum_comm,Finset.mul_sum]
  refine sum_le_sum fun q hq=> ?_
  rw[Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi=> ?_
  rw[Finset.sum_sub_distrib,mul_sub]
  exact sub_le_sub (payment (by omega) (Nat.le_of_lt_succ (mem_range.mp hq)) hi) (clippedPay (by omega) q i)
 simp only[Finset.sum_sub_distrib] at hb
 rw[total] at hb
 rw[table_count,table_degree hw,table_income]
 have hprice:12*(∑q∈range (D+1), ∑i∈layer q w,price D w q (depth i)) =
   (table D w).loss:=by
  rw[strip_sum,Finset.mul_sum]
  simp only[table,tally_eq]
  exact Finset.sum_congr rfl fun a ha=>price_column ((Nat.le_of_lt_succ (mem_range.mp ha)).trans hw) w
 have htrim:=tapered (D:=D) (w:=w) (H:=w+j-1) (by omega) (by omega)
 linarith only[hb,hprice,htrim]
end Koala7054.Columns.Offset
end
namespace Atlas71.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3450000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
 polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
 residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
 hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
 physical2 evalSeedAt evalAt2 sourceHasse2 nam8
 seedCoeff_coeff_eq naE7 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
 triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
/- Dimension form of the two-pole estimate, adapted from the 70.59
two_donor argument. All coefficients of every section of the layer
contribute. No positivity assumption on the lower bound is required. -/
def balance(h S T k D w t u g f A B:ℕ):ℤ:=
 ((A+1:ℤ)*(B+1:ℤ) *
    (((S:ℤ)*T)*triCount D w t u-(k:ℤ)*triDegreeSum D w t u +
    triIndexSum D w t u-(Fintype.card I:ℤ)*triRank S D w t u) +
   (B+1:ℤ)*(h:ℤ)*((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g) +
   (A+1:ℤ)*(h:ℤ)*((B+1:ℤ)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f))
def impose{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)
  (word:I→ L)(S D w g f:ℕ):=
 physical2 word S⊓singleBlockPoleSliceSpace Crt 0 (D+w) g ⊓
  singleBlockPoleSliceSpace Crt 1 (D+w) f
set_option maxSynthPendingDepth 16 in
theorem physical_rank
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(Dpole:PoleData h)(Crt:CRTLift Dpole)
  (word:I→ L)(S T k D w t u g f A B:ℕ):
  balance h S T k D w t u g f A B ≤
   (Module.finrank L ↥(TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w)) ⊓
     impose Crt word S D w g f):ℤ):=by
 let Amb:=TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w))
 have⟨hfin_Amb,hdim_Amb⟩:=triWeightedAmbient_finite_and_finrank D w t u A B k (S*T+2*h*(D+w))
 have:Module.Finite L Amb:=hfin_Amb
 let U1:Submodule L Source2:=Amb⊓physical2 word S
 have hcodim1:=triPhysical_codim_le (S:=S) (triWeightedAmbient_le_rect D w t u A B k (S*T+2*h*(D+w))) word
 have:Module.Finite L U1:=Module.Finite.of_injective (Submodule.inclusion inf_le_left)
  (Submodule.inclusion_injective inf_le_left)
 have hU1_le:U1≤TriRectAmbient D w t u A B:=
  inf_le_left.trans (triWeightedAmbient_le_rect D w t u A B k (S*T+2*h*(D+w)))
 have hcodim2:=singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D+w) D w t u g A B hU1_le
 simp only[↓reduceIte] at hcodim2
 let U2:Submodule L Source2:=U1⊓singleBlockPoleSliceSpace Crt 0 (D+w) g
 have:Module.Finite L U2:=Module.Finite.of_injective (Submodule.inclusion inf_le_left)
  (Submodule.inclusion_injective inf_le_left)
 have hU2_le:U2≤TriRectAmbient D w t u A B:=inf_le_left.trans hU1_le
 have hcodim3:=singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D+w) D w t u f A B hU2_le
 simp only[Fin.one_eq_zero_iff,Nat.reduceEqDiff, ↓reduceIte] at hcodim3
 let U3:Submodule L Source2:=U2⊓singleBlockPoleSliceSpace Crt 1 (D+w) f
 have hsub (A g:ℕ):(((A+1)*(D+w)*triCount D w t u-((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
    ((A+1:ℤ)*(D+w)*triCount D w t u -
     ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=by
  set P0:=(A+1)*pluckerU D w t u (D+w) g
  set G0:=pluckerG D w t u (D+w) g
  set M0:=(A+1)*(D+w)*triCount D w t u
  have hbd:P0-G0≤M0:=by
   have h1:=simple_pole_kernel_finrank_ge L 0 A (D+w) D w t u g 0 1 0 one_ne_zero
   have⟨hfin_s,hdim_s⟩:=singleSeedSlice_finite_and_finrank L 0 A (D+w) D w t u
   have:=hfin_s
   exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  change ((M0-(P0-G0):ℕ):ℤ)≤_
  have hP0:(P0:ℤ)=(A+1:ℤ)*pluckerU D w t u (D+w) g:=by simp[P0]
  have hM0:(M0:ℤ)=(A+1:ℤ)*(D+w)*triCount D w t u:=by simp[M0]
  rw[←hP0, ←hM0];omega
 have hc1:(Module.finrank L Amb:ℤ) ≤
   (Fintype.card I:ℤ)*(((A+1:ℤ)*(B+1:ℤ))*triRank S D w t u)+(Module.finrank L U1:ℤ):=by
  exact_mod_cast hcodim1
 have hc2:(Module.finrank L U1:ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) +
   (Module.finrank L U2:ℤ):=by
  exact_mod_cast hcodim2
 have hc3:(Module.finrank L U2:ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) +
   (Module.finrank L U3:ℤ):=by
  exact_mod_cast hcodim3
 have h2:((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*((A+1:ℤ)*(D+w)*triCount D w t u -
    ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=
  mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
 have h3:((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*((B+1:ℤ)*(D+w)*triCount D w t u -
    ((B+1:ℤ)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f)):=
  mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
 have hdim_Amb':((A+1:ℤ)*(B+1:ℤ)) *
   (((S:ℤ)*T+2*(h:ℤ)*(D+w))*triCount D w t u -
    (k:ℤ)*triDegreeSum D w t u+triIndexSum D w t u)≤(Module.finrank L Amb:ℤ):=by
  push_cast at hdim_Amb
  exact hdim_Amb
 unfold balance impose
 rw[←inf_assoc,←inf_assoc]
 change _≤(Module.finrank L U3:ℤ)
 linarith
end
end Atlas71.Physical
/- AtlasTally71 -/
namespace Atlas71.Physical
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
/-- Verify a sum on a consecutive range by its scaled first difference.
The factor 60 clears all denominators of the antiderivatives used below. -/
private theorem extendCols(f:ℕ→ℤ)(m n:ℕ)(p:ℕ→ℤ)
  (a b:ℤ)(ha:tally f m=a)
  (hd:∀k:ℕ,k<n→60*f (m+k)=p (k+1)-p k)
  (hb:60*b=60*a+(p n-p 0)):tally f (m+n)=b:=by
 suffices he:60*tally f (m+n)=60*tally f m+(p n-p 0) by
  rw[ha, ←hb] at he
  omega
 clear hb
 induction n with
 | zero=>simp
 | succ n ih=>
  have h₀:=ih (fun k hk=>hd k (Nat.lt_succ_of_lt hk))
  rw[Nat.add_succ,tally,mul_add,h₀,hd n (Nat.lt_succ_self _)]
  ring
/-- Pair consecutive columns in the middle range where the two clipped
lengths agree. This removes a division by two from the summand. -/
private theorem extendPairs(f:ℕ→ℤ)(m n:ℕ)(p:ℕ→ℤ)
  (a b:ℤ)(ha:tally f m=a)
  (hd:∀k:ℕ,k<n →
   60*(f (m+2*k)+f (m+2*k+1))=p (k+1)-p k)
  (hb:60*b=60*a+(p n-p 0)):tally f (m+2*n)=b:=by
 suffices he:60*tally f (m+2*n)=60*tally f m+(p n-p 0) by
  rw[ha, ←hb] at he
  omega
 clear hb
 induction n with
 | zero=>simp
 | succ n ih=>
  have h₀:=ih (fun k hk=>hd k (Nat.lt_succ_of_lt hk))
  rw[show m+2*n.succ=m+2*n+1+1 by omega,tally,tally,add_assoc,
   mul_add,h₀,hd n (Nat.lt_succ_self _)]
  ring
private theorem tableParts{a b c d x y z v:ℤ}
  (ha:a=x)(hb:b=y)(hc:c=z)(hd:d=v):
  Table.mk a b c d=Table.mk x y z v:=by rw[ha,hb,hc,hd]
private theorem sumAtoms0:tally (fun a=>(atoms 88021 28892 a:ℤ)) 14447=8181321537424:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)) 0 14447
  (fun i=>let x:=(i:ℤ); -20*x^3+2640660*x^2+2640680*x)
  0 8181321537424 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr0]
 push_cast [Nat.cast_sub ht]
 ring
private theorem sumAtoms1:tally (fun a=>(atoms 88021 28892 a:ℤ)) 28893=15356474362984:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)) 14447 14446
  (fun i=>let x:=(i:ℤ);20*x^3-2640660*x^2+63774507640*x)
  8181321537424 15356474362984 sumAtoms0 ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr0]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem sumDegree0:tally (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 14447=797709452572228056:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 0 14447
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+232433533875*x^2+232433533830*x)
  0 797709452572228056 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr0]
 push_cast [Nat.cast_sub ht]
 ring
private theorem sumDegree1:tally (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 28893=1566271477098913416:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 14447 14446
  (fun i=>let x:=(i:ℤ);15*x^4+288910*x^3-238694574735*x^2+6534814362041810*x)
  797709452572228056 1566271477098913416 sumDegree0 ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr0]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem sumIncome0:tally (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 14447=232744048579890456:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 0 14447
  (fun i=>let x:=(i:ℤ); -45*x^4+5281350*x^3+45*x^2-5281350*x)
  0 232744048579890456 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr0]
 push_cast [Nat.cast_sub ht]
 ring
private theorem sumIncome1:tally (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 28893=577046461684038576:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 14447 14446
  (fun i=>let x:=(i:ℤ);15*x^4-893670*x^3-82554989595*x^2+2763891499796250*x)
  232744048579890456 577046461684038576 sumIncome0 ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr0]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem sumSpread0:tally (spread 88021 28892) 14447=212999931019363424629056:=by
 refine extendCols (spread 88021 28892) 0 14447
  (fun i=>let x:=(i:ℤ); -960*x^5+142192560*x^4-5111618309520*x^3+108288489331276800*x^2+108293601091779840*x)
  0 212999931019363424629056 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[spread,atoms,hr0]
 push_cast [Nat.cast_sub ht]
 ring
private theorem sumSpread1:tally (spread 88021 28892) 28893=369979375806035561475168:=by
 refine extendCols (spread 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ);384*x^5-47611920*x^4+1759252833360*x^3-70781476543231200*x^2+1434186357441465245376*x)
  212999931019363424629056 369979375806035561475168 sumSpread0 ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[spread,atoms,hr0]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem sumNodes0:tally (columnRank 64489 88021 28892) 1787=70189296964590696:=by
 refine extendCols (columnRank 64489 88021 28892) 0 1787
  (fun i=>let x:=(i:ℤ);240*x^4-54261000*x^3+1414188674040*x^2+1414242935280*x)
  0 70189296964590696 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius
  omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring
private theorem sumNodes1:tally (columnRank 64489 88021 28892) 5359=542239784940182508:=by
 refine extendPairs (columnRank 64489 88021 28892) 1787 1786
  (fun i=>let x:=(i:ℤ);10320*x^4-420359520*x^3+4511575617240*x^2+9082753332827880*x)
  70189296964590696 542239784940182508 sumNodes0 ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1787+2*k)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1787+2*k):ℕ)+radius 28892 (1787+2*k)-1)+1).toNat/2)=1786-k:=by
  unfold radius
  omega
 have hr0:radius 28892 (1787+2*k)=(1787+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1787+2*k+1)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1787+2*k+1):ℕ)+radius 28892 (1787+2*k+1)-1)+1).toNat/2)=1786-k:=by
  unfold radius
  omega
 have hr1:radius 28892 (1787+2*k+1)=(1787+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 have hp:k≤1786:=by omega
 push_cast [Nat.cast_sub hp]
 ring
private theorem sumNodes2:tally (columnRank 64489 88021 28892) 14447=2538789929922654828:=by
 refine extendCols (columnRank 64489 88021 28892) 5359 9088
  (fun i=>let x:=(i:ℤ);630*x^4-43329060*x^3+614200369050*x^2+10705344623157780*x)
  542239784940182508 2538789929922654828 sumNodes1 ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5359+k)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5359+k):ℕ)+radius 28892 (5359+k)-1)+1).toNat/2)=0:=by
  unfold radius
  omega
 have hr0:radius 28892 (5359+k)=(5359+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring
private theorem sumNodes3:tally (columnRank 64489 88021 28892) 28893=3397423000253420628:=by
 refine extendCols (columnRank 64489 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51632460*x^3-1231522610310*x^2+13023702267897060*x)
  2538789929922654828 3397423000253420628 sumNodes2 ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius
  omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub hw]
 ring
theorem counts:table 88021 28892 =
  ⟨15356474362984,1566271477098913416,577046461684038576,369979375806035561475168⟩:=
 tableParts sumAtoms1 sumDegree1 sumIncome1 sumSpread1
theorem grid:nodeFee 88021 28892 64489=3397423000253420628:=
 sumNodes3
end Atlas71.Physical
/- AtlasNumbers71 -/
noncomputable section
namespace Atlas71.Physical
set_option backward.isDefEq.respectTransparency false
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
def horizon(h:ℕ):=64489*178363+2*h*(88021+28892)
def mass(h:ℕ):ℤ:=724816462687828749361721463600*h -227114823872080298862985939200000
def denominator:ℕ:=92266459805817903513600000
theorem count:(triCount 88021 28892 28892 (28892/2):ℤ)=15356474362984:=by
 rw[←table_count,counts]
theorem degree:(triDegreeSum 88021 28892 28892 (28892/2):ℤ)=783135738549456708:=by
 have h:=table_degree (D:=88021) (w:=28892) Dp
 rw[counts] at h
 dsimp only at h
 omega
theorem income:(triIndexSum 88021 28892 28892 (28892/2):ℤ)=288523230842019288:=by
 have h:=table_income 88021 28892
 rw[counts] at h
 dsimp only at h
 omega
theorem rank:(triRank 64489 88021 28892 28892 (28892/2):ℤ)=283118583354451719:=by
 have h:=table_rank (D:=88021) (w:=28892) (S:=64489) Dp Dp
 rw[grid] at h
 omega
theorem loss:(pluckerG 88021 28892 28892 (28892/2) (88021+28892) 0:ℤ)≤15246162770275635472367:=by
 have h:=Offset.trimmed (D:=88021) (w:=28892) (j:=4427) Dp Dp Dp
 rw[counts] at h
 dsimp only at h
 omega
theorem budget(h:ℕ):
  mass h≤balance h 64489 178363 (131071+h) 88021 28892 28892 (28892/2) 0 0 3611999 277199:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold balance mass
 rw[units,count,degree,income,rank,hc]
 push_cast
 linarith only[mul_le_mul_of_nonneg_left loss (Int.natCast_nonneg h)]
def allowed{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)
  (word:I→ L):Submodule L Source2:=
 impose Crt word 64489 88021 28892 0 0
def layer(U:Submodule L Source2)(h i:ℕ):Submodule L Source2:=
 TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999 277199 (131071+h) (horizon h-i)⊓U
theorem layer_rank{h:ℕ}(lo:1014≤h)(hi:h≤5433)
  {Dpole:PoleData h}(Crt:CRTLift Dpole)(word:I→ L):
  mass h≤(Module.finrank L (layer (allowed Crt word) h 0):ℤ):=by
 exact(budget h).trans (physical_rank (by omega) (by change h<2130706433;omega)
  Dpole Crt word 64489 178363 _ 88021 28892 28892 (28892/2) 0 0 3611999 277199)
theorem small_height{h:ℕ}(hi:h≤5433):horizon h<6*K1.p:=by
 unfold horizon
 change _<6*2130706433
 omega
theorem level880{h N:ℕ}(lo:1014≤h)(hn:mass h≤N):
  (12333000:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass at hn
 unfold denominator
 omega
theorem level1080{h N:ℕ}(lo:1515≤h)(hn:mass h≤N):
  (14154000:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass at hn
 unfold denominator
 omega
end Atlas71.Physical
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop
noncomputable section
open K1_14 (L)
open Koala6971.Order2 (Source2 coeffAt2 coeffAt2_add coeffAt2_smul grade2 jetOrder2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical
def floorDeg(w P shift:ℕ)(U:Submodule L Source2):Prop:=
 ∀F∈U, ∀e∈F.support,w-P≤e 1+e 2→shift≤(F.coeff e).natDegree
private def factors(A B:ℕ):ℤ:=((A:ℤ)+1)*(B+1)
private def cost(A B w t k W q shift:ℕ):ℤ:=
 factors A B*((w:ℤ)-t+1)*((W:ℤ)+w-shift-q*(k:ℤ))
/-- Delete the slice of grade q and derivative degree t. Only coordinates
at or above the degree floor have to be recorded. -/
private theorem remove_grade(D A B w P t k W q shift:ℕ)
  (hq:q≤D)(ht:t≤w)(hP:w-P≤t)(hW:D*k+shift≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B k W)
  (hmin:floorDeg w P shift U):
  ∃V:Submodule L Source2,V≤U ∧
  (Module.finrank L U:ℤ)≤Module.finrank L V+cost A B w t k W q shift ∧
  ∀F∈V, ∀e∈F.support,e 1+e 2=t→ grade2 e≠q:=by
 let card:=W+w-shift-q*k
 let J:=Fin (A+1)×Fin (B+1)×Fin (w-t+1)×Fin card
 let exp (r:ℕ):Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![q-t,t-r,r]
 let seed (i j:ℕ):Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![i,j]
 let Φ:U →ₗ[L] (J→ L):=
  { toFun:=fun F x=>coeffAt2 F.1 (exp x.2.2.1) (shift+x.2.2.2) (seed x.1 x.2.1)
    map_add':=fun F G=>by
     funext x
     exact coeffAt2_add _ _ _ _ _
    map_smul':=fun c F=>by
     funext x
     exact coeffAt2_smul _ _ _ _ _ }
 let embed:LinearMap.ker Φ →ₗ[L] Source2:=U.subtype.comp (LinearMap.ker Φ).subtype
 have hinj:Function.Injective embed:=by
  intro x y h
  exact Subtype.ext (Subtype.ext h)
 refine⟨LinearMap.range embed, ?_, ?_, ?_⟩
 · rintro F ⟨x,rfl⟩
   exact x.1.2
 · have hnull:=Φ.finrank_range_add_finrank_ker
   have hrange:=(LinearMap.range Φ).finrank_le
   have heq:(Module.finrank L (J→ L):ℤ)=cost A B w t k W q shift:=by
    have hcard:(card:ℤ)=(W:ℤ)+w-shift-q*(k:ℤ):=by
     have hqk:=Nat.mul_le_mul_right k hq
     unfold card
     rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
     push_cast
     ring
    simp only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,
     Module.finrank_self,mul_one,J,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
     Nat.cast_add,Nat.cast_one,Nat.cast_sub ht,hcard,cost,factors]
    ring
   rw[LinearMap.finrank_range_of_inj hinj, ←heq]
   omega
 · rintro F ⟨x,rfl⟩ e he ht' hq'
   let F:=x.1.1
   have hF:F∈U:=x.1.2
   change e∈F.support at he
   let a:=(F.coeff e).natDegree
   have ha:shift≤a:=hmin F hF e he (ht' ▸ hP)
   have hlead:(F.coeff e).coeff a≠0:=
    Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
   obtain⟨s,hs⟩:=MvPolynomial.support_nonempty.mpr hlead
   have hne:coeffAt2 F e a s≠0:=MvPolynomial.mem_support_iff.mp hs
   have hel:triWeightedEligible D w w (w/2) A B k W e a s:=by
    by_contra hn
    exact hne (hU hF e a s hn)
   obtain⟨⟨_,_,_,hww⟩,⟨h0,h1⟩,hdeg⟩:=hel
   rw[hq'] at hdeg
   unfold jetOrder2 at hdeg
   let j:J:=(⟨s 0,by omega⟩,⟨s 1,by omega⟩,⟨e 2,by omega⟩,⟨a-shift,by unfold card;omega⟩)
   have h0':=congrFun (LinearMap.mem_ker.mp x.2) j
   change coeffAt2 F (exp (e 2)) (shift+(a-shift)) (seed (s 0) (s 1))=0 at h0'
   have heq:exp (e 2)=e:=by
    unfold grade2 at hq'
    ext i
    fin_cases i<;>simp[exp]<;>omega
   have heq':seed (s 0) (s 1)=s:=by
    ext i
    fin_cases i<;>simp[seed]
   rw[heq,heq',Nat.add_sub_of_le ha] at h0'
   exact hne h0'
private theorem remove_strip(D A B w P t k W d m shift:ℕ)
  (hd:d+m≤D)(ht:t≤w)(hP:w-P≤t)(hW:D*k+shift≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B k W)
  (hmin:floorDeg w P shift U):
  ∃V:Submodule L Source2,V≤U ∧
  2*(Module.finrank L U:ℤ)≤2*Module.finrank L V +
   factors A B*((w:ℤ)-t+1)*m*(2*((W:ℤ)+w-shift)-k*(2*(d:ℤ)+m+1)) ∧
  ∀F∈V, ∀e∈F.support,e 1+e 2=t→ grade2 e≤d+m→ grade2 e≤d:=by
 induction m with
 | zero=>exact⟨U,le_rfl,by simp,fun _ _ _ _ _ h=>h⟩
 | succ m ih=>
  obtain⟨V,hV,hstep,hkeep⟩:=ih (by omega)
  have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
   (Submodule.inclusion_injective hV)
  obtain⟨V',hV',hstep',hkeep'⟩:=remove_grade D A B w P t k W (d+m+1) shift
   (by omega) ht hP hW V (hV.trans hU) (fun F hF=>hmin F (hV hF))
  refine⟨V',hV'.trans hV,?_,?_⟩
  · unfold cost at hstep'
    push_cast at hstep' ⊢
    linarith only[hstep,hstep']
  · intro F hF e he htop hdeg
    have hne:=hkeep' F hF e he htop
    exact hkeep F (hV' hF) e he htop (by omega)
def ambBase(D w k W shift:ℕ):ℤ:=2*((W:ℤ)+w-shift)-k*(2*(D:ℤ)+1)
theorem remove_corner(D A B w P k W n shift:ℕ)
  (hd:2*P≤D)(hw:P≤w)(hn:n≤P)(hW:D*k+shift≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B k W)
  (hmin:floorDeg w P shift U):
  ∃V:Submodule L Source2,V≤U ∧
  2*(Module.finrank L U:ℤ)≤2*Module.finrank L V +
   ((A:ℤ)+1)*(B+1)*fee P (ambBase D w k W shift) (2*k) n ∧
  ∀F∈V, ∀e∈F.support,keep D w P n e:=by
 induction n with
 | zero=>exact⟨U,le_rfl,by simp[fee],fun _ _ _ _ _ _ _=>by omega⟩
 | succ n ih=>
  obtain⟨V,hV,hstep,hkeep⟩:=ih (by omega)
  have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
   (Submodule.inclusion_injective hV)
  let t:=w-P+n+1
  let d:=D-2*(n+1)
  obtain⟨V',hV',hstep',hkeep'⟩:=remove_strip D A B w P t k W d (2*(n+1)) shift
   (by unfold d;omega) (by unfold t;omega) (by unfold t;omega) hW V (hV.trans hU)
   (fun F hF=>hmin F (hV hF))
  refine⟨V',hV'.trans hV,?_,?_⟩
  · have ht:(t:ℤ)=w-(P:ℤ)+n+1:=by unfold t;omega
    have hdeg:(d:ℤ)=D-2*(n+(1:ℤ)):=by unfold d;omega
    rw[ht,hdeg] at hstep'
    unfold factors at hstep'
    rw[fee]
    unfold ambBase at hstep ⊢
    push_cast at hstep'
    linarith only[hstep,hstep']
  · intro F hF e he j hj hjn ht
    by_cases h:j≤n
    · exact hkeep F (hV' hF) e he j hj h ht
    have hj':j=n+1:=by omega
    subst j
    have hdeg:grade2 e≤D:=by
     have hlead:=Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
     obtain⟨s,hs⟩:=MvPolynomial.support_nonempty.mpr hlead
     have hel:triWeightedEligible D w w (w/2) A B k W e (F.coeff e).natDegree s:=by
      by_contra hnot
      exact MvPolynomial.mem_support_iff.mp hs (hU (hV (hV' hF)) e _ s hnot)
     exact hel.1.1
    exact hkeep' F hF e he ht (by unfold d;omega)
end
end Atlas71.Crop
end
section
-- Two-pole accounting adapted from SkyMass with physical contact imposed last.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Koala6971.Order2 (Source2 physical2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Physical (balance impose)
open scoped Classical
/-- Thirty-six times the gain per seed monomial. -/
def rebate(S D w P k W shift:ℕ):ℤ:=
 (P:ℤ)*(P+1)*(P+2) *
  ((Fintype.card I:ℤ)*(2*locBase S D w P+(P+1)*4) -
   3*(2*ambBase D w k W shift+(P+1)*(2*k)))
theorem contact_bound(S D w P k W shift A B:ℕ)(word:I→ L)
  (hw:2*P≤w)(hd:w+2*P≤D)
  (hs:2*S+8*P≤w+2*D)(hW:D*k+shift≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B k W)
  (hmin:floorDeg w P shift U):
  36*(Module.finrank L U:ℤ)+((A:ℤ)+1)*(B+1)*rebate S D w P k W shift ≤
   36*((Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)*triRank S D w w (w/2)) +
     (Module.finrank L (U⊓physical2 word S:Submodule L Source2):ℤ)):=by
 obtain⟨V,hV,hcost,hkeep⟩:=remove_corner D A B w P k W P shift (by omega) (by omega)
  le_rfl hW U hU hmin
 have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
  (Submodule.inclusion_injective hV)
 have:Module.Finite L (cover S D w P P):=cover_finite _ _ _ _ _
 have hrect:=(hV.trans hU).trans (triWeightedAmbient_le_rect D w w (w/2) A B k W)
 have hcontact:=cover_codim_le (S:=S) hrect word (cover S D w P P) (by
  intro F hF e a s hne
  have he:e∈F.support:=by
   by_contra hn
   exact hne (by simp[coeffAt2,MvPolynomial.notMem_support_iff.mp hn])
  have ht:TriSupport D w w (w/2) e:=by
   by_contra hn
   exact hne (hrect hF e a s (fun h=>hn h.1))
  exact cover_support S D w P P e (by rwa[Nat.sub_add_cancel (by omega)]) (hkeep F hF e he))
 have hmon:Module.finrank L (V⊓physical2 word S:Submodule L Source2) ≤
   Module.finrank L (U⊓physical2 word S:Submodule L Source2):=
  Submodule.finrank_mono (inf_le_inf_right _ hV)
 have hcod:(Module.finrank L V:ℤ) ≤
   (Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)*Module.finrank L (cover S D w P P)) +
    (Module.finrank L (U⊓physical2 word S:Submodule L Source2):ℤ):=by
  exact_mod_cast hcontact.trans (Nat.add_le_add_left hmon _)
 have hrank:=cover_bound S D w P P hw hd hs le_rfl
 rw[Nat.sub_add_cancel (show P≤w by omega)] at hrank
 have hloc:=mul_le_mul_of_nonneg_left hrank
  (show 0≤(Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)) by positivity)
 have hsum:=congrArg (fun x:ℤ=>(Fintype.card I:ℤ)*((A+1:ℤ)*(B+1))*x)
  (fee_total P (locBase S D w P) 4)
 have hsum':=congrArg (fun x:ℤ=>((A+1:ℤ)*(B+1))*x)
  (fee_total P (ambBase D w k W shift) (2*k))
 unfold rebate
 linarith only[hcost,hcod,hloc,hsum,hsum']
def bothPoles{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)(D w g f A B k W:ℕ):=
 TriWeightedAmbient D w w (w/2) A B k W⊓singleBlockPoleSliceSpace Crt 0 (D+w) g ⊓
  singleBlockPoleSliceSpace Crt 1 (D+w) f
theorem physical_rank_up
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(Dpole:PoleData h)(Crt:CRTLift Dpole)
  (word:I→ L)(S T k D w g f A B P shift:ℕ)
  (hw:2*P≤w)(hd:w+2*P≤D)(hs:2*S+8*P≤w+2*D)
  (hW:D*k+shift≤S*T+2*h*(D+w)+w)
  (hmin:floorDeg w P shift (bothPoles Crt D w g f A B k (S*T+2*h*(D+w)))):
  36*balance h S T k D w w (w/2) g f A B +
   ((A:ℤ)+1)*(B+1)*rebate S D w P k (S*T+2*h*(D+w)) shift ≤
   36*(Module.finrank L ↥(TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓
     impose Crt word S D w g f):ℤ):=by
 let t:=w
 let u:=w/2
 let Amb:=TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w))
 have⟨hfin_Amb,hdim_Amb⟩:=triWeightedAmbient_finite_and_finrank D w t u A B k (S*T+2*h*(D+w))
 have:Module.Finite L Amb:=hfin_Amb
 let U1:Submodule L Source2:=Amb
 have hU1_le:U1≤TriRectAmbient D w t u A B:=
  triWeightedAmbient_le_rect D w t u A B k (S*T+2*h*(D+w))
 have hcodim2:=singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D+w) D w t u g A B hU1_le
 simp only[↓reduceIte] at hcodim2
 let U2:Submodule L Source2:=U1⊓singleBlockPoleSliceSpace Crt 0 (D+w) g
 have:Module.Finite L U2:=Module.Finite.of_injective (Submodule.inclusion inf_le_left)
  (Submodule.inclusion_injective inf_le_left)
 have hU2_le:U2≤TriRectAmbient D w t u A B:=inf_le_left.trans hU1_le
 have hcodim3:=singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D+w) D w t u f A B hU2_le
 simp only[Fin.one_eq_zero_iff,Nat.reduceEqDiff, ↓reduceIte] at hcodim3
 let U3:Submodule L Source2:=U2⊓singleBlockPoleSliceSpace Crt 1 (D+w) f
 have hsub (A g:ℕ):(((A+1)*(D+w)*triCount D w t u-((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
    ((A+1:ℤ)*(D+w)*triCount D w t u -
     ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=by
  set P0:=(A+1)*pluckerU D w t u (D+w) g
  set G0:=pluckerG D w t u (D+w) g
  set M0:=(A+1)*(D+w)*triCount D w t u
  have hbd:P0-G0≤M0:=by
   have h1:=simple_pole_kernel_finrank_ge L 0 A (D+w) D w t u g 0 1 0 one_ne_zero
   have⟨hfin_s,hdim_s⟩:=singleSeedSlice_finite_and_finrank L 0 A (D+w) D w t u
   have:=hfin_s
   exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  change ((M0-(P0-G0):ℕ):ℤ)≤_
  have hP0:(P0:ℤ)=(A+1:ℤ)*pluckerU D w t u (D+w) g:=by simp[P0]
  have hM0:(M0:ℤ)=(A+1:ℤ)*(D+w)*triCount D w t u:=by simp[M0]
  rw[←hP0, ←hM0];omega
 have hc2:(Module.finrank L U1:ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) +
   (Module.finrank L U2:ℤ):=by
  exact_mod_cast hcodim2
 have hc3:(Module.finrank L U2:ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) +
   (Module.finrank L U3:ℤ):=by
  exact_mod_cast hcodim3
 have h2:((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*((A+1:ℤ)*(D+w)*triCount D w t u -
    ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=
  mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
 have h3:((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*((B+1:ℤ)*(D+w)*triCount D w t u -
    ((B+1:ℤ)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f)):=
  mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
 have hdim_Amb':((A+1:ℤ)*(B+1:ℤ)) *
   (((S:ℤ)*T+2*(h:ℤ)*(D+w))*triCount D w t u -
    (k:ℤ)*triDegreeSum D w t u+triIndexSum D w t u)≤(Module.finrank L Amb:ℤ):=by
  push_cast at hdim_Amb
  exact hdim_Amb
 have hU3:U3≤Amb:=inf_le_left.trans inf_le_left
 have:Module.Finite L U3:=Module.Finite.of_injective (Submodule.inclusion hU3)
  (Submodule.inclusion_injective hU3)
 have hcod:=contact_bound S D w P k (S*T+2*h*(D+w)) shift A B word hw hd hs hW U3 hU3 hmin
 have heq:
   (TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w))⊓impose Crt word S D w g f) =
    U3⊓physical2 word S:=by
  ext F
  constructor
  · intro hp
    exact⟨⟨⟨hp.1,hp.2.1.2⟩,hp.2.2⟩,hp.2.1.1⟩
  · intro hp
    exact⟨hp.1.1.1,⟨⟨hp.2,hp.1.1.2⟩,hp.1.2⟩⟩
 rw[heq]
 unfold balance
 dsimp only[U1,t,u] at hc2 hc3 h2 h3 hdim_Amb'
 linarith only[hcod,hc2,hc3,h2,h3,hdim_Amb']
end
end Atlas71.Crop
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop.Pole
noncomputable section
open MvPolynomial
variable{R K:Type*} [CommRing R][Field K]
/-- Numerators of the inverse triangular substitution at the scaled variables. -/
def nums(H A B G D E:R):Fin 3→J R:=
 let z₀:J R:=MvPolynomial.X 0-C G
 let z₁:J R:=MvPolynomial.X 1-C A*z₀-C H*C D
 let z₂:J R:=MvPolynomial.X 2-C A*z₁-C B*C H*z₀-C H^2*C E
 ![z₀,z₁,z₂]
def back(φ:R →+* K)(b:K)(z:Fin 3→J R):J R →+* J K:=
 eval₂Hom (C.comp φ) (fun j=>C b^(j.val+1)*MvPolynomial.map φ (z j))
theorem back_monomial(φ:R →+* K)(b:K)(z:Fin 3→J R)(e:Exp)(a:R):
  back φ b z (monomial e a)=C b^wt e *
   MvPolynomial.map φ (C a*z 0^e 0*z 1^e 1*z 2^e 2):=by
 rw[mon_eq]
 simp only[back,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,
  MvPolynomial.map_C,wt,pow_add,pow_mul]
 norm_num
 ring
theorem integral(φ:R →+* K)(H:R)(b:K)(hb:φ H*b=1)
  (z:Fin 3→J R){Q:J R}{L:ℕ}(hQ:small Q L)(hd:C (H^L)∣Q):
  ∃U:J R,MvPolynomial.map φ U=back φ b z Q:=by
 classical
 have hc:(C b:J K)*C (φ H)=1:=by rw[mul_comm, ←map_mul,hb,map_one]
 have hterm (e:Exp) (he:e∈Q.support):
   ∃T:J R,MvPolynomial.map φ T=back φ b z (monomial e (Q.coeff e)):=by
  obtain⟨V,hV⟩:=hd
  have hcoeff:Q.coeff e=H^L*V.coeff e:=by rw[hV,coeff_C_mul]
  let B:=C (V.coeff e)*z 0^e 0*z 1^e 1*z 2^e 2
  refine⟨C (H^(L-wt e))*B,?_⟩
  have hsplit:(C (φ H):J K)^L =
    C (φ H)^wt e*C (φ H)^(L-wt e):=by
   rw[←pow_add,Nat.add_sub_of_le (hQ _ he)]
  have hpow:(C b:J K)^wt e*C (φ H)^wt e=1:=
   by rw[←mul_pow,hc,one_pow]
  have hmul:=congrArg (fun x=>x*(C (φ H)^(L-wt e)*MvPolynomial.map φ B)) hpow
  rw[back_monomial,hcoeff]
  simp only[B,map_mul,map_pow,MvPolynomial.map_C] at hmul ⊢
  rw[hsplit]
  linear_combination -hmul
 choose! T hT using hterm
 refine⟨∑e∈Q.support,T e,?_⟩
 rw[map_sum,Finset.sum_congr rfl hT, ←map_sum, ←Q.as_sum]
private theorem calc0{a b:R}(h:a*b=1)(x g:R):a*(b*(x-g))+g=x:=by
 linear_combination (x-g)*h
private theorem calc1{a b:R}(h:a*b=1)(x z d t:R):
  a*(b^2*(x-t*z-a*d))+t*(b*z)+d=b*x:=by
 linear_combination (b*(x-t*z-a*d)-d)*h
private theorem calc2{a b:R}(h:a*b=1)(x z y e t u:R):
  a*(b^3*(x-t*y-u*a*z-a^2*e))+t*(b^2*y)+u*(b*z)+e=b^2*x:=by
 linear_combination (b^2*(x-t*y-u*a*z-a^2*e)-u*b*z-(1+a*b)*e)*h
theorem back_fwd_x(φ:R →+* K)(H A B G D E:R)(b:K)(hb:φ H*b=1)
  (i:Fin 3):
  back φ b (nums H A B G D E) (fwd H A B G D E (MvPolynomial.X i))=C b^i.val*MvPolynomial.X i:=by
 have hc:(C (φ H):J K)*C b=1:=by rw[←map_mul,hb,map_one]
 fin_cases i <;>
  simp only[fwd,eval₂Hom_X',transform,Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,back,map_add,map_mul,
   eval₂Hom_C,RingHom.comp_apply,nums,map_sub,MvPolynomial.map_X,MvPolynomial.map_C,
   map_pow]<;>norm_num
 · exact calc0 hc _ _
 · exact calc1 hc _ _ _ _
 · exact calc2 hc _ _ _ _ _ _
theorem back_fwd_coeff(φ:R →+* K)(H A B G D E:R)(b:K)(hb:φ H*b=1)
  (P:J R)(e:Exp):
  (back φ b (nums H A B G D E) (fwd H A B G D E P)).coeff e =
   b^idx e*φ (P.coeff e):=by
 classical
 have hm (m:Exp) (a:R):
   back φ b (nums H A B G D E) (fwd H A B G D E (monomial m a)) =
   monomial m (b^idx m*φ a):=by
  have hC:back φ b (nums H A B G D E) (fwd H A B G D E (C a))=C (φ a):=by
   simp only[fwd,back,eval₂Hom_C,RingHom.comp_apply]
  rw[mon_eq,mon_eq]
  simp only[map_mul,map_pow,back_fwd_x φ H A B G D E b hb,hC,idx,pow_add,pow_mul]
  norm_num
  ring
 conv_lhs=>rw[P.as_sum,map_sum,map_sum,coeff_sum]
 simp_rw [hm,coeff_monomial]
 by_cases he:e∈P.support
 · simp[he]
 · simp[he,notMem_support_iff.mp he]
theorem div_of_fwd[IsDomain R](H A B G D E:R)(hH:H≠0)
  {P:J R}{L:ℕ}(hP:small P L)(hd:C (H^L)∣fwd H A B G D E P)
  (e:Exp):H^idx e∣P.coeff e:=by
 let φ:=algebraMap R (FractionRing R)
 have hinj:Function.Injective φ:=IsFractionRing.injective R (FractionRing R)
 let b:=(φ H)⁻¹
 have hb:φ H*b=1:=mul_inv_cancel₀ ((map_ne_zero_iff φ hinj).mpr hH)
 obtain⟨Q,hQ⟩:=integral φ H b hb (nums H A B G D E) (fwd_small _ _ _ _ _ _ hP) hd
 refine⟨Q.coeff e,hinj ?_⟩
 have h:=congrArg (fun T:J (FractionRing R)=>T.coeff e) hQ
 change (MvPolynomial.map φ Q).coeff e=_ at h
 rw[coeff_map,back_fwd_coeff _ _ _ _ _ _ _ _ hb] at h
 rw[map_mul,map_pow,h,←mul_assoc,←mul_pow,hb,one_pow,one_mul]
end
end Atlas71.Crop.Pole
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop.Pole
noncomputable section
open K1_14 (L)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift)
open Koala6971.Order2 (Source2 RawSource2 hasse2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical
def embed:=Polynomial.mapRingHom (algebraMap SeedPoly SeedField)
def liftBlock(H:Polynomial L):=H.map (algebraMap L SeedField)
theorem forward_eq(H:Polynomial L)(G:Polynomial SeedField):
  (forward2Gen H G).toRingHom =
   (fwd (liftBlock H) (liftBlock H).derivative (hasse2 (liftBlock H))
    G G.derivative (hasse2 G)).comp (MvPolynomial.map embed):=by
 apply MvPolynomial.ringHom_ext
 · intro p
   change forward2Gen H G (MvPolynomial.C p)=_
   rw[RingHom.comp_apply,MvPolynomial.map_C,fwd,MvPolynomial.eval₂Hom_C]
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_
   rw[MvPolynomial.eval₂Hom_C]
   rfl
 · intro i
   change forward2Gen H G (MvPolynomial.X i)=_
   rw[RingHom.comp_apply,MvPolynomial.map_X,fwd,MvPolynomial.eval₂Hom_X']
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i)=_
   rw[MvPolynomial.eval₂Hom_X']
   rfl
theorem weighted_small{D w A B k W:ℕ}{F:Source2}
  (hF:F∈TriWeightedAmbient D w w (w/2) A B k W):
  small (MvPolynomial.map embed F) (D+w):=by
 intro e he
 have he':F.coeff e≠0:=by
  intro h
  exact MvPolynomial.mem_support_iff.mp he (by rw[MvPolynomial.coeff_map,h,map_zero])
 have hlead:=Polynomial.leadingCoeff_ne_zero.mpr he'
 obtain⟨s,hs⟩:=MvPolynomial.support_nonempty.mpr hlead
 have hel:triWeightedEligible D w w (w/2) A B k W e (F.coeff e).natDegree s:=by
  by_contra hnot
  exact MvPolynomial.mem_support_iff.mp hs (hF e _ s hnot)
 have hh:=hel.1
 unfold TriSupport at hh
 unfold wt
 omega
theorem pole_one{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)
  (i:Fin 2)(n g:ℕ){F:Source2}(hF:small (MvPolynomial.map embed F) n)
  (hp:F∈singleBlockPoleSliceSpace Crt i n g)(e:Exp):
  liftBlock (Dpole.block i)^idx e∣embed (F.coeff e):=by
 have h:=(mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hp) 0 (Nat.zero_le _)
 rw[Koala7054.Contact.hasse_id] at h
 let G:=singleLift i Crt
 let H:=liftBlock (Dpole.block i)
 change (MvPolynomial.C (H^n):RawSource2) ∣
  (forward2Gen (Dpole.block i) G).toRingHom F at h
 rw[forward_eq,RingHom.comp_apply] at h
 have hh:H≠0:=((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
 have hd:=div_of_fwd H H.derivative (hasse2 H) G G.derivative (hasse2 G) hh hF h e
 rw[MvPolynomial.coeff_map] at hd
 exact hd
theorem pole_floor{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)
  (D w g f A B k W P:ℕ):
  floorDeg w P (2*h*(w-P)) (bothPoles Crt D w g f A B k W):=by
 intro F hF e he htop
 have hsmall:=weighted_small hF.1.1
 let H:=fun i:Fin 2=>liftBlock (Dpole.block i)
 have hm (i:Fin 2):H i≠0:=((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
 have hdeg (i:Fin 2):(H i).natDegree=h:=by
  unfold H liftBlock
  rw[Polynomial.natDegree_map,Dpole.degree]
 have hc:IsCoprime (H 0) (H 1):=
  Dpole.coprime.map (Polynomial.mapRingHom (algebraMap L SeedField))
 have hd:H 0^idx e*H 1^idx e∣embed (F.coeff e):=
  (hc.pow (m:=idx e) (n:=idx e)).mul_dvd
   (pole_one Crt 0 (D+w) g hsmall hF.1.2 e)
   (pole_one Crt 1 (D+w) f hsmall hF.2 e)
 have hinj:Function.Injective embed:=
  Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
 have hnz:embed (F.coeff e)≠0:=
  (map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
 have hbound:=Polynomial.natDegree_le_of_dvd hd hnz
 rw[Polynomial.natDegree_mul (pow_ne_zero _ (hm 0)) (pow_ne_zero _ (hm 1)),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,hdeg,hdeg] at hbound
 have hle:(embed (F.coeff e)).natDegree≤(F.coeff e).natDegree:=
  Polynomial.natDegree_map_le
 have hi:w-P≤ idx e:=by unfold idx;omega
 linarith only[hbound,hle,Nat.mul_le_mul_left h hi]
end
end Atlas71.Crop.Pole
end
end
