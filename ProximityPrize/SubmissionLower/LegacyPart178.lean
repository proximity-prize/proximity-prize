-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart174
import ProximityPrize.SubmissionLower.LegacyPart177
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dRp.dRn
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def axa(q w:ℕ):Finset (ℕ×ℕ):=
 ((range (min q w+1)) ×ˢ (range (w/2+1))).filter fun s=>
  s.2≤ s.1∧s.1+s.2≤w
lemma kd7{i:ℕ×ℕ}:
  i∈axa q w↔i.2≤ i.1∧i.1≤q∧i.1+i.2≤w:=by
 simp only[axa,mem_filter,mem_product,mem_range];omega
def depth(s:ℕ×ℕ):=s.1+s.2
lemma mBJ:
  kca w w (w/2) (D+w) q k =
  ((axa q w).filter (fun s=>w≤k+depth s∧k+depth s<w+(D+w))).card:=by
 unfold kca
 congr 1
 ext i
 simp only[axa,mem_filter,depth,add_assoc,and_assoc]
lemma mB2(hs:w+(D+w)≤k+w+q):
  kfE w (D+w) 0 q k =
  ((axa q w).filter (fun s=>k+depth s+q<w+(D+w))).card:=by
 unfold kfE
 refine Finset.card_bij (fun i _=>(i.1+i.2,i.2)) ?_ ?_ ?_
 · intro i hi
   rw[mem_filter,mem_product,mem_range,mem_range] at hi
   simp only[mem_filter,kd7,depth];omega
 · intro i hi j hj h
   simp only[Prod.mk.injEq] at h
   ext<;>omega
 · intro i hi
   simp only[mem_filter,kd7,depth] at hi
   exact⟨(i.1-i.2,i.2),by simp only[mem_filter,mem_product,mem_range];omega,
    Prod.ext (by simp only;omega) rfl⟩
lemma mB3(hs:k+w+q<w+(D+w)):
  kca w w (w/2) (D+w) q k≤kfE w (D+w) 0 q k:=by
 rw[mBJ,kfE]
 refine Finset.card_le_card_of_injOn (fun i=>(i.1-i.2,i.2)) ?_ ?_
 · intro i hi
   simp only[SetLike.mem_coe,mem_filter,kd7,depth] at hi
   simp only[SetLike.mem_coe,mem_filter,mem_product,mem_range]
   omega
 · intro i hi j hj h
   simp only[SetLike.mem_coe,mem_filter,kd7,depth] at hi hj
   simp only[Prod.mk.injEq] at h
   ext<;>omega
end
end
section
set_option maxHeartbeats 412000
set_option maxRecDepth 14000
noncomputable section
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def aln(D w q k:ℕ)(i:ℕ×ℕ):ℕ:=
 if k+depth i<w+(D+w)∧w+(D+w)≤k+depth i+q then 1 else 0
def mBE(D w k:ℕ)(i:ℕ×ℕ):ℕ:=
 if w≤k+depth i∧k+depth i<w+(D+w) then 1 else 0
lemma kcB(D w q k:ℕ):
  kca w w (w/2) (D+w) q k= ∑i∈axa q w,mBE D w k i:=by
 rw[mBJ]
 simp[mBE,←Finset.sum_filter]
lemma residual(hq:q≤D):
  khe w w (w/2) (D+w) 0 q k= ∑i∈axa q w,aln D w q k i:=by
 unfold khe
 by_cases h:k+w+q<w+(D+w)
 · rw[Nat.sub_eq_zero_of_le (mB3 h)]
   symm
   refine Finset.sum_eq_zero fun i hi=> ?_
   rw[kd7] at hi
   unfold aln depth
   split<;>omega
 rw[mB2 (le_of_not_gt h),mBJ]
 have he:
   ((axa q w).filter fun s=>w≤k+depth s∧k+depth s<w+(D+w)).card =
   ((axa q w).filter fun s=>k+depth s+q<w+(D+w)).card +
   ∑i∈axa q w,aln D w q k i:=by
  rw[Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_filter,
   ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold aln
  split_ifs<;>omega
 rw[he,Nat.add_sub_cancel_left]
lemma mBM{i:ℕ×ℕ}(hq:q≤D)(hi:i∈axa q w):
  ∑k∈range (w+(D+w)),aln D w q k i=q:=by
 have hr:depth i≤w:=(kd7.mp hi).2.2
 have he:
   ((range (w+(D+w))).filter (fun k=>k+depth i<w+(D+w)∧w+(D+w)≤k+depth i+q)) =
    Ico (w+(D+w)-depth i-q) (w+(D+w)-depth i):=by
  ext k
  simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
 simp only[aln,←Finset.sum_filter,he,Finset.sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
 omega
end
end
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
section
lemma mBR{R:Type} [AddCommMonoid R](q w:ℕ)(f:ℕ×ℕ→R):
  ∑s∈axa q w,f s =
   ∑i∈range (min (min q w) (min (w/2) (w/2))+1),
    ∑j∈range (min (min q w-i) (w-2*i)+1),f (j+i,i):=by
 rw[Finset.sum_sigma']
 symm
 refine Finset.sum_bij (fun ij _=>(ij.2+ij.1,ij.1)) ?_ ?_ ?_ ?_
 · intro ij hij
   rw[mem_sigma,mem_range,mem_range] at hij
   rw[kd7]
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
   rw[kd7] at hx
   refine⟨⟨x.2,x.1-x.2⟩,?_,?_⟩
   · simp only[mem_sigma,mem_range];omega
   · exact Prod.ext (by simp only;omega) rfl
 · intros;rfl
lemma mBQ(q w:ℕ):(axa q w).card=mu2 q w w (w/2):=by
 rw[Finset.card_eq_sum_ones,mBR]
 simp[mu2]
lemma kd5(q w:ℕ):
  ∑s∈axa q w,depth s=mu3 q w w (w/2):=by
 rw[mBR,mu3]
 apply Finset.sum_congr rfl
 intro i _
 dsimp only
 set v:=min (min q w-i) (w-2*i)
 have hx:∀j,depth (j+i,i)=j+2*i:=by intro j;unfold depth;dsimp;omega
 simp only[hx,Finset.sum_add_distrib,Finset.sum_range_id,Finset.sum_const,card_range,
  smul_eq_mul,Nat.add_sub_cancel]
 ring_nf
lemma units(D w:ℕ):
  fuh D w w (w/2) (D+w) 0=fuq D w w (w/2):=by
 unfold fuh kdD fuq
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro q hq
 have hd:=Nat.le_of_lt_succ (Finset.mem_range.mp hq)
 simp only[residual hd]
 rw[Finset.sum_comm]
 rw[Finset.sum_congr rfl (fun i hi=>mBM hd hi)]
 rw[Finset.sum_const,mBQ,smul_eq_mul,mul_comm]
end
section
lemma mBN(c:ℕ→ℕ)(s a q z:ℕ)
  (h:z≤ ∑i∈range s,c (q+i)):
  a*z≤kdF c s q z + ∑i∈range s,(a-(q+i))*c (q+i):=by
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
  rw[kdF]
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
lemma mBL(D w t u L g k a:ℕ):
  kdB D w t u L g k+a*kdD D w t u L g k ≤
   kdC D w t u L g k + ∑q∈range (D+1),(a-q)*kca w t u L q k:=by
 have h:=mBN (fun q=>kca w t u L q k) (D+1) a 0 (kdD D w t u L g k)
  (by exact Finset.sum_le_sum fun i _=>by simp only[zero_add,khe];omega)
 simp only[zero_add] at h
 have he:=mu9 D w t u L g k
 unfold kdB kdE at *
 omega
end
end
end
section
set_option maxHeartbeats 580000
set_option maxRecDepth 14000
noncomputable section
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def charge(D w q k:ℕ)(i:ℕ×ℕ):ℤ:=
  ((q:ℤ)-((k-w:ℕ):ℤ))*(aln D w q k i:ℤ) +
   ((k-w-q:ℕ):ℤ)*(mBE D w k i:ℤ)
lemma mBK(D w k:ℕ):
  (kdB D w w (w/2) (D+w) 0 k:ℤ) ≤
   ∑q∈range (D+1), ∑i∈axa q w,charge D w q k i:=by
 have h:=Int.ofNat_le.mpr (mBL D w w (w/2) (D+w) 0 k (k-w))
 rw[kdD,kdC] at h
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h
 apply le_trans (le_sub_iff_add_le.mpr h)
 rw[Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
 apply Finset.sum_le_sum
 intro q hq
 rw[residual (Nat.le_of_lt_succ (mem_range.mp hq)),kcB,Nat.cast_sum,Nat.cast_sum]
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
lemma mBS{i:ℕ×ℕ}(hq:q≤D)(hi:i∈axa q w):
  ∑k∈range (w+(D+w)),((q:ℤ)-((k-w:ℕ):ℤ))*(aln D w q k i:ℤ) =
   (q:ℤ)*q-((∑k∈range (w+(D+w)-depth i),((k-w:ℕ):ℤ)) -
    ∑k∈range (w+(D+w)-depth i-q),((k-w:ℕ):ℤ)):=by
 have hi':depth i≤w:=(kd7.mp hi).2.2
 have he:
   ((range (w+(D+w))).filter (fun k=>k+depth i<w+(D+w)∧w+(D+w)≤k+depth i+q)) =
    Ico (w+(D+w)-depth i-q) (w+(D+w)-depth i):=by
  ext k
  simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
 simp only[aln,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero,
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
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
lemma mBT{i:ℕ×ℕ}(hi:i∈axa q w):
  ∑k∈range (w+(D+w)),((k-w-q:ℕ):ℤ)*(mBE D w k i:ℤ) =
   ∑k∈range (w+(D+w)-depth i),((k-(w+q):ℕ):ℤ):=by
 have hr:depth i≤w:=(kd7.mp hi).2.2
 have hx:=Nat.sub_le (w+(D+w)) (depth i)
 rw[←Finset.sum_subset (Finset.range_mono hx)
  (f:=fun k=>((k-w-q:ℕ):ℤ)*(mBE D w k i:ℤ)) (by
   intro k hk he
   simp only[mem_range] at hk he
   rw[mBE,if_neg (by omega),Nat.cast_zero,mul_zero])]
 refine Finset.sum_congr rfl fun k hk=> ?_
 rw[mem_range] at hk
 rw[mBE]
 split
 · rw[Nat.cast_one,mul_one,Nat.sub_sub]
 · rw[Nat.cast_zero,mul_zero,Nat.sub_eq_zero_of_le (by omega:k≤w+q),Nat.cast_zero]
def agx(D w q r:ℕ):ℤ:=
 let z:ℤ:=2*q+r-D-w
 z*(z+1)
lemma bgU{i:ℕ×ℕ}(hq:q≤D)(hi:i∈axa q w):
  2*(∑k∈range (w+(D+w)),charge D w q k i)=agx D w q (depth i):=by
 have hr:depth i≤w:=(kd7.mp hi).2.2
 unfold charge agx
 rw[Finset.sum_add_distrib,mBS hq hi,mBT hi,mul_add,mul_sub,mul_sub,
  tail_sum,tail_sum,tail_sum]
 have h1:((w+(D+w)-depth i-w:ℕ):ℤ)=(D:ℤ)+w-depth i:=by omega
 have h2:((w+(D+w)-depth i-q-w:ℕ):ℤ)=(D:ℤ)+w-depth i-q:=by omega
 have h3:((w+(D+w)-depth i-(w+q):ℕ):ℤ)=(D:ℤ)+w-depth i-q:=by omega
 rw[h1,h2,h3]
 ring
lemma penalty(D w:ℕ):
  2*(fug D w w (w/2) (D+w) 0:ℤ) ≤
   ∑q∈range (D+1), ∑i∈axa q w,agx D w q (depth i):=by
 unfold fug
 rw[Nat.cast_sum]
 have ht:=Finset.sum_le_sum (s:=range (w+(D+w))) (fun k _=>mBK D w k)
 refine(mul_le_mul_of_nonneg_left ht (by decide:(0:ℤ)≤2)).trans_eq ?_
 rw[Finset.sum_comm,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro q hq
 rw[Finset.sum_comm,Finset.mul_sum]
 exact Finset.sum_congr rfl fun i hi=>bgU (Nat.le_of_lt_succ (mem_range.mp hq)) hi
end
end
section
set_option maxHeartbeats 530000
set_option maxRecDepth 14000
noncomputable section
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def radius(w a:ℕ):=min a (w-a)
lemma mBP{R:Type} [AddCommMonoid R](q w:ℕ)(f:ℕ×ℕ→R):
  ∑s∈axa q w,f s =
  ∑a∈range (min q w+1), ∑i∈range (radius w a+1),f (a,i):=by
 rw[Finset.sum_sigma']
 refine Finset.sum_bij (fun x _=>⟨x.1,x.2⟩) ?_ ?_ ?_ ?_
 · intro x hx
   rw[kd7] at hx
   simp only[mem_sigma,mem_range,radius]
   omega
 · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
   have hi:i=a:=congrArg Sigma.fst h
   have hj:j=b:=congrArg (fun t=>t.2) h
   rw[hi,hj]
 · rintro ⟨a,i⟩ hx
   simp only[mem_sigma,mem_range,radius] at hx
   exact⟨(a,i),by simp only[kd7];omega,rfl⟩
 · intros;rfl
lemma mBH{R:Type} [AddCommMonoid R](D w:ℕ)(f:ℕ→ℕ→ℕ→R):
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
lemma j9O{R:Type} [AddCommMonoid R](D w:ℕ)(f:ℕ→ℕ×ℕ→R):
  (∑q∈range (D+1), ∑s∈axa q w,f q s) =
  ∑a∈range (w+1), ∑i∈range (radius w a+1), ∑q∈Ico a (D+1),f q (a,i):=by
 simp only[mBP]
 exact mBH D w (fun q a i=>f q (a,i))
def atoms(D w a:ℕ):ℕ:=(radius w a+1)*(D+1-a)
lemma kgB(D w:ℕ):
  fup D w w (w/2)= ∑a∈range (w+1),atoms D w a:=by
 unfold fup
 simp only[←mBQ,Finset.card_eq_sum_ones]
 rw[j9O]
 simp[Finset.sum_const,Nat.card_Ico,atoms]
end
end
section
set_option maxHeartbeats 670000
set_option maxRecDepth 14000
noncomputable section
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def aAY(x y:ℤ)(n:ℕ):ℤ:=
 let k:=(n:ℤ)
 k*(6*x*(x+1)+3*y*(2*x+1)*(k-1)+y^2*(k-1)*(2*k-1))
lemma blK(x y:ℤ)(n:ℕ):
  6*(∑i∈range n,(x+y*i)*(x+y*i+1))=aAY x y n:=by
 induction n with
 | zero=>simp[aAY]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold aAY
  push_cast
  ring
lemma mBF(x y:ℤ)(n:ℕ):
  2*(∑i∈range n,(x+y*i))=n*(2*x+y*(n-1)):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[sum_range_succ,mul_add,ih];push_cast;ring
lemma mBO(ha:a≤D):
  2*(∑q∈Ico a (D+1),(q:ℤ))=((D:ℤ)+1-a)*(D+a):=by
 rw[Finset.sum_Ico_eq_sum_range]
 have h:=mBF a 1 (D+1-a)
 simp only[one_mul,Nat.cast_add] at h ⊢
 rw[h,Nat.cast_sub (by omega:a≤D+1)]
 push_cast
 ring
lemma mBG(D w:ℕ)(f:ℕ→ℤ):
  (∑q∈range (D+1),f q*(mu2 q w w (w/2):ℤ)) =
   ∑a∈range (w+1), ∑i∈range (radius w a+1), ∑q∈Ico a (D+1),f q:=by
 rw[←j9O (f:=fun q _=>f q)]
 simp[mBQ,mul_comm]
lemma kgC(h:w≤D):
  2*(fuq D w w (w/2):ℤ) =
   ∑a∈range (w+1),(atoms D w a:ℤ)*(D+a):=by
 unfold fuq
 push_cast
 rw[mBG D w (fun x=>x),Finset.mul_sum]
 refine Finset.sum_congr rfl fun a ha=> ?_
 have hx:=(Nat.le_of_lt_succ (mem_range.mp ha)).trans h
 rw[Finset.mul_sum]
 simp only[mBO hx,Finset.sum_const,card_range,nsmul_eq_mul,atoms,
  Nat.cast_mul,Nat.cast_sub (by omega:a≤D+1)]
 push_cast
 ring
lemma mB9(D w:ℕ):
  2*(fur D w w (w/2):ℤ) =
   ∑a∈range (w+1),(atoms D w a:ℤ)*(2*a+radius w a):=by
 unfold fur
 simp only[←kd5,Nat.cast_sum]
 rw[j9O (f:=fun _ x=>(depth x:ℤ)),Finset.mul_sum]
 refine Finset.sum_congr rfl fun a ha=> ?_
 simp only[depth,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_add,
  ←Finset.mul_sum]
 have h:=mBF a 1 (radius w a+1)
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
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
lemma mBV(ha:a≤D)(w i:ℕ):
  3*(∑q∈Ico a (D+1),agx D w q (depth (a,i))) =
   ((D:ℤ)+1-a)*(((D:ℤ)-a)*(D-a+2)+3*((2*(a:ℤ)+i-w)*(2*a+i-w+1))):=by
 rw[Finset.sum_Ico_eq_sum_range]
 have h:=blK (3*a+i-D-w) 2 (D+1-a)
 have H (j:ℕ):agx D w (a+j) (depth (a,i)) =
   (3*(a:ℤ)+i-D-w+2*j)*(3*(a:ℤ)+i-D-w+2*j+1):=by
  unfold depth agx
  push_cast
  ring
 simp only[H]
 unfold aAY at h
 rw[Nat.cast_sub (by omega:a≤D+1)] at h
 push_cast at h
 apply mul_left_cancel₀ (by decide:(2:ℤ)≠0)
 linear_combination h
def aNp(D w a:ℕ):ℤ:=
 let r:ℤ:=radius w a
 let d:ℤ:=(D:ℤ)-a
 let z:ℤ:=4*a+r-2*w
 (atoms D w a:ℤ)*(4*d*(d+2)+r*(r+2)+3*z*(z+2))
lemma mBU(ha:a≤D)(w:ℕ):
  12*(∑i∈range (radius w a+1), ∑q∈Ico a (D+1),agx D w q (depth (a,i))) =
   aNp D w a:=by
 rw[show(12:ℤ)=4*3 by decide,mul_assoc,Finset.mul_sum]
 simp only[mBV ha,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
  nsmul_eq_mul,card_range]
 have h:=blK (2*a-w) 1 (radius w a+1)
 simp only[one_mul,sub_add_eq_add_sub] at h ⊢
 unfold aAY at h
 unfold aNp atoms
 rw[Nat.cast_mul,Nat.cast_sub (by omega:a≤D+1)]
 push_cast at h ⊢
 linear_combination 2*((D:ℤ)+1-a)*h
lemma ane(h:w≤D):
  24*(fug D w w (w/2) (D+w) 0:ℤ) ≤
   ∑a∈range (w+1),aNp D w a:=by
 have b:=penalty D w
 rw[j9O] at b
 rw[show(24:ℤ)=12*2 by decide,mul_assoc]
 apply(mul_le_mul_of_nonneg_left b (by decide:(0:ℤ)≤12)).trans_eq
 rw[Finset.mul_sum]
 exact Finset.sum_congr rfl fun a ha=>mBU ((Nat.le_of_lt_succ (mem_range.mp ha)).trans h) w
end
end
section
set_option maxHeartbeats 670000
set_option maxRecDepth 14000
noncomputable section
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def kap(S w a i:ℕ):ℤ:=(S:ℤ)+w-2*a+radius w a-2*i
def mB1(w a i:ℕ):ℤ:=(w:ℤ)-radius w a+i
def rowRank(S w q a i:ℕ):ℤ:=
 (((kap S w a i-q).toNat):ℤ)-((mB1 w a i-q).toNat:ℤ)
lemma mBZ{S i:ℕ}(hs:2*w≤S)(ha:a≤w)(hi:i≤radius w a):
  ((((S:ℤ)-q+w-2*a+radius w a-2*i -
     max 0 ((w:ℤ)-min q w-radius w a+i)).toNat):ℤ)=rowRank S w q a i:=by
 unfold rowRank kap mB1 radius
 unfold radius at hi
 omega
lemma mB0{S:ℕ}(hs:2*w≤S)(q:ℕ):
  (fuL S q w w (w/2):ℤ) =
   ∑a∈range (min q w+1), ∑i∈range (radius w a+1),rowRank S w q a i:=by
 have h (a:ℕ):min a (min (w-a) (w/2))=radius w a:=by
  unfold radius;omega
 simp only[fuL,min_assoc,min_self,h,Nat.cast_sum]
 refine Finset.sum_congr rfl fun a ha=>Finset.sum_congr rfl fun i hi=> ?_
 rw[mem_range] at ha hi
 exact mBZ hs (by omega) (by omega)
lemma mBX{S:ℕ}(hs:2*w≤S)(D:ℕ):
  (ftx S D w w (w/2):ℤ) =
   ∑a∈range (w+1), ∑i∈range (radius w a+1),
    ∑q∈Ico a (D+1),rowRank S w q a i:=by
 simp only[ftx,Nat.cast_sum,mB0 hs,mBH]
def mB4(x:ℤ):ℤ:=(x.toNat:ℤ)*(x.toNat+1:ℤ)
lemma mB6(x:ℤ):mB4 x-mB4 (x-1)=2*(x.toNat:ℤ):=by
 unfold mB4
 by_cases hx:x≤0
 · rw[show x.toNat=0 by omega,show(x-1).toNat=0 by omega];simp
 rw[show((x-1).toNat:ℤ)=x-1 by omega,show(x.toNat:ℤ)=x by omega]
 ring
lemma mB7(x:ℤ)(ha:a≤D+1):
  2*(∑q∈Ico a (D+1),((x-q).toNat:ℤ))=mB4 (x-a)-mB4 (x-D-1):=by
 rw[Finset.sum_Ico_eq_sum_range]
 have h (n:ℕ):
   2*(∑i∈range n,((x-(a+i:ℕ)).toNat:ℤ))=mB4 (x-a)-mB4 (x-a-n):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[sum_range_succ,mul_add,ih,←mB6]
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
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
lemma mB5{x:ℤ}(h:0≤x):mB4 x=x*(x+1):=by
 simp only[mB4,Int.toNat_of_nonneg h]
lemma mB8{x:ℤ}(h:x≤0):mB4 x=0:=by
 simp[mB4,show x.toNat=0 by omega]
lemma row_sum{i S:ℕ}(hi:i≤radius w a)(ha:a≤w)(hw:w≤D)
  (hs:2*w≤S):
  2*(∑q∈Ico a (D+1),rowRank S w q a i) =
   (kap S w a i-a)*(kap S w a i-a+1) -
   mB4 (kap S w a i-D-1) -
   (mB1 w a i-a)*(mB1 w a i-a+1):=by
 have h:a≤D+1:=by omega
 unfold rowRank
 rw[Finset.sum_sub_distrib,mul_sub,mB7 _ h,mB7 _ h]
 unfold mB1 kap radius
 unfold radius at hi
 rw[mB5 (x:=(S:ℤ)+w-2*a+min a (w-a)-2*i-a) (by omega),
   mB5 (x:=(w:ℤ)-min a (w-a)+i-a) (by omega),
   mB8 (x:=(w:ℤ)-min a (w-a)+i-D-1) (by omega),sub_zero]
lemma mBI(x:ℤ)(m:ℕ):
  6*(∑i∈range m,mB4 (x-2*i)) =
   aAY x (-2) (min m ((x+1).toNat/2)):=by
 let n:=min m ((x+1).toNat/2)
 have h:range n⊆range m:=range_mono (min_le_left _ _)
 have he: ∑i∈range n,mB4 (x-2*i)= ∑i∈range m,mB4 (x-2*i):=by
  apply Finset.sum_subset h
  intro i hi hi'
  simp only[mem_range,n] at hi hi'
  exact mB8 (by omega)
 rw[←he,←blK]
 congr 1
 apply Finset.sum_congr rfl
 intro i hi
 simp only[n,mem_range] at hi
 rw[mB5 (by omega)]
 ring
end
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
noncomputable section
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def dRs(S D w a:ℕ):ℤ:=
 let r:=radius w a
 let x:ℤ:=(S:ℤ)+w-3*a+r
 let y:ℤ:=(S:ℤ)+w-D-2*a+r-1
 let z:ℤ:=(w:ℤ)-a-r
 aAY x (-2) (r+1)-aAY y (-2) (min (r+1) ((y+1).toNat/2)) -
  aAY z 1 (r+1)
lemma mBW{S:ℕ}(ha:a≤w)(hw:w≤D)(hs:2*w≤S):
  12*(∑i∈range (radius w a+1), ∑q∈Ico a (D+1),rowRank S w q a i) =
   dRs S D w a:=by
 let r:=radius w a
 let x:ℤ:=(S:ℤ)+w-3*a+r
 let y:ℤ:=(S:ℤ)+w-D-2*a+r-1
 let z:ℤ:=(w:ℤ)-a-r
 have h (i:ℕ) (hi:i∈range (r+1)):
   2*(∑q∈Ico a (D+1),rowRank S w q a i) =
    (x + -2*i)*(x + -2*i+1)-mB4 (y-2*i)-(z+1*i)*(z+1*i+1):=by
  have ht:kap S w a i-a=x + -2*i:=by unfold kap x r;ring
  have hp:kap S w a i-D-1=y-2*i:=by unfold kap y r;ring
  have hb:mB1 w a i-a=z+1*i:=by unfold mB1 z r;ring
  rw[row_sum (Nat.le_of_lt_succ (mem_range.mp hi)) ha hw hs,ht,hp,hb]
 rw[show(12:ℤ)=6*2 by decide,mul_assoc,Finset.mul_sum,Finset.sum_congr rfl h,
   Finset.sum_sub_distrib,Finset.sum_sub_distrib,mul_sub,mul_sub,blK,mBI,
   blK]
 rfl
lemma mBY{S:ℕ}(hw:w≤D)(hs:2*w≤S):
  12*(ftx S D w w (w/2):ℤ) =
   ∑a∈range (w+1),dRs S D w a:=by
 rw[mBX hs,Finset.mul_sum]
 exact Finset.sum_congr rfl fun a ha=>mBW (Nat.le_of_lt_succ (mem_range.mp ha)) hw hs
end
end
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open Finset dRo.dRr dRo.dRq
open scoped BigOperators
variable{D w q k s b r a τ x M u:ℕ}
def aid(f:ℕ→ℤ):ℕ→ℤ
 | 0=>0
 | n+1=>aid f n+f n
lemma aie(f:ℕ→ℤ)(n:ℕ):
  aid f n= ∑a∈range n,f a:=by
 induction n with
 | zero=>simp[aid]
 | succ n ih=>rw[aid,ih,sum_range_succ]
structure Table where
 count:ℤ
 degree:ℤ
 aaP:ℤ
 ajE:ℤ
deriving DecidableEq
def table(D w:ℕ):Table:=
 let n:=w+1
 { count:=aid (fun a=>atoms D w a) n
   degree:=aid (fun a=>(atoms D w a:ℤ)*(D+a)) n
   aaP:=aid (fun a=>(atoms D w a:ℤ)*(2*a+radius w a)) n
   ajE:=aid (aNp D w) n }
def dRv(D w S:ℕ):=aid (dRs S D w) (w+1)
lemma mCa(D w:ℕ):
  (table D w).count=(fup D w w (w/2):ℤ):=by
 simp[table,kgB,aie]
lemma mCb(hw:w≤D):
  (table D w).degree=2*(fuq D w w (w/2):ℤ):=by
 simp only[table,aie,kgC hw]
lemma mCc(D w:ℕ):
  (table D w).aaP=2*(fur D w w (w/2):ℤ):=by
 simp only[table,aie,mB9]
lemma mCd(hw:w≤D):
  24*(fug D w w (w/2) (D+w) 0:ℤ)≤(table D w).ajE:=by
 simp only[table,aie]
 exact ane hw
lemma mCe{S:ℕ}(hw:w≤D)(hs:2*w≤S):
  dRv D w S=12*(ftx S D w w (w/2):ℤ):=by
 simp only[dRv,aie,mBY hw hs]
end
end
end dRp.dRn
