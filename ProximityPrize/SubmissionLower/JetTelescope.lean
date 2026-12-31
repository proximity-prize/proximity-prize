import ProximityPrize.SubmissionLower.JetA
import ProximityPrize.SubmissionLower.JetQuick
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1550000

namespace Aster71.Jet
section
open Finset
section
variable{w A L l ν ρ m M i C:ℕ}
section
def spanC(A L i:ℕ):=min (A-i) (L-2*i)

def slice(A L l ν ρ i r j:ℕ):=
 if j≤ i then
  ∑q∈range (spanC A L i+1),if ν*(q+j)+ρ*i≤r then
   l+spanC A L i-2*q-(j-((A-i)-(L-2*i)))+1 else 0
 else 0

def lost(A L l i j:ℕ):=
 if j≤ i then
  (spanC A L i+1)*(l+1-(j-((A-i)-(L-2*i))))
 else 0

theorem hist(f:ℕ→ℕ)(hm:0< m)(i:ℕ):
  (∑r∈range (i*m),f (r/m+1))=m * ∑j∈Icc 1 i,f j:=by
 rw[show Icc 1 i=Ico 1 (i+1) by ext;simp[Nat.lt_succ_iff],
  Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[Nat.succ_mul,sum_range_add,ih,sum_range_succ (f:=fun j=>f (1+j)),mul_add]
  congr 1
  have e:∀r∈range m,f ((i*m+r)/m+1)=f (1+i):=by
   intro r hr
   rw[mem_range] at hr
   rw[Nat.mul_comm i m,Nat.mul_add_div hm,Nat.div_eq_of_lt hr,add_zero,add_comm]
  rw[sum_congr rfl e,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]

theorem bounded_hist(f:ℕ→ℕ)(hm:0< m)(hi:i*m≤M)
  (hzero:∀j,i<j→f j=0):
  (∑r∈range M,f ((M-r+m-1)/m))=m * ∑j∈Icc 1 i,f j:=by
 rw[←sum_range_reflect, ←hist f hm]
 have ee:∀r∈range M,f ((M-(M-1-r)+m-1)/m)=f (r/m+1):=by
  intro r hr
  rw[mem_range] at hr
  rw[show M-(M-1-r)+m-1=r+m by omega,Nat.add_div_right _ hm]
 rw[sum_congr rfl ee]
 symm
 apply Finset.sum_subset (range_mono hi)
 intro a _ ha
 rw[mem_range] at ha
 exact hzero _ (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr (by omega)))

theorem diagonal(l C e:ℕ)(he:C+e≤l):
  (∑q∈range (C+1),(l+C-2*q-e+1))=(C+1)*(l+1-e):=by
 have h:(∑q∈range (C+1),(l+C-2*q-e+1)) +
   2*∑q∈range (C+1),q= ∑_∈range (C+1),(l+1-e+C):=by
  rw[mul_sum, ←sum_add_distrib]
  refine sum_congr rfl fun q hq=> ?_
  rw[mem_range] at hq
  omega
 rw[sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_add,
  mul_comm 2,Finset.sum_range_id_mul_two,Nat.add_sub_cancel] at h
 omega


theorem slice_eq(ha:i≤A)(hl:A≤l)(hν:m+ρ=ν)
  (hM:3*ν*A≤M)(hm:0< m){r:ℕ}(hr:r<M):
  slice A L l ν ρ i r ((M-r+m-1)/m) =
   lost A L l i ((M-r+m-1)/m):=by
 let j:=(M-r+m-1)/m
 unfold slice lost
 split
 · rename_i hj
   change j≤ i at hj
   have cap:spanC A L i+i≤A:=by unfold spanC;omega
   have hc:M≤r+j*m:=by
    have hs:=Nat.mod_lt (M-r+m-1) hm
    have ht:=Nat.mod_add_div (M-r+m-1) m
    rw[mul_comm m] at ht
    dsimp[j]
    omega
   have hb:∀q∈range (spanC A L i+1),ν*(q+j)+ρ*i≤r:=by
    intro q hq
    rw[mem_range] at hq
    have hx:=Nat.mul_le_mul_left ν (show q+j≤A by omega)
    have hi:=Nat.mul_le_mul_left ρ ha
    have hu:=Nat.mul_le_mul_right m (hj.trans ha)
    have hv:m*A+ρ*A=ν*A:=by rw[←add_mul,hν]
    rw[mul_comm A m] at hu
    rw[mul_assoc] at hM
    omega
   refine(sum_congr rfl (g:=fun q=>l+spanC A L i-2*q-(j-((A-i)-(L-2*i)))+1)
    (fun q hq=>if_pos (hb q hq))).trans ?_
   exact diagonal _ _ _ (by omega)
 · rfl


theorem mass(ha:i≤A)(hs:2*i≤L)(hl:A≤l)(hν:m+ρ=ν)
  (hM:3*ν*A≤M)(hm:0< m):
  (∑r∈range M,slice A L l ν ρ i r ((M-r+m-1)/m)) =
   m*((spanC A L i+1)*((l+1)*i-(min i (L-A)+1).choose 2)):=by
 have hc:i*m≤M:=by
  have hx:=Nat.mul_le_mul (show m≤ν by omega) ha
  rw[mul_comm _ m]
  rw[mul_assoc] at hM
  omega
 rw[sum_congr rfl (fun r hr=>slice_eq (L:=L) ha hl hν hM hm (mem_range.mp hr)),
  bounded_hist _ hm hc (fun j hj=>by simp[lost,not_le.mpr hj])]
 congr 1
 rw[spanC, ←col_sum _ _ _ _ ha hs hl]
 refine sum_congr rfl fun j hj=> ?_
 rw[lost,if_pos (mem_Icc.mp hj).2]<;>rfl


end
section
theorem index_weight(l C:ℕ)(hl:C≤l):
  (∑q∈range (C+1),(q*(l+C-2*q+1)+(q+1).choose 2)) =
   (l+1)*∑q∈range (C+1),q:=by
 induction C with
 | zero=>simp
 | succ C ih=>
  specialize ih (by omega)
  have key:(∑q∈range (C+1),(q*(l+(C+1)-2*q+1)+(q+1).choose 2)) =
    (l+1)*(∑q∈range (C+1),q) + ∑q∈range (C+1),q:=by
   rw[←ih, ←sum_add_distrib]
   refine sum_congr rfl fun q hq=> ?_
   rw[mem_range] at hq
   rw[show l+(C+1)-2*q+1=l+C-2*q+1+1 by omega,mul_add,mul_one]
   omega
  have hn:=sum_range_id_mul_two (C+1)
  rw[Nat.add_sub_cancel] at hn
  have ht:((C+1)+1).choose 2*2=(C+2)*(C+1):=by
   simpa[Nat.choose_one_right] using (Nat.add_one_mul_choose_eq (C+1) 1).symm
  have hw:(∑q∈range (C+1),q)+((C+1)+1).choose 2=(C+1)*(C+1):=by
   ring_nf at hn ht ⊢
   omega
  have hv:(C+1)*(l+(C+1)-2*(C+1)+1)+(C+1)*(C+1)=(l+1)*(C+1):=by
   rw[←mul_add,show l+(C+1)-2*(C+1)+1+(C+1)=l+1 by omega,mul_comm]
  rw[sum_range_succ,key,sum_range_succ (fun q=>q) (C+1),mul_add (l+1) _ (C+1)]
  omega

theorem stair(t M v:ℕ)(ht:t≤M):
  (∑r∈range M,if t≤r then v else 0)+t*v=M*v:=by
 have hh:(∑r∈range M,if t≤r then v else 0)
   + (∑r∈range t,v)= ∑_∈range M,v:=by
  have hh: ∑r∈range t,v= ∑r∈range M,if r<t then v else 0:=by
   rw[←sum_filter]
   have hs:(range M).filter (fun x=>x<t)=range t:=by
    ext;simp only[mem_filter,mem_range];omega
   rw[hs]
  rw[hh,←sum_add_distrib]
  refine sum_congr rfl fun q hq=> ?_
  split_ifs<;>omega
 simpa only[sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using hh

def xMass(A L i:ℕ):= ∑q∈range (spanC A L i+1),q
def xPole(A L i:ℕ):= ∑q∈range (spanC A L i+1),(q+1).choose 2


theorem old_slice(ha:i≤A)(hl:A≤l)(hν:m+ρ=ν)(hM:3*ν*A≤M):
  (∑r∈range M,slice A L l ν ρ i r 0)
   + (ν*((l+1)*xMass A L i)+ρ*((l+1)*((spanC A L i+1)*i))) =
   M*((l+1)*(spanC A L i+1))+ν*xPole A L i:=by
 let C:=spanC A L i
 let F (q:ℕ):=l+C-2*q+1
 have hc:C+i≤A:=by unfold C spanC;omega
 have hst (q:ℕ) (hq:q∈range (C+1)):ν*q+ρ*i≤M:=by
  rw[mem_range] at hq
  have hu:=Nat.mul_le_mul_left ν (show q+i≤A by omega)
  rw[mul_add] at hu
  have hi:=Nat.mul_le_mul_right i (show ρ≤ν by omega)
  rw[mul_assoc] at hM
  omega
 have hh:=sum_congr (rfl:range (C+1)=_) (fun q hq=>stair _ M (F q) (hst q hq))
 rw[sum_add_distrib] at hh
 have hl':(∑q∈range (C+1),F q)=(C+1)*(l+1):=by
  simpa only[Nat.sub_zero] using diagonal l C 0 (by omega)
 have hw:=index_weight l C (by omega)
 rw[sum_add_distrib] at hw
 have he:(∑q∈range (C+1),(ν*q+ρ*i)*F q) =
   ν*(∑q∈range (C+1),q*F q)+(ρ*i)*(∑q∈range (C+1),F q):=by
  simp only[add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]
 rw[he, ←Finset.mul_sum,hl'] at hh
 simp only[slice,Nat.zero_le,if_true,Nat.add_zero,Nat.zero_sub,Nat.sub_zero]
 rw[sum_comm]
 change (∑q∈range (C+1), ∑r∈range M,if ν*q+ρ*i≤r then F q else 0) +
  (ν*((l+1)*∑q∈range (C+1),q)+ρ*((l+1)*((C+1)*i))) =
  M*((l+1)*(C+1))+ν*∑q∈range (C+1),(q+1).choose 2
 rw[←hw]
 change (∑q∈range (C+1), ∑r∈range M,if ν*q+ρ*i≤r then F q else 0) +
  (ν*((∑q∈range (C+1),q*F q)+(∑q∈range (C+1),(q+1).choose 2)) +
   ρ*((l+1)*((C+1)*i)))=_
 ring_nf at hh ⊢
 omega


def localSize(A L w:ℕ):= ∑i∈range (w+1),(spanC A L i+1)
def localDepth(A L w:ℕ):=
 ∑i∈range (w+1),(xMass A L i+(spanC A L i+1)*i)
def localPoles(A L w:ℕ):= ∑i∈range (w+1),xPole A L i
def localP1(A L w:ℕ):= ∑i∈range (w+1),(spanC A L i+1)*(min i (L-A)+1).choose 2

theorem cap_choose(hi:i≤l):
  (min i (L-A)+1).choose 2≤(l+1)*i:=by
 have hu:=Nat.mul_le_mul (show min i (L-A)+1≤l+1 by omega)
  (show min i (L-A)≤ i by omega)
 rw[Nat.choose_two_right,Nat.add_sub_cancel]
 omega

theorem slice_rank(ha:i≤A)(hs:2*i≤L)(hl:A≤l)(hν:m+ρ=ν)
  (hM:3*ν*A≤M)(hm:0<m):
  (∑r∈range M,slice A L l ν ρ i r 0)
   + ν*((l+1)*(xMass A L i+(spanC A L i+1)*i)) =
  (∑r∈range M,slice A L l ν ρ i r ((M-r+m-1)/m))
   + M*((l+1)*(spanC A L i+1))+ν*xPole A L i +
   m*((spanC A L i+1)*(min i (L-A)+1).choose 2):=by
 rw[mass ha hs hl hν hM hm]
 have hv:=old_slice (L:=L) ha hl hν hM
 have hc:=Nat.sub_add_cancel (cap_choose (A:=A) (L:=L) (ha.trans hl))
 have hw:=congrArg (fun n=>m*((spanC A L i+1)*n)) hc
 rw[←hν] at hv ⊢
 ring_nf at hv hw ⊢
 omega

theorem rank_eq{rank:ℕ}(hA:w≤A)(hL:2*w≤L)(hl:A≤l)
  (hν:m+ρ=ν)(hM:3*ν*A≤M)(hm:0<m)
  (hr:rank+(∑r∈range M,layerSize A L w l ν ρ r ((M-r+m-1)/m)) =
   ∑r∈range M,layerSize A L w l ν ρ r 0):
  rank+ν*((l+1)*localDepth A L w) =
   M*((l+1)*localSize A L w)+ν*localPoles A L w+m*localP1 A L w:=by
 have each (i:ℕ) (hi:i∈range (w+1)):=slice_rank (i:=i) (L:=L)
  (by rw[mem_range] at hi;omega) (by rw[mem_range] at hi;omega) hl hν hM hm
 have hu:=sum_congr rfl each
 simp only[sum_add_distrib, ←Finset.mul_sum] at hu
 change rank+(∑r∈range M, ∑i∈range (w+1),slice A L l ν ρ i r ((M-r+m-1)/m)) =
  ∑r∈range M, ∑i∈range (w+1),slice A L l ν ρ i r 0 at hr
 rw[sum_comm,sum_comm (s:=range M) (t:=range (w+1))] at hr
 rw[←hr] at hu
 unfold localDepth localSize localPoles localP1
 simp only[sum_add_distrib]
 omega
end
end
section
def grid(f:ℕ→ℕ→ℕ→ℕ)(a w z p R L:ℕ):=
 ∑r∈range (rowCap w z p R+1), ∑k∈range (colCap w p R r+1),
  f (a-r-k) (L-2*(r+k)) (w-2*k-3*r)

def flatDepth:=grid localDepth
def flatSize:=grid localSize
def flatP1:=grid localP1
def flatPoles:=grid localPoles

def localIndex(A L w:ℕ):= ∑i∈range (w+1),(spanC A L i+1)*i
def flatIndex:=grid localIndex

variable{a w z p R A L l m ρ ν M:ℕ}
theorem rank_all(rank:ℕ→ℕ→ℕ)
  (hw:2*w≤a)(hL:2*w≤L)(hl:a≤l)
  (hν:m+ρ=ν)(hM:3*ν*a≤M)(hm:0<m)
  (hr:∀r∈range (rowCap w z p R+1), ∀k∈range (colCap w p R r+1),
   let f:=layerSize (a-r-k) (L-2*(r+k)) (w-2*k-3*r) l ν ρ
   rank r k+(∑s∈range M,f s ((M-s+m-1)/m))= ∑s∈range M,f s 0):
  (∑r∈range (rowCap w z p R+1),∑k∈range (colCap w p R r+1),rank r k)
    + ν*((l+1)*flatDepth a w z p R L) =
  M*((l+1)*flatSize a w z p R L)+ν*flatPoles a w z p R L+m*flatP1 a w z p R L:=by
 unfold flatDepth flatSize flatPoles flatP1 grid
 simp only[Finset.mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun r hr'=>sum_congr rfl fun k hk=> ?_
 exact rank_eq (by omega) (by omega) (by omega) hν
  ((Nat.mul_le_mul_left _ (show a-r-k≤a by omega)).trans hM) hm (hr r hr' k hk)

theorem local_index_eq(hw:w≤A)(hl:A≤l):
  sumColumn A L l w+localP1 A L w=(l+1)*localIndex A L w:=by
 unfold sumColumn localP1 localIndex
 rw[←sum_add_distrib,Finset.mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 unfold column spanC
 rw[←mul_add,Nat.sub_add_cancel (cap_choose (by omega))]
 ring

theorem index_eq(hw:2*w≤a)(hl:a≤l):
  first a w z p R L l+flatP1 a w z p R L=(l+1)*flatIndex a w z p R L:=by
 unfold first flatP1 flatIndex grid
 simp only[Finset.mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun r hr=>sum_congr rfl fun k hk=> ?_
 exact local_index_eq (by omega) (by omega)

end
end
section
theorem pole_subtract
  {z b κ h m t s C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁ F₀ F₁ B₀ B₁ J₀ J₁ I₀ I₁:ℕ}
  (h₀:t+h*(z*B₀)=h*b*(z*C₀)+h*E₀+m*J₀)
  (h₁:s+h*(z*B₁)+κ*(z*C₁)=h*b*(z*C₁)+h*E₁+m*J₁)
  (hm:m≤h)(hj:J₁≤J₀)
  (hf₀:F₀+J₀=z*I₀)(hf₁:F₁+J₁=z*I₁)
  (ht₀:B₀+P₀=T₀+I₀)(ht₁:B₁+P₁=T₁+I₁):
  t+h*(z*T₀)+h*F₀+h*(z*(b*C₁+P₁)+E₁) ≤
   s+h*(z*T₁)+h*F₁+z*κ*C₁+h*(z*(b*C₀+P₀)+E₀):=by
 have hw:m*J₀+h*J₁≤h*J₀+m*J₁:=by
  have ht:=Nat.mul_le_mul_right (J₀-J₁) hm
  rw[Nat.mul_sub,Nat.mul_sub] at ht
  have h':=Nat.mul_le_mul_left h hj
  omega
 have he₀:=congrArg (h * ·) hf₀
 have he₁:=congrArg (h * ·) hf₁
 have hb₀:=congrArg (fun d=>h*(z*d)) ht₀
 have hb₁:=congrArg (fun d=>h*(z*d)) ht₁
 ring_nf at hw he₀ he₁ hb₀ hb₁ h₀ h₁ ⊢
 omega
end
section
open Finset
section
theorem grow{A B:ℕ}{f g:ℕ→ℕ}(hAB:A≤B)(h:∀i≤A,f i≤g i):
  (∑i∈range (A+1),f i)≤ ∑i∈range (B+1),g i:=by
 apply(sum_le_sum (s:=range (A+1)) (g:=g) (by
  intro i hi
  rw[mem_range] at hi
  exact h i (by omega))).trans
 exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by simp)

theorem flatP1_mono{a w z p R L a' w' z' p' R' L':ℕ}
  (ha:a'≤a)(hw:w'≤w)(hz:z'≤z)(hp:p'≤p)(hR:R'≤R)
  (hL:L'≤L)(hd:L'-a'≤L-a)(ht:w'≤a'):
  flatP1 a' w' z' p' R' L'≤flatP1 a w z p R L:=by
 unfold flatP1 grid localP1
 refine grow (by unfold rowCap;omega) fun r hr=>
  grow (by unfold colCap;omega) fun k hk=>
  grow (by omega) fun i hi=> ?_
 apply Nat.mul_le_mul
 · unfold spanC
   omega
 · unfold rowCap at hr
   unfold colCap at hk
   exact Nat.choose_le_choose 2 (by omega)

end
section
def rowA(a:ℕ)(q:ℕ×ℕ):=a-q.2-q.1
def rowL(L:ℕ)(q:ℕ×ℕ):=L-2*(q.2+q.1)
def rowW(w:ℕ)(q:ℕ×ℕ):=w-2*q.1-3*q.2
def rowEmb:(Σ _:ℕ,ℕ) ↪ (ℕ×ℕ) where
 toFun u:=(u.2,u.1)
 inj':=by rintro ⟨a,b⟩ ⟨c,d⟩ h;simp at h;simp[h]

def rowPairs(w z p R:ℕ):=
 ((range (rowCap w z p R+1)).sigma (fun r=>range (colCap w p R r+1))).map rowEmb

theorem mem_rowPairs{q:ℕ×ℕ}{w z p R:ℕ}:
  q∈rowPairs w z p R↔
   q.2∈range (rowCap w z p R+1)∧q.1∈range (colCap w p R q.2+1):=by
 rw[rowPairs,mem_map]
 rcases q with ⟨k,r⟩
 constructor
 · rintro ⟨⟨s,j⟩,h,e⟩
   change (j,s)=(k,r) at e
   cases e
   exact mem_sigma.mp h
 · intro h
   exact⟨⟨r,k⟩,mem_sigma.mpr h,rfl⟩

theorem rowPairs_sum(w z p R:ℕ)(f:ℕ×ℕ→ℕ):
  (∑q:rowPairs w z p R,f q) =
   ∑r∈range (rowCap w z p R+1), ∑k∈range (colCap w p R r+1),f (k,r):=by
 rw[Finset.sum_coe_sort]
 unfold rowPairs
 rw[sum_map,sum_sigma]
 rfl

end
end
end Aster71.Jet

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1100000

noncomputable section
namespace Aster71.Jet
open Finset
open scoped Classical
abbrev Expo:=Fin 4 →₀ ℕ
def digit(q i k r:ℕ):Expo:=
 Finsupp.equivFunOnFinite.symm ![q,i,k,r]

theorem digit_eq(x:Expo):digit (x 0) (x 1) (x 2) (x 3)=x:=by
 ext j
 fin_cases j<;>simp[digit]

def Cut(a w z p R L:ℕ)(x:Expo):=
 x 0+x 1+x 2+x 3≤a∧x 1+2*x 2+3*x 3≤w∧x 3≤z ∧
  x 2+x 3≤p∧x 2+2*x 3≤R∧x 0+2*(x 1+x 2+x 3)≤L

variable{a w z p R L:ℕ}{s:Finset Expo}

theorem cut_iff(ha:w≤a)(hL:2*w≤L)(q i k r:ℕ):
  Cut a w z p R L (digit q i k r)↔
   r∈range (rowCap w z p R+1)∧k∈range (colCap w p R r+1) ∧
   i∈range (w-2*k-3*r+1)∧q∈range (spanC (a-r-k) (L-2*(r+k)) i+1):=by
 simp only[Cut,mem_range,rowCap,colCap,spanC]
 change q+i+k+r≤a∧i+2*k+3*r≤w∧r≤z∧k+r≤p∧k+2*r≤R∧q+2*(i+k+r)≤L↔_
 omega

theorem row_cut_iff(ha:w≤a)(hL:2*w≤L)(x:Expo):
  Cut a w z p R L x↔
    (x 2,x 3)∈rowPairs w z p R ∧
    x 0+x 1≤rowA a (x 2,x 3) ∧
    x 0+2*x 1≤rowL L (x 2,x 3)∧x 1≤rowW w (x 2,x 3):=by
 rw[mem_rowPairs]
 simp only[Cut,mem_range,rowCap,colCap,rowA,rowL,rowW]
 omega

abbrev Quad:=Σ _:ℕ,Σ _:ℕ,Σ _:ℕ,ℕ
def decodeCut(x:Expo):Quad:=⟨x 3,x 2,x 1,x 0⟩
def encodeCut(v:Quad):Expo:=digit v.2.2.2 v.2.2.1 v.2.1 v.1
def gridSet(a w z p R L:ℕ):Finset Quad:=
 (range (rowCap w z p R+1)).sigma fun r=>
  (range (colCap w p R r+1)).sigma fun k=>
   (range (w-2*k-3*r+1)).sigma fun i=>range (spanC (a-r-k) (L-2*(r+k)) i+1)

theorem cut_grid(ha:w≤a)(hL:2*w≤L)(v:Quad):
  Cut a w z p R L (encodeCut v)↔v∈gridSet a w z p R L:=by
 simp only[gridSet,mem_sigma,encodeCut,cut_iff ha hL]


theorem cut_sum_eq(ha:w≤a)(hL:2*w≤L)
  (hs:∀x,x∈s↔Cut a w z p R L x)(f:Expo→ℕ):
  (∑x∈s,f x) =
   ∑r∈range (rowCap w z p R+1), ∑k∈range (colCap w p R r+1),
    ∑i∈range (w-2*k-3*r+1), ∑q∈range (spanC (a-r-k) (L-2*(r+k)) i+1),
    f (digit q i k r):=by
 have h:(∑x∈s,f x)= ∑v∈gridSet a w z p R L,f (encodeCut v):=by
  refine Finset.sum_bij' (fun x _=>decodeCut x) (fun v _=>encodeCut v) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw[←cut_grid ha hL,show encodeCut (decodeCut x)=x from digit_eq x]
    exact(hs x).mp hx
  · intro v hv
    exact(hs _).mpr ((cut_grid ha hL v).mpr hv)
  · exact fun x _=>digit_eq x
  · rintro ⟨r,k,i,q⟩ _
    rfl
  · exact fun x _=>congrArg f (digit_eq x).symm
 rw[h]
 simp only[gridSet,Finset.sum_sigma,encodeCut]

theorem cut_count(ha:w≤a)(hL:2*w≤L)
  (hs:∀x,x∈s↔Cut a w z p R L x):
  flatSize a w z p R L=s.card:=by
 have h:=cut_sum_eq ha hL hs (fun _=>1)
 simp only[sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one] at h
 exact h.symm

theorem cut_poles(ha:w≤a)(hL:2*w≤L)
  (hs:∀x,x∈s↔Cut a w z p R L x):
  flatPoles a w z p R L=∑x∈s,(x 0+1).choose 2:=
 (cut_sum_eq ha hL hs (fun x=>(x 0+1).choose 2)).symm



theorem cut_depth(ha:w≤a)(hL:2*w≤L)
  (hs:∀x,x∈s↔Cut a w z p R L x):
  flatDepth a w z p R L+(∑x∈s,(x 1+x 2+x 3)) =
   (∑x∈s,(x 0+x 1+x 2+x 3))+flatIndex a w z p R L:=by
 have hm:flatDepth a w z p R L=(∑x∈s,x 0)+flatIndex a w z p R L:=by
  rw[cut_sum_eq ha hL hs]
  unfold flatDepth flatIndex grid localDepth localIndex xMass
  simp only[sum_add_distrib]
  rfl
 rw[hm,add_right_comm]
 congr 1
 rw[←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 omega

end Aster71.Jet
end
