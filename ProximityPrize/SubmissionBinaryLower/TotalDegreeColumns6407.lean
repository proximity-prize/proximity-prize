import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import Mathlib.Algebra.BigOperators.Intervals
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucF
section
open Polynomial ubi ubw uby
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
section
open Polynomial ubi
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
local notation "PP" R => Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
noncomputable def Bmo (d:ℕ) (P:PP R):PP R:=
 homogenize d (∑ k∈Finset.range (d+1),monomial k ((P.coeff k).coeff (d-k)))
theorem uto (d k j:ℕ) (P:PP R):
  ((Bmo d P).coeff k).coeff j=if k+j=d then (P.coeff k).coeff j else 0:=by
 unfold Bmo
 rw[Jos]
 split_ifs with h
 .simp only[finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  rw[Finset.sum_eq_single k]
  .simp[show d-k=j by omega]
  .intro i _ ne
   simp[ne]
  .intro hn
   exact False.elim (hn (Finset.mem_range.mpr (by omega)))
 .rfl
theorem u2e (d:ℕ) (P:PP R):Homogeneous d (Bmo d P):=
 IBw _ _
theorem ICV {P:PP R} {d:ℕ} (h:Homogeneous d P):
  Bmo d P=P:=by
 ext k j
 rw[uto]
 split_ifs with e
 .rfl
 .exact (h k j e).symm
theorem GTp (P:PP R) (T:ℕ)
  (bound:∀ k j,k+j>T->(P.coeff k).coeff j=0):
  (∑ d∈Finset.range (T+1),Bmo d P)=P:=by
 ext k j
 simp only[finsetSum_coeff,uto]
 by_cases h:k+j<=T
 .rw[Finset.sum_eq_single (k+j)]
  .simp
  .intro i _ ne
   simp[Ne.symm ne]
  .intro hn
   exact False.elim (hn (Finset.mem_range.mpr (by omega)))
 .rw[bound k j (by omega)]
  apply Finset.sum_eq_zero
  intro d hd
  have le:d<=T:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  simp[show k+j≠d by omega]
end Ring
section FF9
variable {K:Type*} [CommRing K]
theorem Scz (P:Wa K) (d:ℕ):
  ADM (Bmo d P)=Bmo d (ADM P):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 rw[uto]
 cases k with
 | zero=>
  simp only[uhv,ite_true,add_zero,ATa,uto,zero_add]
  split_ifs<;>simp[*]
 | succ k=>
  simp only[uhv,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,
   coeff_add,ATa,coeff_derivative,uto]
  have e:k+(j+1)=d↔k+1+j=d:=by omega
  by_cases h:k+1+j=d
  .have he:=e.mpr h
   rw[if_pos h,if_pos h,if_pos he]
  .have he:¬ k+(j+1)=d:=fun hh=>h (e.mp hh)
   rw[if_neg h,if_neg h,if_neg he,derivative_zero,zero_mul,add_zero]
theorem Sc2 (w:ℕ) (P:Wa K) (d:ℕ):
  AAE w (Bmo d P)<=AAE w P:=by
 apply (ug4 _ _ _).mpr
 intro k j i ne
 apply (ug4 _ _ _).mp le_rfl k j i
 rw[uto] at ne
 split_ifs at ne
 .exact ne
 .exact (ne (coeff_zero i)).elim
theorem Sc1 (P:Wa K) (d:ℕ):
  (Bmo d P).natDegree<=P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro k hk
 ext j
 rw[uto,coeff_eq_zero_of_natDegree_lt hk,coeff_zero]
 simp
end FF9
end
section
open Polynomial ubi ubw
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
local notation "PP" R => Polynomial (Polynomial R)
local notation (priority := high) "X" => Polynomial.X
section Ring
variable {R:Type*} [CommRing R]
theorem ICU {P:PP R} {d:ℕ} (h:Homogeneous d P) (e:ℕ):
  Bmo e P=if e=d then P else 0:=by
 by_cases eq:e=d
 .subst e
  rw[if_pos rfl,ICV h]
 .rw[if_neg eq]
  ext k j
  rw[uto]
  split_ifs with a
  .rw[h k j (by omega)]
   simp
  .simp
theorem JqN {ι:Type*} (S:Finset ι) (f:ι->PP R) (d:ℕ):
  Bmo d (∑ i∈S,f i)=∑ i∈S,Bmo d (f i):=by
 ext k j
 by_cases h:k+j=d<;>simp[uto,finsetSum_coeff,h]
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
end Field
end
section
open scoped Classical BigOperators
section
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K] [CharP K 2]
def ABY (e:ℕ×ℕ×ℕ×ℕ):ℕ:=e.1+(2*e.2.2.1+e.2.1)
end
section
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
def MG (J d:ℕ):ℕ:=d-J
def tax (w t J d:ℕ):ℕ:=MG J d*(w-1+t)
abbrev Diagonal (w W s J t d:ℕ):=
 UK w (W-tax w t J d) (s-MG J d)
end
end
end
section
open Polynomial ubi ubw uby
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
def IvM (w W s J t d:ℕ) (e:Diagonal w W s J t d):Prop:=
 ABY e.val=d-MG J d/\tax w t J d<=W/\MG J d<=s
abbrev Epm (w W s J t:ℕ):=
 Σ d:Fin (W+1),{e:Diagonal w W s J t d.val//IvM w W s J t d.val e}
noncomputable instance (w W s J t:ℕ):Fintype (Epm w W s J t):=inferInstance
end
end ProximityPrize.SubmissionBinaryLower.ucF
end
section
namespace ProximityPrize.SubmissionBinaryLower.urJ
open Polynomial ubi ubw
open uck ucz udC
open ueF ug8
set_option maxHeartbeats 1800000
variable {K Reg Bad V:Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
variable {w W s q T:ℕ}
abbrev OrZ (Reg Bad:Type*) (s m b J T H:ℕ):=
 (Reg × ubo.ATL m s b J (T+s*H)) ⊕
  (Σ _i:Bad,Σ a:Fin b,↥(EHW s J T H a.val))
variable (F:Wa (Polynomial K)) (rx:Reg->K) (ry:Reg->K[X])
variable (bx:Bad->K) (byv:Bad->K[X]) (bf:Bad->(AEG K)[X]) (a L:Bad->AEG K)
variable (m b J H:ℕ) (d:Bad->ℕ)
end ProximityPrize.SubmissionBinaryLower.urJ
namespace ProximityPrize.SubmissionBinaryLower.uBQp
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uACr udC ueF
open ug8 ukL umH urJ
open scoped BigOperators
set_option maxHeartbeats 2200000
variable {K I R B:Type*} [Field K] [CharP K 2] [Fintype I] [Fintype R] [Fintype B]
variable {w W WF s q T H:ℕ}
end ProximityPrize.SubmissionBinaryLower.uBQp
namespace ProximityPrize.SubmissionBinaryLower.ueS
open ubi ubw ukq
open scoped BigOperators
set_option maxHeartbeats 1600000
def tri (n:ℕ):=(Finset.range n).biUnion fun a=>(Finset.range (n-a)).image fun b=>(a,b)
private theorem even_sum (n:ℕ):(∑ i∈Finset.range n,2*i)=n*(n-1):=by
 rw[<-Finset.mul_sum,mul_comm,Finset.sum_range_id_mul_two]
private theorem Frq (n:ℕ):
  3*(∑ a∈Finset.range n,∑ b∈Finset.range (n-a),2*b)+n=n^3:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ']
  simp only[Nat.add_sub_add_right,Nat.sub_zero,even_sum (n+1),Nat.add_sub_cancel]
  nlinarith only[ih]
theorem OuX (n j:ℕ):
  (∑ p∈tri n,(j+2*p.2))=j*(n*(n+1)/2)+(n^3-n)/3:=by
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,show (tri n).card=n*(n+1)/2 from IeE n,mul_comm _ j]
 congr 1
 unfold tri
 rw[Finset.sum_biUnion]
 .trans ∑ a∈Finset.range n,∑ b∈Finset.range (n-a),2*b
  .apply Finset.sum_congr rfl;intro a _
   rw[Finset.sum_image (by intro x _ y _ h;exact (Prod.mk.inj h).2)]
  .have hc:=Frq n;omega
 .intro a _ b _ h
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left]
  rintro u huv hv
  obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp huv
  obtain ⟨r,_,e⟩:=Finset.mem_image.mp hv
  exact h (Prod.mk.inj e).1.symm
def basic (q n:ℕ):=q*(n*(n+1)/2)+(n^3-n)/3
def high (q n k:ℕ):=n*(k*(q+2)+k*(k-1)/2)+k*(n*(n-1))
theorem Onp (q n endJ:ℕ):
  (∑ j∈Finset.Ico 2 endJ,∑ b∈Finset.range n,(q+j+2*b))=high q n (endJ-2):=by
 rw[Finset.sum_Ico_eq_sum_range]
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,even_sum]
 simp[high,Finset.sum_const,smul_eq_mul,<-Finset.mul_sum,Finset.sum_range_id]
 <;>ring_nf
 rw[<-Finset.mul_sum,Finset.sum_range_id]
def Sv (m s:ℕ):=
 ∑ q∈Finset.range (min (s+1) m),
  let n:=m-q
  basic q n+(if q+1<=s then basic (q+1) n else 0)+
   (if q+2<=s then high q n (s-q+1-2) else 0)
theorem ICG (m s:ℕ):(∑ i:AAY m s,A1d i.1)=Sv m s:=by
 rw[Finset.sum_coe_sort]
 unfold uvv Sv
 rw[Finset.sum_biUnion]
 .apply Finset.sum_congr rfl
  intro q hq
  have O9X:q<min (s+1) m:=Finset.mem_range.mp hq
  let mq:=m-q
  let tri:=(Finset.range mq).biUnion fun a=>(Finset.range (mq-a)).image fun b=>(a,b)
  let S0:=tri.image fun ab=>(q,0,ab.1,ab.2)
  let S1:=if q+1<=s then tri.image fun ab=>(q,1,ab.1,ab.2) else ∅
  let S2:=if q+2<=s then
    (Finset.Ico 2 (s-q+1)).biUnion fun j=>(Finset.range mq).image fun b=>(q,j,0,b)
   else ∅
  have I8D:Disjoint S0 S1:=by
   rw[Finset.disjoint_left];intro x hx0 hx1
   simp only[S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,rfl⟩
   dsimp[S1] at hx1;split_ifs at hx1 with h
   .simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩;simp at h'
   .simp at hx1
  have IuF:Disjoint (S0 ∪ S1) S2:=by
   rw[Finset.disjoint_left];intro x hx01 hx2
   dsimp[S2] at hx2;split_ifs at hx2 with h
   .simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image] at hx2
    rcases hx2 with ⟨j,hj,_,_,rfl⟩
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    .simp only[S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,h'⟩
     have:j=0:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
    .dsimp[S1] at hx1;split_ifs at hx1 with h1
     .simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩
      have:j=1:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
     .simp at hx1
   .simp at hx2
  change (∑ x∈S0 ∪ S1 ∪ S2,A1d x)=_
  rw[Finset.sum_union IuF,Finset.sum_union I8D]
  have small (j:ℕ):(∑ e∈tri.image (fun ab=>(q,j,ab.1,ab.2)),A1d e)=basic (q+j) mq:=by
   rw[Finset.sum_image]
   .exact OuX mq (q+j)
   .intro a _ b _ e
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).1
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2
  have hc0:(∑ e∈S0,A1d e)=basic q mq:=by simpa [S0] using small 0
  have hc1:(∑ e∈S1,A1d e)=if q+1<=s then basic (q+1) mq else 0:=by
   dsimp[S1];split_ifs<;>simp[small]
  have hc2:(∑ e∈S2,A1d e)=if q+2<=s then high q mq (s-q+1-2) else 0:=by
   dsimp[S2];split_ifs with hk
   .rw[Finset.sum_biUnion]
    .trans ∑ j∈Finset.Ico 2 (s-q+1),∑ b∈Finset.range mq,(q+j+2*b)
     .apply Finset.sum_congr rfl;intro j _
      rw[Finset.sum_image (by intro a _ b _ h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]
      rfl
     .exact Onp _ _ _
    .intro j1 _ j2 _ UA
     dsimp only[Function.onFun]
     rw[Finset.disjoint_left];intro x hx1 hx2
     simp only[Finset.mem_image] at hx1 hx2
     rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h'⟩
     exact UA (Prod.mk.inj (Prod.mk.inj h').2).1.symm
   .simp
  rw[hc0,hc1,hc2]
 .intro q1 _ q2 _ UA
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left];intro x hx1 hx2
  have hq1:x.1=q1:=by
   rcases Finset.mem_union.mp hx1 with h01 | h2
   .rcases Finset.mem_union.mp h01 with h0 | h1
    .simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    .split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   .split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  have hq2:x.1=q2:=by
   rcases Finset.mem_union.mp hx2 with h01 | h2
   .rcases Finset.mem_union.mp h01 with h0 | h1
    .simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    .split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   .split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  exact UA (hq1.symm.trans hq2)
end ProximityPrize.SubmissionBinaryLower.ueS
section
namespace ProximityPrize.SubmissionBinaryLower.uf4
open ubi ubw uck ucz uf8
open udC urJ ubo uoH
open scoped BigOperators
set_option maxHeartbeats 1500000
def Epj (J s m b:ℕ):=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.uf4
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubt
open ubi ubw uf8 ucz unw
open urJ ueS uf4
open scoped BigOperators
set_option maxHeartbeats 1800000
def BK5 (w W s:ℕ):=GA8 w W s+Fke w W s
noncomputable section
def FnC (f:ℕ->ℕ) (n:ℕ):ℕ:=
 Nat.rec 0 (fun k acc=>Nat.add acc (f k)) n
theorem GUt (f:ℕ->ℕ) (n:ℕ):∑ k∈Finset.range n,f k=FnC f n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[Finset.sum_range_succ,ih];rfl
theorem u4Q (a b x y:ℕ):
  (if a<=b then x else y)=cond (Nat.ble a b) x y:=by
 by_cases h:a<=b
 .simp only[h,ite_true,Nat.ble_eq_true_of_le h];rfl
 .simp only[h,ite_false]
  have:Nat.ble a b=false:=by
   cases e:Nat.ble a b
   .rfl
   .exact absurd (Nat.le_of_ble_eq_true e) h
  rw[this];rfl
def I7r (wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (Nat.sub
   (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)) 2))
  0
def fmE (wY W s:ℕ):ℕ:=
 FnC (fun k=>
  Nat.add (cond (Nat.ble k s) (I7r wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (I7r wY W k 1) 0)) (Nat.add s 1)
theorem Bjv (wY W s:ℕ):udw wY W s=fmE wY W s:=by
 unfold udw fmE
 rw[GUt]
 congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only[u4Q,I7r]
 rfl
theorem SET (a b c d x:ℕ):
  (if a<=b/\c<=d then x else 0)=cond (Nat.ble a b) (cond (Nat.ble c d) x 0) 0:=by
 rw[<-u4Q,<-u4Q]
 by_cases h1:a<=b<;>by_cases h2:c<=d<;>simp[h1,h2]
theorem LWq (a b:ℕ):min a b=cond (Nat.ble a b) a b:=by
 rw[<-u4Q];by_cases h:a<=b<;>simp[h]<;>omega
def MDo (wY rem r:ℕ):ℕ:=
 Nat.add (Nat.mul r (Nat.sub (Nat.mul (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1) (Nat.add (Nat.div rem 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div rem (Nat.mul 2 wY))) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1)) 2)))
  (Nat.sub (Nat.mul (Nat.mul (Nat.div rem (Nat.mul 2 wY)) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1)) (Nat.add (Nat.div rem 2) 1))
   (Nat.div (Nat.mul (Nat.mul (Nat.mul wY (Nat.div rem (Nat.mul 2 wY))) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1))
    (Nat.add (Nat.mul 2 (Nat.div rem (Nat.mul 2 wY))) 1)) 3))
def I7t (wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (MDo wY (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) r) 0
def fmY (wY W s:ℕ):ℕ:=
 FnC (fun k=>
  Nat.add (cond (Nat.ble k s) (I7t wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (I7t wY W k 1) 0)) (Nat.add s 1)
theorem O01 (wY W s:ℕ):GA8 wY W s=fmY wY W s:=by
 unfold GA8 fmY
 rw[GUt]
 congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only[u4Q,I7t,MDo,Jsk]
 rfl
def I7s (w W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w)) W)
  (Nat.mul k (Nat.sub (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul w (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)) 2))) 0
def fmS (w W s:ℕ):ℕ:=
 FnC (fun k=>
  Nat.add (cond (Nat.ble k s) (I7s w W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (I7s w W k 1) 0)) (Nat.add s 1)
theorem O00 (w W s:ℕ):Fke w W s=fmS w W s:=by
 unfold unw.Fke fmS
 rw[GUt]
 congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only[SET,u4Q,I7s]
 rfl
def fmG (w W s:ℕ):ℕ:=Nat.add (fmY w W s) (fmS w W s)
theorem B1J (w W s:ℕ):BK5 w W s=fmG w W s:=by
 unfold BK5 fmG
 rw[O01,O00];rfl
def fmR (m s:ℕ):ℕ:=
 FnC (fun q=>
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2)
   (cond (Nat.ble (Nat.add q 1) s) (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2) 0))
   (cond (Nat.ble (Nat.add q 2) s) (Nat.mul (Nat.sub (Nat.sub s 1) q) (Nat.sub m q)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
theorem EYN (m s:ℕ):Qc m s=fmR m s:=by
 unfold Qc fmR
 rw[LWq,GUt]
 simp only[u4Q]
 rfl
def IiE (q n:ℕ):ℕ:=
 Nat.add (Nat.mul q (Nat.div (Nat.mul n (Nat.add n 1)) 2)) (Nat.div (Nat.sub (Nat.mul (Nat.mul n n) n) n) 3)
def LWp (q n k:ℕ):ℕ:=
 Nat.add (Nat.mul n (Nat.add (Nat.mul k (Nat.add q 2)) (Nat.div (Nat.mul k (Nat.sub k 1)) 2)))
  (Nat.mul k (Nat.mul n (Nat.sub n 1)))
def fmL (m s:ℕ):ℕ:=
 FnC (fun q=>
  Nat.add (Nat.add (IiE q (Nat.sub m q))
   (cond (Nat.ble (Nat.add q 1) s) (IiE (Nat.add q 1) (Nat.sub m q)) 0))
   (cond (Nat.ble (Nat.add q 2) s) (LWp q (Nat.sub m q) (Nat.sub (Nat.add (Nat.sub s q) 1) 2)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
theorem IlD (m s:ℕ):Sv m s=fmL m s:=by
 unfold Sv fmL
 rw[LWq,GUt]
 simp only[u4Q,basic,high,IiE,LWp,pow_succ,pow_zero,one_mul]
 rfl
theorem ubs (m s A B:ℕ) (hA:fmR m s=A) (hB:fmL m s=B):
  Qc m s=A/\Sv m s=B:=by
 rw[EYN,IlD];exact ⟨hA,hB⟩
end
def ArJ (w W s q T:ℕ):ℤ:=
 (udw w W s:ℤ)*(T+1)-(q:ℤ)*BK5 w W s
def AWo (m s q T:ℕ):ℤ:=
 (Qc m s:ℤ)*(T+1)-(q:ℤ)*Sv m s
theorem u25 (w W s q T:ℕ) (hw:1<w) (Kw:q*(W/(w-1))<=T+1):
  (Fintype.card (Bmd w W s q T):ℤ)=ArJ w W s q T:=by
 have h:=OeV w W s q T hw Kw
 rw[Jnw _ _ _ (by omega)] at h
 have he:=congrArg (fun n:ℕ=>(n:ℤ)) h
 push_cast at he
 unfold ArJ BK5
 push_cast
 linarith only[he]
theorem u7k (m s q T:ℕ) (Kw:q*(s+2*m)<=T+1):
  (Fintype.card (sS m s q T):ℤ)=AWo m s q T:=by
 have h:=OjF m s q T Kw
 rw[ICG] at h
 have he:=congrArg (fun n:ℕ=>(n:ℤ)) h
 push_cast at he
 unfold AWo
 linarith only[he]
end ProximityPrize.SubmissionBinaryLower.ubt
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYM
open ubi ubw ukq unw
open ueS ubt
open scoped BigOperators
set_option maxHeartbeats 1800000
end ProximityPrize.SubmissionBinaryLower.uAYM
end
section
namespace ProximityPrize.SubmissionBinaryLower.u9O
open uAYM
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {I:Type*} [Fintype I]
noncomputable def count (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>min (k i) 3=j).card
def AJg (m b k:ℕ):=if k=2 then m else m-b
end ProximityPrize.SubmissionBinaryLower.u9O
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw
open ucK uck uf8 ucz
open ucF
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
section Map
variable {A B:Type*} [CommRing A] [CommRing B]
noncomputable def DaF (f:A→+*B):Wa A→+*Wa B:=
 mapRingHom (mapRingHom (mapRingHom f))
theorem MrT (f:A→+*B) (P:Wa A):
  DaF f (ADM P)=ADM (DaF f P):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 apply Polynomial.ext
 intro i
 simp only[DaF,coe_mapRingHom,coeff_map,uhv,coeff_add,ATa,coeff_derivative,
  map_add,map_mul,map_natCast,map_one]
 cases k with
 | zero=>simp
 | succ k=>
  simp[coeff_derivative]
  rw[<-coeff_map,Polynomial.map_mul]
  congr 2
  simp
end Map
section Seed
variable {K:Type} [Field K] [CharP K 2]
end Seed
end ProximityPrize.SubmissionBinaryLower.ueP
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
variable {K:Type} [Field K] [CharP K 2]
variable {w W s:ℕ}
end ProximityPrize.SubmissionBinaryLower.ueP
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw
open ucz ujb ucF uby
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {L:Type} [Field L] [CharP L 2] {E:Type*} [Fintype E]
end ProximityPrize.SubmissionBinaryLower.ueP
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucP
open Polynomial ubi ubw ucz ujb
open ueP
open scoped BigOperators Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
end ProximityPrize.SubmissionBinaryLower.ucP
end
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ubw ucn
open scoped BigOperators Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
section Finite
variable {K:Type*} [Field K] [CharP K 2]
def AE8 (P:Nd K) (m:ℕ):Prop:=
 ∀ i j,i+j<m->(P.coeff j).coeff i=0
noncomputable def Afb:Nd K→+*Nd K:=
 compRingHom (C (X:K[X])*X)
theorem CWU (P:Nd K) (j:ℕ):((Afb P).coeff j)=(X:K[X])^j*P.coeff j:=by
 change (P.comp (C (X:K[X])*X)).coeff j=_
 rw[comp_C_mul_X_coeff,mul_comm]
theorem upL (P:Nd K) (m:ℕ) (order:AE8 P m):
  C (X:K[X])^m∣Afb P:=by
 rw[<-map_pow,C_dvd_iff_dvd_coeff]
 intro j
 rw[CWU]
 by_cases A4H:m<=j
 .exact dvd_mul_of_dvd_left (pow_dvd_pow _ A4H) _
 .have small:X^(m-j)∣P.coeff j:=X_pow_dvd_iff.mpr
   (fun i hi=>order i j (by omega))
  rw[show m=j+(m-j) by omega,pow_add]
  exact mul_dvd_mul dvd_rfl small
noncomputable def AqW (f h:Nd K):Nd K:=
 C (X:K[X])*f+X*h
theorem Rqz (f h:Nd K) (a:K) (ne:a≠0)
  (regular:h.map (evalRingHom 0)=monomial 4 a)
  (order:AE8 (AqW f h) 5):
  AE8 (AqW f h) 5/\¬AE8 (AqW f h) 6:=by
 refine ⟨order,?_⟩
 intro fail
 have AQS:(AqW f h).map (evalRingHom 0)=monomial 5 a:=by
  unfold AqW
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,regular]
  simp only[coe_evalRingHom,eval_X,C_0,zero_mul,zero_add]
  rw[mul_comm,monomial_mul_X]
 have c:=congrArg (fun p:K[X]=>p.coeff 5) AQS
 simp only[coeff_map,coe_evalRingHom,coeff_monomial_same] at c
 rw[<-coeff_zero_eq_eval_zero,fail 0 5 (by decide)] at c
 exact ne c.symm
private theorem K9 (P:K[X]) (x:K):
  X^2∣taylor x P-C (P.eval x)+X*(taylor x P).derivative:=by
 rw[X_pow_dvd_iff]
 intro j below
 rcases (show j=0\/j=1 by omega) with rfl|rfl
 .simp[coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero]
 .rw[coeff_add,coeff_sub]
  have e:(X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1:=by
   rw[mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
   simp
  rw[e]
  simp[CharTwo.add_self_eq_zero]
theorem unu (P:K[X]) (p:Nd K) (x y:K):
  (VZ x y p).eval (taylor x P-C y)=taylor x (p.eval P):=by
 unfold VZ
 rw[eval_comp,eval_add,eval_C,eval_X]
 have e:C y+(taylor x P-C y)=taylor x P:=by ring
 rw[e]
 simp only[taylor_apply]
 have eq:=Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=p) P
 simpa only [coe_compRingHom,add_comm] using eq
theorem RoQ {f h:Nd K} (P:K[X]) (x y:K)
  (SP:P.eval x=y) (root:f.eval P=h.eval P*P.derivative)
  (ho:AE8 (VZ x y h) 3)
  (ko:AE8 (AqW (VZ x y f) (VZ x y h)) 5):
  ∃ Q V W:Nd K,
   Afb (VZ x y h)=C (X:K[X])^3*V/\
   Afb (AqW (VZ x y f) (VZ x y h))=C (X:K[X])^5*W/\
   ∃ U:K[X],Q=C U/\X*U=taylor x P-C y/\
    (∀ j,(X^j∣V.eval U/\X^j∣W.eval U)↔X^(j+3)∣taylor x (h.eval P)):=by
 have first:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,SP]
 obtain ⟨U,u⟩:=X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using first)
 obtain ⟨V,v⟩:=upL _ 3 ho
 obtain ⟨W,k⟩:=upL _ 5 ko
 have s1:=congrArg (fun p:Nd K=>p.eval U) v
 have s2:=congrArg (fun p:Nd K=>p.eval U) k
 have e:(C (X:K[X])*X:Nd K).eval U=taylor x P-C y:=by
  rw[eval_mul,eval_C,eval_X]
  exact u.symm
 simp only[Afb,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,unu] at s1
 simp only[Afb,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at s2
 have s2':X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^5*W.eval U:=by
  unfold AqW at s2
  simpa only [eval_add,eval_mul,eval_C,eval_X,unu] using s2
 rw[root,taylor_mul,taylor_derivative] at s2'
 have rem:X^2∣taylor x P-C y+X*(taylor x P).derivative:=by
  rw[<-SP]
  exact K9 P x
 obtain ⟨D,d⟩:=rem
 have wv:W.eval U=V.eval U*D:=by
  have e0:X^5*W.eval U=X^5*(V.eval U*D):=by
   rw[<-s2']
   calc
    _=taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative):=by ring
    _=_:=by rw[s1,d];ring
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e0
 refine ⟨C U,V,W,v,k,U,rfl,u.symm,?_⟩
 intro j
 constructor
 .rintro ⟨hV,_⟩
  rw[s1,show j+3=3+j by omega,pow_add]
  exact mul_dvd_mul dvd_rfl hV
 .intro z
  have h:X^j∣V.eval U:=by
   rw[s1,show j+3=3+j by omega,pow_add] at z
   exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp z
  exact ⟨h,by rw[wv];exact dvd_mul_of_dvd_left h _⟩
end Finite
end ProximityPrize.SubmissionBinaryLower.ucD
namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial ubi ubw ucK uck
open uf8 ucz ubt
open scoped BigOperators
set_option maxHeartbeats 1500000
theorem Mrj {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (x:I ↪ K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=1)
  (w W m s A T:ℕ) (hw:1<w) (load:W<2*A*m)
  (Bkh:1*(W/(w-1))<=T+1) (K6:1*(s+2*m)<=T+1)
  (budget:(Fintype.card I:ℤ)*AWo m s 1 T<ArJ w W s 1 T):
  ∃ Q:Wa (Polynomial K),Q≠0/\ADM Q=0/\
   Q.natDegree<=s/\AAE w Q<=W/\wYZ 1 Q<=T/\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<=w→A<=S.card ->
    (∀ i∈S,P.eval (x i)=(y i).eval z)->ABm (ZG Q z) P=0:=by
 classical
 let mI (_:I):=m
 let kI (_:I):=0
 let f:UK w 0 0->K[X]:=0
 let sys:=ABd (W:=W) (s:=s) (q:=1) (T:=T) (H:=0) mI kI x y f
 let rows:=I × sS m s 1 T
 let mat:Ajn K w W s 1 T→ₗ[K] (rows->K):=
  LinearMap.pi fun i=>(LinearMap.proj i.2).comp ((LinearMap.proj i.1).comp
   (sys.comp (LinearMap.inl K _ _)))
 have dim:Fintype.card rows<Fintype.card (Bmd w W s 1 T):=by
  change Fintype.card (I × sS m s 1 T)<_
  rw[Fintype.card_prod]
  rw[<-u7k m s 1 T K6,<-u25 w W s 1 T hw Bkh] at budget
  exact_mod_cast budget
 obtain ⟨u,hu,hrows⟩:=F9j mat dim
 have zero:sys (u,0)=0:=by funext i r;exact congrFun hrows (i,r)
 have hf:UT 1 (∑ e,cC (f e)*ucS e.1)<=0:=by
  rw[ujW];simp[f,cC]
 let G:=source 1 T u
 obtain ⟨dg,gs,gw,gh⟩:=unI (by omega:0<w) u
 have ne:G≠0:=by
  intro hz;apply hu
  rw[<-u5N (by omega:0<w) u]
  change uf8.read w W s 1 T G=0
  rw[hz];funext j;simp[uf8.read,coord]
 have ord (i:I):AHM (localized (x i) (y i) (decode (width 1 T) u)) m:=by
  have h:=uyy mI kI x y f (by omega:0<w) (Nat.zero_le s) (Nat.zero_le T) hy hf (u,0) zero i
  have hf0:localized (x i) (y i) f=0:=by simp[localized,f,YS]
  rw[hf0,zero_mul,sub_zero (G:=AHu (Polynomial K))] at h
  exact h
 have AAq:wYZ 1 G<=T:=by
  rw[CLt]
  intro k j i hn
  have h:=(ujW _ _ G).mp gh k j i hn
  omega
 refine ⟨G,ne,dg,gs,gw,AAq,?_⟩
 intro z P S hP hS SP
 exact Mxj x y (by omega) load (decode (width 1 T) u) ord z P hP S hS SP
end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
namespace ProximityPrize.SubmissionBinaryLower.ucF
open ubw
section
open scoped Classical
set_option maxHeartbeats 1500000
def CLq (w t J:ℕ) (e:ℕ×ℕ×ℕ×ℕ):ℕ:=
 e.1*(w-1)+e.2.1*w+2*e.2.2.1*w+2*e.2.2.2+t*MG J (ABY e)
abbrev LH8 (w W s J t:ℕ):=
 {e:UK w W s//2*e.val.2.2.1+e.val.2.1<=J/\CLq w t J e.val<=W}
private theorem K3 (w t J d k r i x:ℕ)
  (gd:k+(2*i+r)=d-MG J d):
  CLq w t J (k+MG J d,r,i,x)=
   k*(w-1)+r*w+2*i*w+2*x+tax w t J d:=by
 have dt:k+MG J d+(2*i+r)=d:=by unfold MG at*;omega
 simp only[CLq,ABY,dt,tax]
 ring
private theorem K8 {w W s J t:ℕ} {x y:Epm w W s J t}
  (d:x.1.val=y.1.val) (e:x.2.val.val=y.2.val.val):x=y:=by
 obtain ⟨u,x⟩:=x
 obtain ⟨v,y⟩:=y
 have eq:u=v:=Fin.ext d
 subst v
 exact congrArg (Sigma.mk u) (Subtype.ext (Subtype.ext e))
noncomputable def SDU (w W s J t:ℕ) (hw:1<w):
  Epm w W s J t ≃ LH8 w W s J t where
 toFun z:=by
  obtain ⟨d,e⟩:=z
  obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,h⟩:=e
  obtain ⟨gd,tw,ss⟩:=h
  change k+(2*i+r)=d.val-MG J d.val at gd
  have ord:2*i+r<=J:=by unfold MG at*;omega
  obtain ⟨rr,ks,kw⟩:=(uew _ _ _ (by omega) _ _ _ _).mp mem
  have D1p:=K3 w t J d.val k r i x gd
  have weight:CLq w t J (k+MG J d.val,r,i,x)<=W:=by omega
  refine ⟨⟨(k+MG J d.val,r,i,x),?_⟩,ord,weight⟩
  apply (uew _ _ _ (by omega) _ _ _ _).mpr
  refine ⟨rr,by omega,?_⟩
  simpa only [CLq] using (show (k+MG J d.val)*(w-1)+r*w+2*i*w+2*x<=W by
   have EqP:=weight
   unfold CLq at EqP
   dsimp only at EqP
   omega)
 invFun z:=by
  obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩:=z
  change CLq w t J (k,r,i,x)<=W at weight
  let d:=k+(2*i+r)
  let ell:=MG J d
  change 2*i+r<=J at ord
  have ek:ell<=k:=by unfold ell MG d;omega
  have dd:k-ell+(2*i+r)=d-MG J d:=by
   change _=d-ell
   omega
  obtain ⟨rr,ks,kw⟩:=(uew _ _ _ (by omega) _ _ _ _).mp mem
  have dw:d<=W:=by
   have hk:=Nat.mul_le_mul_left k (show 1<=w-1 by omega)
   have hr:=Nat.mul_le_mul_left r (show 1<=w by omega)
   have hi:=Nat.mul_le_mul_left (2*i) (show 1<=w by omega)
   simp only[Nat.mul_one] at*
   change k+(2*i+r)<=W
   omega
  have D1p:=K3 w t J d (k-ell) r i x dd
  have ex:k-ell+MG J d=k:=Nat.sub_add_cancel ek
  rw[ex] at D1p
  have tw:tax w t J d<=W:=by omega
  have ss:MG J d<=s:=ek.trans (by omega)
  have mm:(k-ell,r,i,x)∈ulV w (W-tax w t J d) (s-MG J d):=by
   apply (uew _ _ _ (by omega) _ _ _ _).mpr
   refine ⟨rr,?_,?_⟩
   .change k-ell+r<=s-ell
    omega
   .omega
  exact ⟨⟨d,by omega⟩,⟨⟨(k-ell,r,i,x),mm⟩,dd,tw,ss⟩⟩
 left_inv z:=by
  obtain ⟨⟨d,hd⟩,⟨⟨⟨k,r,i,x⟩,mem⟩,gd,tw,ss⟩⟩:=z
  have e:k+MG J d+(2*i+r)=d:=by
   change k+(2*i+r)=d-MG J d at gd
   unfold MG at*
   omega
  apply K8
  .exact e
  .change (k+MG J d-MG J (k+MG J d+(2*i+r)),r,i,x)=(k,r,i,x)
   rw[e,Nat.add_sub_cancel]
 right_inv z:=by
  obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩:=z
  apply Subtype.ext
  apply Subtype.ext
  change (k-MG J (k+(2*i+r))+MG J (k+(2*i+r)),r,i,x)=(k,r,i,x)
  have ek:MG J (k+(2*i+r))<=k:=by
   change 2*i+r<=J at ord
   unfold MG
   omega
  rw[Nat.sub_add_cancel ek]
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
def C6A (w W s J t k r i:ℕ):ℕ:=
 if k+r<=s/\2*i+r<=J/\CLq w t J (k,r,i,0)<=W then
  (W-CLq w t J (k,r,i,0))/2+1
 else 0
theorem MyH (w W s J t k r i x:ℕ):
  x<C6A w W s J t k r i↔
   k+r<=s/\2*i+r<=J/\CLq w t J (k,r,i,x)<=W:=by
 have e:CLq w t J (k,r,i,x)=CLq w t J (k,r,i,0)+2*x:=by
  simp[CLq,ABY]
  omega
 rw[e]
 unfold C6A
 split_ifs with h
 .obtain ⟨hs,hj,hw⟩:=h
  simp only[hs,hj,true_and]
  omega
 .constructor
  .intro hx
   omega
  .rintro ⟨hs,hj,hw⟩
   exact (h ⟨hs,hj,by omega⟩).elim
abbrev HSX (w W s J t:ℕ):=
 Σ k:Fin (s+1),Σ r:Fin 2,Σ i:Fin (J/2+1),
  Fin (C6A w W s J t k.val r.val i.val)
noncomputable def SDV (w W s J t:ℕ) (hw:1<w):
  LH8 w W s J t ≃ HSX w W s J t where
 toFun e:=by
  obtain ⟨⟨⟨k,r,i,x⟩,p⟩,hj,hwt⟩:=e
  change 2*i+r<=J at hj
  obtain ⟨rr,kr,_⟩:=(uew w W s (by omega) k r i x).mp p
  exact ⟨⟨k,by omega⟩,⟨r,rr⟩,⟨i,by omega⟩,
   ⟨x,(MyH w W s J t k r i x).mpr ⟨kr,hj,hwt⟩⟩⟩
 invFun e:=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩:=e
  have h:x<C6A w W s J t k r i:=hx
  obtain ⟨kr,hj,hw'⟩:=(MyH w W s J t k r i x).mp h
  have base:k*(w-1)+r*w+2*i*w+2*x<=W:=by
   unfold CLq at hw'
   dsimp only at hw'
   omega
  exact ⟨⟨(k,r,i,x),(uew w W s (by omega) k r i x).mpr ⟨hr,kr,base⟩⟩,hj,hw'⟩
 left_inv:=by
  rintro ⟨⟨⟨k,r,i,x⟩,he⟩,hj,hwt⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl
 right_inv:=by
  rintro ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩
  rfl
end
end ProximityPrize.SubmissionBinaryLower.ucF
namespace ProximityPrize.SubmissionBinaryLower.ucF
open scoped Classical BigOperators
section
set_option maxHeartbeats 1300000
end
section
set_option maxHeartbeats 1800000
end
end ProximityPrize.SubmissionBinaryLower.ucF
namespace ProximityPrize.SubmissionBinaryLower.udH
section
open Polynomial ubi ubw
open ucF uACu
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
variable {A:Type*} [CommRing A]
def EGu (P:Wa A) (d:ℕ):Prop:=
 ∀ k j,d<k+j->(P.coeff k).coeff j=0
theorem S2v {P:Wa A} {d e:ℕ} (h:EGu P d) (de:d<=e):
  EGu P e:=fun k j gt=>h k j (de.trans_lt gt)
private theorem K2 (P:Wa A):∃ d,EGu P d:=by
 refine ⟨P.natDegree+GB4 P,?_⟩
 intro k j ZU
 by_contra ne
 have H83:k<=P.natDegree:=by
  apply le_natDegree_of_ne_zero
  intro z
  exact ne (by simp[z])
 have Kj:=(le_natDegree_of_ne_zero ne).trans ((SeS _ _).mp le_rfl k)
 omega
noncomputable def totalDegree (P:Wa A):ℕ:=Nat.find (K2 P)
theorem upw {P:Wa A} {d:ℕ}:
  totalDegree P<=d↔EGu P d:=by
 constructor
 .intro h
  exact S2v (Nat.find_spec (K2 P)) h
 .exact Nat.find_min' (K2 P)
theorem M1X (P:Wa A) (ne:P≠0):Bmo (totalDegree P) P≠0:=by
 intro z
 let d:=totalDegree P
 have yL:EGu P d:=(upw).mp le_rfl
 by_cases h:d=0
 .have e:=GTp P d yL
  rw[h,show (0:ℕ)+1=1 by decide,Finset.sum_range_one] at e
  have zz:Bmo d P=0:=z
  rw[<-h,zz] at e
  exact ne e.symm
 .have new:EGu P (d-1):=by
   intro k j gt
   by_cases ZU:d<k+j
   .exact yL _ _ ZU
   have eq:k+j=d:=by omega
   have zz:Bmo d P=0:=z
   have ec:=congrArg (fun Q:Wa A=>(Q.coeff k).coeff j) zz
   rw[uto,if_pos eq,coeff_zero,coeff_zero] at ec
   exact ec
  have min:d<=d-1:=upw.mpr new
  omega
theorem SLa (P Q:Wa A) (d e:ℕ)
  (pc:EGu P d) (qc:EGu Q e):
  Bmo (d+e) (P*Q)=Bmo d P*Bmo e Q:=by
 classical
 have K4:=GTp P d pc
 have K5:=GTp Q e qc
 conv_lhs=>rw[<-K4,<-K5]
 rw[Finset.sum_mul]
 simp_rw[Finset.mul_sum,JqN]
 rw[Finset.sum_eq_single d]
 .rw[Finset.sum_eq_single e]
  .exact ICV (u7S (u2e d P) (u2e e Q))
  .intro j hj jne
   have neq:d+e≠d+j:=by omega
   rw[ICU (u7S (u2e d P) (u2e j Q)),if_neg neq]
  .simp
 .intro i hi ine
  apply Finset.sum_eq_zero
  intro j hj
  have il:=Finset.mem_range.mp hi
  have jl:=Finset.mem_range.mp hj
  have neq:d+e≠i+j:=by omega
  rw[ICU (u7S (u2e i P) (u2e j Q)),if_neg neq]
 .simp
theorem Sff [IsDomain A] (P Q:Wa A) (p:P≠0) (q:Q≠0):
  totalDegree P+totalDegree Q<=totalDegree (P*Q):=by
 by_contra! ZU
 have zero:Bmo (totalDegree P+totalDegree Q) (P*Q)=0:=by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  rw[uto]
  split_ifs with h
  .rw[(upw.mp le_rfl) k j (ZU.trans_le (le_of_eq h.symm)),coeff_zero,coeff_zero]
  .rw[coeff_zero,coeff_zero]
 rw[SLa P Q _ _ (upw.mp le_rfl) (upw.mp le_rfl)] at zero
 exact (mul_ne_zero (M1X P p) (M1X Q q)) zero
theorem u5n {P:Wa A} {d:ℕ} (h:EGu P d) (k:ℕ)
  (nz:P.coeff k≠0):(P.coeff k).natDegree+k<=d:=by
 by_contra! gt
 have v:(P.coeff k).coeff (P.coeff k).natDegree≠0:=
  leadingCoeff_ne_zero.mpr nz
 exact v (h _ _ (by omega))
theorem urD (P:Wa A)
  (lin:P.natDegree=1) (f0:(P.coeff 0).natDegree<=5) (f1:(P.coeff 1).natDegree=4):
  totalDegree P=5:=by
 apply Nat.le_antisymm
 .apply upw.mpr
  intro k j h
  rcases k with _|(_|k)
  .exact coeff_eq_zero_of_natDegree_lt (f0.trans_lt (by omega))
  .exact coeff_eq_zero_of_natDegree_lt (f1.le.trans_lt (by omega))
  .rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree<k+2),coeff_zero]
 .by_contra! small
  have ne:(P.coeff 1).coeff 4≠0:=by
   rw[<-f1,coeff_natDegree]
   apply leadingCoeff_ne_zero.mpr
   intro e
   rw[e,natDegree_zero] at f1
   exact (by decide:(0:ℕ)≠4) f1
  exact ne ((upw.mp le_rfl) 1 4 (by omega))
end
section
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
abbrev AMF (w W s q T d:ℕ):=
 {i:Bmd w W s q T//ABY i.1.val<=d}
variable {K:Type*} [Field K]
noncomputable def extend (w W s q T d:ℕ):
  (AMF w W s q T d->K)→ₗ[K](Bmd w W s q T->K) where
 toFun u i:=if h:ABY i.1.val<=d then u ⟨i,h⟩ else 0
 map_add' u v:=by
  funext i
  let pos:=ABY i.1.val<=d
  change (if h:pos then (u+v) ⟨i,h⟩ else 0)=
   (if h:pos then u ⟨i,h⟩ else 0)+(if h:pos then v ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
 map_smul' a u:=by
  funext i
  let pos:=ABY i.1.val<=d
  change (if h:pos then (a • u) ⟨i,h⟩ else 0)=
   a • (if h:pos then u ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
noncomputable def restrict (w W s q T d:ℕ):
  (Bmd w W s q T->K)→ₗ[K](AMF w W s q T d->K) where
 toFun u i:=u i.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem G4D (w W s q T d:ℕ) (u:AMF w W s q T d->K):
  restrict w W s q T d (extend w W s q T d u)=u:=by
 funext ⟨i,hi⟩
 change (if h:ABY i.1.val<=d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
 rw[dif_pos hi]
private theorem G1z {w W s q T d:ℕ} (u:AMF w W s q T d->K)
  (e:UK w W s) (h:¬ABY e.val<=d):
  decode (width q T) (extend w W s q T d u) e=0:=by
 unfold decode
 have ex:(fun t:Fin (width q T e)=>extend w W s q T d u ⟨e,t⟩)=0:=by
  funext i
  change (if hi:ABY e.val<=d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
  rw[dif_neg h]
 rw[ex,map_zero]
 rfl
private theorem K7 {R:Type*} [CommRing R] (e:ℕ×ℕ×ℕ×ℕ) (hr:e.2.1<2):
  EGu (ucS (A:=R) e) (ABY e):=by
 rcases e with ⟨k,r,b,a⟩
 change r<2 at hr
 intro l j hj
 apply Polynomial.ext
 intro i
 rw[Jjt k r b a hr,coeff_zero]
 change 2*b+r+k<l+j at hj
 by_cases r0:r=0
 .rw[if_pos r0]
  have e:¬ (l=k/\j=2*b/\i=2*a):=by
   rintro ⟨lh,jh,_⟩
   omega
  rw[if_neg e]
 .rw[if_neg r0]
  have r1:r=1:=by omega
  have e:¬ ((l=k/\j=2*b+1/\i=2*a) \/
    (l=k+1/\j=2*b/\i=2*a+1)):=by
   rintro (⟨lh,jh,_⟩|⟨lh,jh,_⟩)<;>omega
  rw[if_neg e]
theorem u5o {w W s q T d:ℕ} (hw:0<w) (u:AMF w W s q T d->K):
  totalDegree (source q T (extend w W s q T d u))<=d:=by
 apply upw.mpr
 intro k j ZU
 unfold source
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro e _
 by_cases h:ABY e.val<=d
 .simp only[cC,coeff_C_mul]
  have r:=((uew _ _ _ hw _ _ _ _).mp e.property).1
  rw[K7 e.val r k j (h.trans_lt ZU),mul_zero]
 .rw[G1z u e h]
  simp[cC]
theorem Ofn [CharP K 2] {w W s q T d:ℕ} (hw:0<w)
  (P:Wa (Polynomial K)) (inv:ADM P=0) (sp:P.natDegree<=s)
  (wg:AAE w P<=W) (AAq:UT q P<=T) (yc:totalDegree P<=d):
  ∃ u:AMF w W s q T d->K,source q T (extend w W s q T d u)=P:=by
 obtain ⟨v,hv⟩:=IDu hw P inv sp wg AAq
 let u:=restrict w W s q T d v
 have e:extend w W s q T d u=v:=by
  funext i
  change (if hi:ABY i.1.val<=d then v i else 0)=v i
  split_ifs with hi
  .rfl
  .have rd:=u5N hw v
   rw[hv] at rd
   rw[<-congrFun rd i]
   unfold uf8.read coord
   have top:d< i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1):=by
    unfold ABY at hi
    omega
   have e:=(upw.mp yc) i.1.val.1 _ top
   rw[e]
   simp
 exact ⟨u,by rw[e];exact hv⟩
noncomputable def GRs (F:Wa (Polynomial K)) (w W s q T d:ℕ):
  (AMF w (W-AAE w F) (s-F.natDegree) q (T-UT q F) (d-totalDegree F)->K)→ₗ[K]
   (AMF w W s q T d->K):=
 (restrict w W s q T d).comp ((multiples F w W s q T).comp
  (extend w (W-AAE w F) (s-F.natDegree) q (T-UT q F) (d-totalDegree F)))
theorem IDI [CharP K 2] (F:Wa (Polynomial K)) (w W s q T d:ℕ)
  (hw:0<w) (ADE:Irreducible F) (hR:0<F.natDegree) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (u:AMF w W s q T d->K)
  (AOM:u∉LinearMap.range (GRs F w W s q T d)):
  resultant F (source q T (extend w W s q T d u)) F.natDegree s≠0:=by
 let v:=extend w W s q T d u
 let G:=source q T v
 obtain ⟨gD,gs,gW,gT⟩:=unI hw v
 have rd:uf8.read w W s q T G=v:=u5N hw v
 have Gne:G≠0:=by
  intro h
  have vz:v=0:=by rw[<-rd,h];funext i;simp[uf8.read,coord]
  have uz:u=0:=by
   rw[<-G4D w W s q T d u]
   change restrict w W s q T d v=0
   rw[vz,map_zero]
  exact AOM (uz ▸ Submodule.zero_mem _)
 apply GAb F G F.natDegree s Ai0 rfl hR gs Gne
 rintro ⟨c,h⟩
 obtain ⟨P,e,pD,ps,pW,pT⟩:=JjN ADE hR Gne inv gD q T w W s gs gW gT ⟨c,h⟩
 have nc:P≠0:=right_ne_zero_of_mul (e ▸ Gne)
 have yd:totalDegree P<=d-totalDegree F:=by
  have hc:totalDegree G<=d:=u5o hw u
  rw[e] at hc
  have add:=Sff F P ADE.ne_zero nc
  omega
 obtain ⟨a,ea⟩:=Ofn hw P pD ps pW pT yd
 apply AOM
 refine ⟨a,?_⟩
 change restrict w W s q T d
  (uf8.read w W s q T (F*source q (T-UT q F) (extend w (W-AAE w F) (s-F.natDegree) q (T-UT q F) (d-totalDegree F) a)))=u
 rw[ea,<-e,rd]
 exact G4D w W s q T d u
