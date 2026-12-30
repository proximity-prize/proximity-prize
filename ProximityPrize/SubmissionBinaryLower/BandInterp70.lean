import ProximityPrize.SubmissionBinaryLower.HybridTests71
import ProximityPrize.SubmissionBinaryLower.BandSystem70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => AHu (Polynomial K)
open uAYL
theorem S77 {s m M k J r q T T1:ℕ} (hr:1<=r)
    (f:LP) (hk:AHM f k) (he:∃a b,a+b=k/\AVm f a b≠0)
    (hf:r<s ->f.coeff 0≠0/\ ∀j,At9 1 0 0 (2*(j+1)) (f.coeff (j+1)))
    (v:BQv m (M-k) (s-1) r (J-5) q T->K)
    (hc:AHM (0-f*DQM (DPR v)) M/\
      ∀ _:r<s,∀i,i<=J ->Bounds ((0-f*DQM (DPR v)).coeff i) (r+2*i) J T1):v=0:=by
  let c:=decode (A4u q T) (DPR v)
  have BCl:=uxQ (u3K (A:=Polynomial K) M) hc.1
  rw[sub_sub_cancel (G:=AHu (Polynomial K))] at BCl
  have hz:AHM (Ayv c) (M-k):=by
    by_cases le:k<=M
    . by_contra hn
      have KG:=G3S hk he hn
      rw [Nat.add_sub_cancel' le] at KG
      exact KG BCl
    . rw [show M-k=0 by omega]
      exact unY _
  apply SLm
  refine Ri2 (J:=J-5) hr c (Jov v) hz ?_
  intro i hi
  by_cases h:r<s
  . refine Swp (hf h).1 (hf h).2 i ?_
    intro j hj
    have b:=hc.2 h j (by omega)
    have hzero:Bounds (0:AEG K) (r+2*j) J T1:=(B5D _ _ _ _).mp (Submodule.zero_mem _)
    have cb:=hzero.sub b
    rw[coeff_sub,coeff_zero,sub_sub_cancel (G:=AEG K)] at cb
    exact cb.slope
  . have bv:BQl (Ayv c) r (J-5) T:=by
      apply JpM
      intro j hn
      have le:j.1.1+j.1.2.1<=s-1:=((ujg _ _ _ _ _ _).mp j.2).1
      have bd:=u0F (fun e:AAY m (s-1)=>q*A1d e.1)
        T (DPR v) j hn
      exact ⟨by omega,(Jov v j hn).2,(Nat.le_add_right _ _).trans bd⟩
    exact (bv i).slope
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => AHu (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (AEG K):=AddMonoidAlgebra.commRing
open scoped Classical
variable {m n s q T:ℕ}
def emb (h:m<=n) (i:AAY m s):AAY n s:=
  ⟨i.1,by
    obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
    exact (ujg _ _ _ _ _ _).mpr ⟨hu,lt_of_lt_of_le hv h,hw⟩⟩
def GTt (h:m<=n) (v:sS n s q T ->K):sS m s q T ->K:=
  fun a=>v ⟨emb h a.1,a.2⟩
theorem trim (h:m<=n) (v:sS n s q T->K):
    AHM (DQM v -DQM (GTt h v)) m:=by
  let a:=decode (A4u q T) v
  let B:Finset (AAY n s):=Finset.univ.filter (fun i=>depth i.1<m)
  let f (i:AAY n s):LP:=YS (a i)*udE i.1
  have sub:DQM (GTt h v)=∑i∈B,f i:=by
    change Ayv (decode (A4u q T) (GTt h v))=_
    unfold Ayv
    apply Finset.sum_bij (fun i _=>emb h i)
    . intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((ujg _ _ _ _ _ _).mp i.2).2.1⟩
    . intro i _ j _ he
      exact Subtype.ext (congrArg (fun x:AAY n s=>x.val) he)
    . intro i hi
      obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
      have mem:i.1∈uvv m s:=
        (ujg _ _ _ _ _ _).mpr ⟨hu,(Finset.mem_filter.mp hi).2,hw⟩
      exact ⟨⟨i.1,mem⟩,Finset.mem_univ _,rfl⟩
    . intro i _
      rfl
  rw[sub]
  let c (i:AAY n s):K[X]:=if depth i.1<m then 0 else a i
  have eq:DQM v -∑i∈B,f i=Ayv c:=by
    change (∑i,f i)-∑i∈B,f i=_
    unfold B Ayv
    rw [Finset.sum_filter,<-Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:depth i.1<m<;>simp [c,f,hi,YS]
  rw[eq]
  exact M1h c (fun i hh=>le_of_not_gt fun hz=>hh (if_pos hz))
theorem S7k {M k:ℕ} (h:M<=n) (v:sS (n-k) s q T->K)
    (G F:LP) (ho:AHM F k) (hp:AHM (G-F*DQM v) M):
    AHM (G-F*DQM (GTt (Nat.sub_le_sub_right h k) v)) M:=by
  have hm:=u1J (show M<=k+(M-k) by omega)
    (ulc ho (trim (Nat.sub_le_sub_right h k) v))
  have hc:=uwI hp hm
  rw [mul_sub,sub_add_sub_cancel] at hc
  exact hc
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
open uia
open scoped Classical
theorem M6X {K:Type} [Field K] {w W s J:ℕ}
    (hw:0<w) (c:UK w W s->K[X])
    (hc:totalDegree (∑e,cC (c e)*ucS e.1)<=J):
    ∀e,c e≠0 ->uck.ABY e.1<=J:=by
  intro e hn
  by_contra h
  unfold uck.ABY at h
  have he:=upw.mp hc e.1.1 (2*e.1.2.2.1+e.1.2.1) (by omega)
  apply hn
  rw[<-EGl hw c e]
  simp only[coord,he,coeff_zero]
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
end
end ProximityPrize.SubmissionBinaryLower.udj
