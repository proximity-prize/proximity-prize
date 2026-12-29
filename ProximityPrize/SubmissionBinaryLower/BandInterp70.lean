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
local notation "LP" => LocalPoly (Polynomial K)
open uAYL
theorem uDzU {s m M k J r q T T1:ℕ} (hr:1<=r)
    (f:LP) (hk:twOrdGE f k) (he:∃a b,a+b=k/\twCoeff f a b≠0)
    (hf:r<s -> f.coeff 0≠0 /\ ∀j,WtLE 1 0 0 (2*(j+1)) (f.coeff (j+1)))
    (v:Pick m (M-k) (s-1) r (J-5) q T->K)
    (hc:twOrdGE (0-f*evalV (includeV v)) M /\
      ∀ _ : r<s, ∀i,i<=J -> Bounds ((0-f*evalV (includeV v)).coeff i) (r+2*i) J T1) : v=0:=by
  let c:=decode (localWidth q T) (includeV v)
  have hprod:=uxQ (u3K (A:=Polynomial K) M) hc.1
  rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at hprod
  have hz:twOrdGE (multiplier c) (M-k):=by
    by_cases le:k<=M
    . by_contra hn
      have bad:=uAGt hk he hn
      rw [Nat.add_sub_cancel' le] at bad
      exact bad hprod
    . rw [show M-k=0 by omega]
      exact unY _
  apply uCOA
  refine uBUp (J:=J-5) hr c (uAhN v) hz ?_
  intro i hi
  by_cases h:r<s
  . refine uDa9 (hf h).1 (hf h).2 i ?_
    intro j hj
    have b:=hc.2 h j (by omega)
    have hzero:Bounds (0:Fibre K) (r+2*j) J T1:=(in_box _ _ _ _).mp (Submodule.zero_mem _)
    have cb:=hzero.sub b
    rw[coeff_sub,coeff_zero,sub_sub_cancel (G:=Fibre K)] at cb
    exact cb.slope
  . have bv:Series (multiplier c) r (J-5) T:=by
      apply uAi9
      intro j hn
      have le:j.1.1+j.1.2.1<=s-1:=((ujg _ _ _ _ _ _).mp j.2).1
      have bd:=u0F (fun e:LocalBasisIdx m (s-1) => q*localWeight e.1)
        T (includeV v) j hn
      exact ⟨by omega,(uAhN v j hn).2,(Nat.le_add_right _ _).trans bd⟩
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
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
open scoped Classical
variable {m n s q T:ℕ}
def emb (h:m<=n) (i:LocalBasisIdx m s):LocalBasisIdx n s:=
  ⟨i.1,by
    obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
    exact (ujg _ _ _ _ _ _).mpr ⟨hu,lt_of_lt_of_le hv h,hw⟩⟩
def restrictV (h:m<=n) (v:Seeds n s q T -> K) : Seeds m s q T -> K :=
  fun a=>v ⟨emb h a.1,a.2⟩
theorem trim (h:m<=n) (v:Seeds n s q T->K) :
    twOrdGE (evalV v - evalV (restrictV h v)) m := by
  let a:=decode (localWidth q T) v
  let B:Finset (LocalBasisIdx n s):=Finset.univ.filter (fun i=>depth i.1<m)
  let f (i:LocalBasisIdx n s):LP:=locC (a i)*udE i.1
  have sub:evalV (restrictV h v)=∑i∈B,f i:=by
    change multiplier (decode (localWidth q T) (restrictV h v))=_
    unfold multiplier
    apply Finset.sum_bij (fun i _=>emb h i)
    . intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((ujg _ _ _ _ _ _).mp i.2).2.1⟩
    . intro i _ j _ he
      exact Subtype.ext (congrArg (fun x:LocalBasisIdx n s => x.val) he)
    . intro i hi
      obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
      have mem:i.1∈uvv m s :=
        (ujg _ _ _ _ _ _).mpr ⟨hu,(Finset.mem_filter.mp hi).2,hw⟩
      exact ⟨⟨i.1,mem⟩,Finset.mem_univ _,rfl⟩
    . intro i _
      rfl
  rw[sub]
  let c (i:LocalBasisIdx n s):K[X]:= if depth i.1<m then 0 else a i
  have eq:evalV v - ∑i∈B,f i=multiplier c:=by
    change (∑i,f i)-∑i∈B,f i=_
    unfold B multiplier
    rw [Finset.sum_filter,<-Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:depth i.1<m <;> simp [c,f,hi,locC]
  rw[eq]
  exact uBAF c (fun i hh=>le_of_not_gt fun hz=>hh (if_pos hz))
theorem uDyq {M k:ℕ} (h:M<=n) (v:Seeds (n-k) s q T->K)
    (G F:LP) (ho:twOrdGE F k) (hp:twOrdGE (G-F*evalV v) M) :
    twOrdGE (G-F*evalV (restrictV (Nat.sub_le_sub_right h k) v)) M := by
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
theorem uBPQ {K:Type} [Field K] {w W s J:ℕ}
    (hw:0<w) (c:KerDIdx w W s->K[X])
    (hc:totalDegree (∑e,cC (c e)*ucS e.1)<=J) :
    ∀e,c e≠0 -> uck.grade e.1<=J:=by
  intro e hn
  by_contra h
  unfold uck.grade at h
  have he:=upw.mp hc e.1.1 (2*e.1.2.2.1+e.1.2.1) (by omega)
  apply hn
  rw[<-coord_sum hw c e]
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
