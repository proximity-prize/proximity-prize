import ProximityPrize.SubmissionBinaryLower.HybridTests71
import ProximityPrize.SubmissionBinaryLower.BandSystem70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open B6402PrimaryContact
theorem unique_point {s m M k J r q T T1:ℕ} (hr:1≤r)
    (f:LP) (hk:twOrdGE f k) (he:∃a b,a+b=k∧twCoeff f a b≠0)
    (hf:r<s → f.coeff 0≠0 ∧ ∀j,WtLE 1 0 0 (2*(j+1)) (f.coeff (j+1)))
    (v:Pick m (M-k) (s-1) r (J-5) q T→K)
    (hc:twOrdGE (0-f*evalV (includeV v)) M ∧
      ∀ _ : r<s, ∀i,i≤J → Bounds ((0-f*evalV (includeV v)).coeff i) (r+2*i) J T1) : v=0:=by
  let c:=decode (localWidth q T) (includeV v)
  have hprod:=twOrdGE_sub (twOrdGE_of_zero (A:=Polynomial K) M) hc.1
  rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at hprod
  have hz:twOrdGE (multiplier c) (M-k):=by
    by_cases le:k≤M
    · by_contra hn
      have bad:=not_twOrdGE_mul_of_exact_ord hk he hn
      rw [Nat.add_sub_cancel' le] at bad
      exact bad hprod
    · rw [show M-k=0 by omega]
      exact twOrdGE_zero _
  apply include_unique
  refine band_injective (J:=J-5) hr c (include_chosen v) hz ?_
  intro i hi
  by_cases h:r<s
  · refine slope_coeff (hf h).1 (hf h).2 i ?_
    intro j hj
    have b:=hc.2 h j (by omega)
    have hzero:Bounds (0:Fibre K) (r+2*j) J T1:=(in_box _ _ _ _).mp (Submodule.zero_mem _)
    have cb:=hzero.sub b
    rw[coeff_sub,coeff_zero,sub_sub_cancel (G:=Fibre K)] at cb
    exact cb.slope
  · have bv:Series (multiplier c) r (J-5) T:=by
      apply normal_series
      intro j hn
      have le:j.1.1+j.1.2.1≤s-1:=((mem_localBasisFinset_iff _ _ _ _ _ _).mp j.2).1
      have bd:=decode_with_grade (fun e:LocalBasisIdx m (s-1) => q*localWeight e.1)
        T (includeV v) j hn
      exact ⟨by omega,(include_chosen v j hn).2,(Nat.le_add_right _ _).trans bd⟩
    exact (bv i).slope
end
end ProximityPrize.SubmissionBinaryLower.Band70

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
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
def emb (h:m≤n) (i:LocalBasisIdx m s):LocalBasisIdx n s:=
  ⟨i.1,by
    obtain ⟨hu,hv,hw⟩:=(mem_localBasisFinset_iff _ _ _ _ _ _).mp i.2
    exact (mem_localBasisFinset_iff _ _ _ _ _ _).mpr ⟨hu,lt_of_lt_of_le hv h,hw⟩⟩

def restrictV (h:m≤n) (v:Seeds n s q T → K) : Seeds m s q T → K :=
  fun a=>v ⟨emb h a.1,a.2⟩

theorem trim (h:m≤n) (v:Seeds n s q T→K) :
    twOrdGE (evalV v - evalV (restrictV h v)) m := by
  let a:=decode (localWidth q T) v
  let B:Finset (LocalBasisIdx n s):=Finset.univ.filter (fun i=>depth i.1<m)
  let f (i:LocalBasisIdx n s):LP:=locC (a i)*localBasisElem i.1
  have sub:evalV (restrictV h v)=∑i∈B,f i:=by
    change multiplier (decode (localWidth q T) (restrictV h v))=_
    unfold multiplier
    apply Finset.sum_bij (fun i _=>emb h i)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((mem_localBasisFinset_iff _ _ _ _ _ _).mp i.2).2.1⟩
    · intro i _ j _ he
      exact Subtype.ext (congrArg (fun x:LocalBasisIdx n s => x.val) he)
    · intro i hi
      obtain ⟨hu,hv,hw⟩:=(mem_localBasisFinset_iff _ _ _ _ _ _).mp i.2
      have mem:i.1∈localBasisFinset m s :=
        (mem_localBasisFinset_iff _ _ _ _ _ _).mpr ⟨hu,(Finset.mem_filter.mp hi).2,hw⟩
      exact ⟨⟨i.1,mem⟩,Finset.mem_univ _,rfl⟩
    · intro i _
      rfl
  rw[sub]
  let c (i:LocalBasisIdx n s):K[X]:= if depth i.1<m then 0 else a i
  have eq:evalV v - ∑i∈B,f i=multiplier c:=by
    change (∑i,f i)-∑i∈B,f i=_
    unfold B multiplier
    rw [Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:depth i.1<m <;> simp [c,f,hi,locC]
  rw[eq]
  exact normal_order c (fun i hh=>le_of_not_gt fun hz=>hh (if_pos hz))

theorem trim_contact {M k:ℕ} (h:M≤n) (v:Seeds (n-k) s q T→K)
    (G F:LP) (ho:twOrdGE F k) (hp:twOrdGE (G-F*evalV v) M) :
    twOrdGE (G-F*evalV (restrictV (Nat.sub_le_sub_right h k) v)) M := by
  have hm:=twOrdGE_mono (show M≤k+(M-k) by omega)
    (twOrdGE_mul ho (trim (Nat.sub_le_sub_right h k) v))
  have hc:=twOrdGE_add hp hm
  rw [mul_sub,sub_add_sub_cancel] at hc
  exact hc
end
end ProximityPrize.SubmissionBinaryLower.Band70

set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree B6407MixedGradedShear
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
open Band70
open scoped Classical
theorem total_cap_band {K:Type} [Field K] {w W s J:ℕ}
    (hw:0<w) (c:KerDIdx w W s→K[X])
    (hc:totalDegree (∑e,cC (c e)*kerDBasisPoly e.1)≤J) :
    ∀e,c e≠0 → B6402SeedCoordinates.grade e.1≤J:=by
  intro e hn
  by_contra h
  unfold B6402SeedCoordinates.grade at h
  have he:=totalDegree_le.mp hc e.1.1 (2*e.1.2.2.1+e.1.2.1) (by omega)
  apply hn
  rw[←coord_sum hw c e]
  simp only[coord,he,coeff_zero]
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]

section
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres B6402ExceptionalSupport P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]

end
end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
