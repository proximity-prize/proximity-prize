import ProximityPrize.SubmissionBinaryLower.P0Profile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open B6407Table4Common B6407Table4Common.KerD45Syzygy B6407Table4Common.KerD45Data B6407P0Profile
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 1000000

local notation "I" => BinaryIRSProfile.Index

/-- Signed compensation from the native on-plane profile, before taking a
resultant-degree bound. -/
theorem native_original_resultant_sum_small {D : KerD45Data} (S : KerD45Syzygy D) (small : ∀ i,D.k i≤3) :
    (∑ i : I,originalOrder S i)+3*S.n1U+5*S.n2U+5*S.n3U=4*D.n1+16*D.n2+34*D.n3 := by
  classical
  have hgen (F : Finset I) :
      4*(F.filter fun i => D.k i=1).card+16*(F.filter fun i => D.k i=2).card+
        34*(F.filter fun i => 3≤D.k i).card+18*∑ i∈F,(D.k i-3) =
      (∑ i∈F,(if S.isU0 i then resOrdU0 (D.k i) else resOrdU1 (D.k i)))+
        3*(F.filter fun i => D.k i=1 ∧ S.isU0 i).card+5*(F.filter fun i => D.k i=2 ∧ S.isU0 i).card+
        5*(F.filter fun i => 3≤D.k i ∧ S.isU0 i).card := by
    have lhs : 4*(F.filter fun i => D.k i=1).card+16*(F.filter fun i => D.k i=2).card+
        34*(F.filter fun i => 3≤D.k i).card+18*∑ i∈F,(D.k i-3)=
        ∑ i∈F,((if D.k i=1 then 4 else 0)+(if D.k i=2 then 16 else 0)+
          (if 3≤D.k i then 34 else 0)+18*(D.k i-3)) := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite,Finset.sum_const_zero,
        add_zero,Finset.sum_const,smul_eq_mul]
      ring
    have rhs : (∑ i∈F,(if S.isU0 i then resOrdU0 (D.k i) else resOrdU1 (D.k i)))+
        3*(F.filter fun i => D.k i=1 ∧ S.isU0 i).card+5*(F.filter fun i => D.k i=2 ∧ S.isU0 i).card+
        5*(F.filter fun i => 3≤D.k i ∧ S.isU0 i).card=
        ∑ i∈F,((if S.isU0 i then resOrdU0 (D.k i) else resOrdU1 (D.k i))+
          (if D.k i=1 ∧ S.isU0 i then 3 else 0)+(if D.k i=2 ∧ S.isU0 i then 5 else 0)+
          (if 3≤D.k i ∧ S.isU0 i then 5 else 0)) := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul]
      ring
    rw [lhs,rhs]
    apply Finset.sum_congr rfl
    intro i _
    unfold resOrdU0 resOrdU1
    by_cases h : S.isU0 i <;> simp only [h,and_true,and_false,↓reduceIte] <;> split_ifs <;> omega
  have full : 4*D.n1+16*D.n2+34*D.n3+18*D.nt=
      (∑ i : I,originalOrder S i)+3*S.n1U+5*S.n2U+5*S.n3U := by
    unfold n1U n2U n3U n1 n2 n3 nt originalOrder
    exact hgen Finset.univ
  have nt0 : D.nt=0 := by
    unfold nt
    exact Finset.sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le (small i))
  rw [nt0,mul_zero,add_zero] at full
  exact full.symm


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
