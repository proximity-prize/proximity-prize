import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section

def refund49 (D:KerD45Data) (r pole:K[X]) (v:L) :=
  rootMultiplicity v (D.ResY.map jK) -
    (34+11*rootMultiplicity v (Ndom.map jK)+31*(squarePolarAllowance D v).toNat+
      20*rootMultiplicity v (r.map jK)+8*rootMultiplicity v (pole.map jK))

def rebate49 (D:KerD45Data) (r pole:K[X]) :=
  ∑v∈(D.ResY.map jK).roots.toFinset,refund49 D r pole v

theorem refund49_sum (D:KerD45Data) (r pole:K[X]) (S:Finset L) :
    (∑v∈S,refund49 D r pole v)≤ rebate49 D r pole:=by
  let V:=(D.ResY.map jK).roots.toFinset
  have eq:(∑v∈V∪S,refund49 D r pole v)=rebate49 D r pole:=by
    symm
    apply Finset.sum_subset (show V⊆V∪S from Finset.subset_union_left)
    intro z _ h
    have e:rootMultiplicity z (D.ResY.map jK)=0:=by
      rw [←count_roots]
      exact Multiset.count_eq_zero.mpr fun m=>h (Multiset.mem_toFinset.mpr m)
    simp [refund49,e]
  exact (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans_eq eq

def back49 (D:KerD45Data) (r t u:K[X]) :=
  rebate49 D r (t^2*u) - (u.natDegree + 9*t.natDegree)

end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
