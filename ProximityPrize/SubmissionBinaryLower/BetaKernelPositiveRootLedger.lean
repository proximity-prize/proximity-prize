import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveRootColumns
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6300
set_option maxHeartbeats 2800000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data)

noncomputable def largeRootExcess : ℤ :=
  (∑ x∈positiveExteriorGroup F .largeOrder,(tauOrder data x-(F.modeledOrder:ℤ)))+
  (∑ i∈positiveNodeGroup F .largeOrder,(nodeTau data i-(F.modeledOrder:ℤ)))


theorem exact_large_root_excess :
    (∑ x∈betaRoots data,(tauOrder data x-(F.modeledOrder:ℤ)))=largeRootExcess F := by
  have nzero (b : PositiveRootBucket) (non : b≠.largeOrder) (i : I)
      (hi : i∈positiveNodeGroup F b) : nodeTau data i-(F.modeledOrder:ℤ)=0 := by
    have h := positive_node_group_spec F b i hi
    cases b <;> first | exact sub_eq_zero.mpr h.1 | exact (non rfl).elim
  have ezero (b : PositiveRootBucket) (non : b≠.largeOrder) (x : L)
      (hx : x∈positiveExteriorGroup F b) : tauOrder data x-(F.modeledOrder:ℤ)=0 := by
    have h := positive_exterior_group_spec F b x hx
    cases b <;> first | exact sub_eq_zero.mpr h.1 | exact (non rfl).elim
  rw [sum_beta_roots_split]
  simp only [node_tau_mapped]
  rw [←sum_positive_exterior F (fun x => tauOrder data x-(F.modeledOrder:ℤ)),
      ←sum_positive_nodes F (fun i => nodeTau data i-(F.modeledOrder:ℤ))]
  have es (b : PositiveRootBucket) (non : b≠.largeOrder) :
      (∑ x∈positiveExteriorGroup F b,(tauOrder data x-(F.modeledOrder:ℤ)))=0 :=
    Finset.sum_eq_zero (ezero b non)
  have ns (b : PositiveRootBucket) (non : b≠.largeOrder) :
      (∑ i∈positiveNodeGroup F b,(nodeTau data i-(F.modeledOrder:ℤ)))=0 :=
    Finset.sum_eq_zero (nzero b non)
  simp only [Fin.sum_univ_four,positiveRootBucketAt,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).val=3 from rfl,largeRootExcess]
  simp only [es .bounded (by intro h; cases h),es .remainder (by intro h; cases h),
    es .highPole (by intro h; cases h),ns .bounded (by intro h; cases h),
    ns .remainder (by intro h; cases h),ns .highPole (by intro h; cases h),zero_add,add_zero]

theorem large_root_excess_degree_budget (small : F.j≤4) :
    (largeRootExcess F:ℚ)/(F.modeledOrder:ℚ)≤
      (data.e.natDegree:ℚ)/(F.modeledOrder:ℚ)+(data.source.natDegree:ℚ)/(8*(F.modeledOrder:ℚ)) := by
  have hp : (F.modeledOrder:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt F.modeled_order_pos
  have e := congrArg (fun x : ℤ => (x:ℚ)) (exact_large_root_excess F)
  push_cast at e
  rw [←e,Finset.sum_div]
  have pointwise (x : L) : ((tauOrder data x:ℚ)-(F.modeledOrder:ℚ))/(F.modeledOrder:ℚ)=
      (tauOrder data x:ℚ)/(F.modeledOrder:ℚ)-1 := by field_simp
  simp only [pointwise]
  rw [F.modeled_order_exact small]
  exact F.derivative_excess_budget


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
