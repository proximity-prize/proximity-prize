import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveRootFold
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

set_option maxRecDepth 6500

structure AggregateWeights where
  count : ℤ
  tau : ℤ
  leading : ℤ
  middle : ℤ
  rho : ℤ

def AggregateWeights.measure (w : AggregateWeights) (n tau a middle rho : ℤ) : ℤ :=
  w.count*n+w.tau*tau+w.leading*a+w.middle*middle+w.rho*rho

private theorem sum_linear_aggregate {T : Type*} (s : Finset T)
    (w : AggregateWeights) (tau a middle rho : T → ℤ) :
    w.measure s.card (∑ x∈s,tau x) (∑ x∈s,a x) (∑ x∈s,middle x) (∑ x∈s,rho x) =
      ∑ x∈s,w.measure 1 (tau x) (a x) (middle x) (rho x) := by
  simp only [AggregateWeights.measure,Finset.sum_add_distrib,←Finset.mul_sum,mul_one,
    Finset.sum_const,nsmul_eq_mul]
  ring

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r} (A : PositiveLedger data)

theorem exterior_bucket_linear (b : PositiveRootBucket) (w : AggregateWeights) :
    (∑ c, let t:=A.exteriorBucket b c
      w.measure t.count t.tau t.leading t.middle t.ROrder)=
      ∑ x∈positiveExteriorGroup A.level b,
        w.measure 1 (tauOrder data x) (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) := by
  let B := A.base.exterior.positivePart A.level b
  let f := fun x : L => w.measure 1 (tauOrder data x) (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x)
  have local' (c : Fin 3) : (let t:=A.exteriorBucket b c
      w.measure t.count t.tau t.leading t.middle t.ROrder)=
      ∑ x∈B.group c,f x := by
    exact sum_linear_aggregate (B.group c) w (tauOrder data) (leadingOrder D) (middleExteriorOrder D) (ROrder data)
  simp only [local']
  exact B.sum_groups (fun _ => f)

theorem original_bucket_linear (b : PositiveRootBucket) (w : AggregateWeights) :
    (∑ k,∑ c, let t:=A.originalBucket b k c
      w.measure t.count t.tau t.leading (t.middle-nodeShift k*t.count) t.ROrder)=
      ∑ i∈positiveNodeGroup A.level b,
        w.measure 1 (nodeTau data i) (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i) := by
  let B := A.base.node.positivePart A.level b
  let f := fun i : I => w.measure 1 (nodeTau data i) (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i)
  have local' (k : Fin 3) (c : Fin 7) : (let t:=A.originalBucket b k c
      w.measure t.count t.tau t.leading (t.middle-nodeShift k*t.count) t.ROrder)=
      ∑ i∈B.group k c,f i := by
    let g := B.group k c
    have mid : (∑ i∈g,(nodeMiddle D i+nodeShift k))-nodeShift k*g.card=∑ i∈g,nodeMiddle D i := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      ring
    simp only [PositiveLedger.originalBucket,NodeRootAssignment.totals]
    rw [show (∑ i∈B.group k c,(nodeMiddle D i+nodeShift k))-nodeShift k*(B.group k c).card=
        ∑ i∈B.group k c,nodeMiddle D i from mid]
    exact sum_linear_aggregate g w (nodeTau data) (nodeLeading D) (nodeMiddle D) (nodeROrder data)
  simp only [local']
  exact B.sum_groups (fun _ _ => f)


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
