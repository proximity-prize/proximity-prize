import ProximityPrize.SubmissionBinaryLower.PackOfFourthGram47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

namespace Quintic47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)

def dot (Q:Finset J) (f:I→ J→ℝ) (s t:I) : ℝ := ∑k∈Q,f s k*f t k

def Pos (S:Finset I) (G:I→ I→ℝ) : Prop :=
  ∀w:I→ℝ,0≤∑i∈S,∑j∈S,w i*w j*G i j

theorem form (w:I→ℝ) :
    (∑i∈S,∑j∈S,w i*w j*dot Q f i j) =
    ∑a∈Q,(∑i∈S,w i*f i a)^2 := by
  calc
    _ = ∑p∈S×ˢS,∑a∈Q,(w p.1*f p.1 a)*(w p.2*f p.2 a) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _=> Finset.sum_congr rfl fun j _=>?_
      unfold dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _=>?_
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _=>?_
      rw [Finset.sum_product,pow_two,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _=>?_
      rw [Finset.mul_sum]

theorem dot_pos : Pos S (dot Q f) := by
  intro w
  rw [form]
  exact Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem Pos.times {G:I→ I→ℝ} (h:Pos S G) :
    Pos S (fun i j=>G i j*dot Q f i j) := by
  intro w
  suffices hh : (∑i∈S,∑j∈S,w i*w j*(G i j*dot Q f i j))=
      ∑a∈Q,∑i∈S,∑j∈S,(w i*f i a)*(w j*f j a)*G i j by
    rw [hh]
    exact Finset.sum_nonneg fun a _=>h (fun i=>w i*f i a)
  rw [Finset.sum_comm (s:=Q)]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finset.sum_comm (s:=Q)]
  refine Finset.sum_congr rfl fun j _=>?_
  unfold dot
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _=>?_
  ring

theorem cube_form (w:I→ℝ) :
    (∑i∈S,∑j∈S,w i*w j*dot Q f i j^3) =
    ∑a∈Q,∑b∈Q,∑c∈Q,(∑i∈S,w i*(f i a*f i b*f i c))^2 := by
  let h (i:I) (p:J×J×J) := f i p.1*f i p.2.1*f i p.2.2
  have eq (i j:I) : dot Q f i j^3=dot (Q×ˢ(Q×ˢQ)) h i j := by
    rw [pow_succ',pow_two]
    unfold dot
    rw [Finset.sum_product,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _=>?_
    rw [Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _=>?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _=>?_
    simp only [h]
    ring
  simp_rw [eq]
  rw [form]
  simp only [Finset.sum_product,h]

end
end Quintic47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
