import ProximityPrize.SubmissionLower.Arithmetic86
/-! Sorted endpoint lists encode the consecutive intervals in each
packing assertion. The head and tail certificates use the same slicing. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace Koala6979.Solve12.Tight
noncomputable section
open K1_13 (Shape)
open Proof07 (dot)
def lift93 (f:ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | i,j,[] => f i j
  | i,j,k::ks => f i k && lift93 f (k+1) j ks

def rocks93 (p:Shape → Bool):Bool:= p ⟨1,0,0⟩ && p ⟨1,2,0⟩ && p ⟨1,3,1⟩

theorem front93 {r v t:Shape} {b i j:ℕ} (ks:List ℕ)
    (test:lift93 (fun a z=>rocks93 (fun q=>decide
      (bound r b z q + (r.j-a)*rate t q ≤ dot v q))) i j ks=true):Front r v t b i j:=by
  induction ks generalizing i with
  | nil =>
    apply front
    simpa only [Three,u0,u1,u2,lift93,rocks93,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using test
  | cons k ks ih =>
    rw [lift93,Bool.and_eq_true] at test
    apply Front.join k _ (ih test.2)
    apply front
    simpa only [Three,u0,u1,u2,rocks93,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using test.1

theorem back93 {r t:Shape} {b i j:ℕ} (ks:List ℕ)
    (test:lift93 (fun a z=>rocks93 (fun q=>decide
      (bound r b z q ≤ a*rate t q))) i j ks=true):Back r t b i j:=by
  induction ks generalizing i with
  | nil =>
    apply back
    simpa only [Three,u0,u1,u2,lift93,rocks93,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using test
  | cons k ks ih =>
    rw [lift93,Bool.and_eq_true] at test
    apply Back.join k _ (ih test.2)
    apply back
    simpa only [Three,u0,u1,u2,rocks93,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using test.1
end
end Koala6979.Solve12.Tight
