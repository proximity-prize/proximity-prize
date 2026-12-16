import ProximityPrize.SubmissionBinaryLower.FourthPoleFlow48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Graph
variable {q d : ℕ} (g : Graph K q d)
theorem column [Fintype K] (D s a k m n:ℕ) (A L:K[X])
    (nz:A*L≠0) (room:(A*L).natDegree+n≤ Fintype.card K)
    (size:d+2*(A.natDegree+(m+D*d))< g.S.card*d) (hd:5*a≤ D)
    (capacity:m+D*d< L.natDegree+2*n) :
    ∃T:K[X][X] →ₗ[K] (Fin (5*a-free s a k)×Fin q×Fin n→ K), ∀P:K[X][X],
      (∀i,(P.coeff i).natDegree≤ q*D) → P.natDegree≤ m →
      (∀z∈g.S,g.r z^(free s a k)∣P.map (evalRingHom z)) →
      (∀z∈g.S,g.r z^(5*a)∣(A*P.map (evalRingHom z)).derivative) →
      (∀j<5*a,∀u< q,L∣g.jet D j u P) →
      T P=0 → ∀z∈g.S,g.r z^(5*a)∣P.map (evalRingHom z) := by
  let f:=free s a k
  let len:=5*a-f
  have pos : f≤5*a := min_le_left _ _
  have ltj (i:Fin len) : f+i.val<5*a := by unfold len at i;omega
  have plan := fun i:Fin len => g.horizontal D (f+i.val) m n A L nz room size
    ((ltj i).le.trans hd) (lt_of_le_of_lt (Nat.add_le_add (le_refl _)
      (Nat.mul_le_mul_right d (Nat.sub_le D (f+i.val)))) capacity)
  refine ⟨LinearMap.pi (fun i:Fin len×Fin q×Fin n =>
    (LinearMap.proj i.2).comp (plan i.1).choose),?_⟩
  intro P hP pm first ddiv clip zero
  have loop (j:ℕ) (hj:j≤ len) : ∀z∈g.S,g.r z^(f+j)∣P.map (evalRingHom z) := by
    induction j with
    | zero => simpa [f] using first
    | succ j ih =>
      let i:Fin len:=⟨j,hj⟩
      change ∀z∈g.S,g.r z^(f+i.val+1)∣P.map (evalRingHom z)
      refine (plan i).choose_spec P hP pm (ih (by omega))
        (fun z hz=>(pow_dvd_pow _ (ltj i)).trans (ddiv z hz)) (clip _ (ltj i)) ?_
      ext v
      exact congrFun zero (i,v)
  simpa only [len,Nat.add_sub_of_le pos] using loop len (le_refl _)
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48
