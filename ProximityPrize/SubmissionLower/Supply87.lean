import ProximityPrize.SubmissionLower.Finish14Joint
import ProximityPrize.SubmissionLower.Solve14Bank

/-! Use the contact regime selected by the joint residual construction. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Finish14
noncomputable section
open P1 (K)
open Polynomial Finset
open Proof04 (idx)
open K1_13 (extend jet)
open K1_13_6 (GenericField)
open scoped Classical Polynomial

variable {Γ E : Finset K} {s : K → K[X]}

def Supply87 (Γ E : Finset K) (s : K → K[X]) : Prop :=
  ∃ i : ℕ, E.card ≤ 59600 ∧
    letI : ContactRegime87 := ⟨i⟩
    Nonempty (Solve14.Pair Γ E s)

theorem supply87 (weak : Joined99 Γ s) :
    ∃ E, E.card ≤ 59600 ∧ Supply87 Γ E s := by
  obtain ⟨i,W,Q,R,_,hw,nq,nr,qt,qi,rt,ri,orders⟩ := weak
  letI c : ContactRegime87 := ⟨i⟩
  refine ⟨W,hw,i,hw,⟨⟨R,Q,nr,nq,rt,ri,qt,qi,?_⟩⟩⟩
  intro a ha hQ
  obtain ⟨ag,aw⟩ := mem_sdiff.mp ha
  rw [Solve14.mark3_eq] at hQ ⊢
  have ho := (orders a ag aw).resolve_left (fun z => hQ (RingHom.mem_ker.mpr z))
  exact ho

end
end Koala6979.Finish14
