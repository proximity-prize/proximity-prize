import ProximityPrize.SubmissionBinaryLower.PrefixLocalReceipt6407
import ProximityPrize.SubmissionBinaryLower.PrefixOverlap6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

/-- Original regular places contribute eleven obligatory units apiece.
The optional finite rewards and the reflected place spend the balance. -/
theorem aggregate_place_cost (R : K[X]) (rn : R≠0) (D : ℕ) (rd : R.natDegree≤D)
    (sites receiver : Finset K) (incl : receiver⊆sites) (cost : Option K→ℕ)
    (finite : ∀ x∈sites,(X-C x)^(cost (some x)+(if x∈receiver then 11 else 0))∣R)
    (infty : X^(cost none)∣reflect D R) :
    (∑ x∈sites,cost (some x))+cost none+11*receiver.card≤D := by
  classical
  have h := place_orders_budget R rn D rd sites (fun x =>
    cost (some x)+(if x∈receiver then 11 else 0)) (cost none) finite infty
  rw [Finset.sum_add_distrib] at h
  have fee : (∑ x∈sites,if x∈receiver then 11 else 0)=11*receiver.card := by
    rw [←Finset.sum_filter]
    rw [show sites.filter (fun x => x∈receiver)=receiver from by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun e => ⟨incl e,e⟩⟩]
    simp [Nat.mul_comm]
  rw [fee] at h
  omega

theorem finite_rootMultiplicity_sum (p : K[X]) (pn : p≠0) (splits : p.Splits)
    (sites : Finset K) (cover : p.roots.toFinset⊆sites) :
    (∑ x∈sites,rootMultiplicity x p)=p.natDegree := by
  classical
  have e : (∑ x∈p.roots.toFinset,rootMultiplicity x p)=∑ x∈sites,rootMultiplicity x p := by
    apply Finset.sum_subset cover
    intro x _ not
    apply rootMultiplicity_eq_zero
    intro r
    exact not (Multiset.mem_toFinset.mpr ((mem_roots pn).mpr r))
  rw [←e]
  simp only [←count_roots]
  rw [Multiset.toFinset_sum_count_eq,←splits.natDegree_eq_card_roots]

/-- Sum the fit debits and the earned residual terms across all places. -/
theorem aggregate_place_reward (p : K[X]) (pn : p≠0) (splits : p.Splits)
    (H : ℕ) (degree : p.natDegree≤H)
    (sites fits : Finset K) (cover : p.roots.toFinset⊆sites) (incl : fits⊆sites)
    (reward : Option K→ℕ)
    (finite : ∀ x∈sites,reward (some x)+(if x∈fits then 3 else 0)=rootMultiplicity x p)
    (infty : reward none=H-p.natDegree) :
    (∑ x∈sites,reward (some x))+reward none+3*fits.card=H := by
  classical
  have e := Finset.sum_congr rfl finite
  rw [Finset.sum_add_distrib,finite_rootMultiplicity_sum p pn splits sites cover] at e
  have fee : (∑ x∈sites,if x∈fits then 3 else 0)=3*fits.card := by
    rw [←Finset.sum_filter]
    rw [show sites.filter (fun x => x∈fits)=fits from by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun e => ⟨incl e,e⟩⟩]
    simp [Nat.mul_comm]
  rw [fee] at e
  omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
