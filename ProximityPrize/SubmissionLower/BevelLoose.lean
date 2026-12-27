import ProximityPrize.SubmissionLower.BevelRank
import ProximityPrize.SubmissionLower.HingeFaces
import ProximityPrize.SubmissionLower.CroppedRank
set_option Elab.async false
set_option linter.all false


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def bulk (a w z p m : ℕ) := ∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x

theorem wide_pool (hp : w≤2*p+1) (a z : ℕ) : Hinge.pool a w z p = Contact.entries a w z := by
  ext x
  rw [Hinge.inside,entry,ord_eq]
  omega

theorem wide_bulk (hp : w≤2*p+1) (a z m : ℕ) : bulk a w z p m = cost a w z m := by
  rw [bulk,wide_pool hp,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Hinge.charge Tickets.Joint.fee Tickets.Joint.saved Contact.loss Tickets.fee Tickets.saved
  rw [Hinge.saturation (by omega : w-(x 1+2*x 2+3*x 3)+x 1≤2*(p-(x 2+x 3))+1)]

theorem wide_entries (hz : w≤z) (a : ℕ) : Contact.entries a w z = Contact.entries a w w := by
  ext x
  rw [entry,entry,ord_eq]
  omega

theorem saved_wide (hz : w≤z) (hw : b+2*c+3*d≤w) (a : ℕ) :
    Tickets.saved w z a b c d = Tickets.saved w w a b c d := by
  apply le_antisymm
  · rw [Tickets.unbounded hw,Tickets.saved]
    apply Nat.add_le_add_left
    exact le_min (le_trans (min_le_left ..) (min_le_left ..))
      (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..) (le_trans (min_le_left ..) (min_le_left ..))))
        (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..)
          (le_trans (min_le_right ..) (min_le_left ..))))
          (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))))
  · unfold Tickets.saved Tickets.gain Tickets.limit
    gcongr

theorem full_bulk (hp : w≤2*p+1) (hz : w≤z) (a m : ℕ) :
    bulk a w z p m = cost a w w m := by
  rw [wide_bulk hp,cost,wide_entries hz,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Contact.loss Tickets.fee
  rw [saved_wide hz hw]

theorem crop_balance (hp : w≤2*p+1) (h : Clipped.BalancedC a w z n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [wide_bulk hp,Hinge.space,wide_pool hp]
  exact h.2

theorem full_balance (hp : w≤2*p+1) (hz : w≤z) (h : Balanced a w n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [full_bulk hp hz,Hinge.space,wide_pool hp,wide_entries hz]
  exact h.2

end Aster71.Bevel
end
end
