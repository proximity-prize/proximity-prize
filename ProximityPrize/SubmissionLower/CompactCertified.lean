import ProximityPrize.SubmissionLower.CompactHeight
import ProximityPrize.SubmissionLower.NodeContact2421
import ProximityPrize.SubmissionLower.Fees2421
import ProximityPrize.SubmissionLower.Supply87
import ProximityPrize.SubmissionLower.Node2421
import ProximityPrize.SubmissionLower.PoleLocal2421
import ProximityPrize.SubmissionLower.Pole2421

section Pack
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

namespace Koala6980.Height2415
open K1 K1_13 K1_13_4 K1_13_4_2
open Koala6971.TrimBank.Window2421
open scoped BigOperators

def LocalPoleClaim : Prop :=
  ∀ {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (C : ℕ) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V], (C = 10297 ∨ C = 14433) →
    (∀ F ∈ V, Caps box F ∧ seedDegree F ≤ C) →
    (∀ F ∈ V, clipped F) →
    codimIn V (poleCondition P L box (liftX P.H)) ≤ P.H.natDegree * Fees.poleFee C

theorem ready_of_prices
    (price : (∑ q ∈ Finset.range 6790, ∑ k ∈ Finset.range (Pivot.limit q+1),
      ∑ c ∈ Finset.range (min k (2258-k)+1), Pivot.cnt q k c) ≤ 10380274989985)
    (atPole : LocalPoleClaim) : BoundsReady := by
  intro b h hC
  have inside : ∀ F ∈ CompactPhysical.space b h, Caps box F ∧ seedDegree F ≤ b.seed :=
    fun F hm => ⟨(CompactPhysical.space_bounds b h F hm).1,(CompactPhysical.fit b h F hm).1⟩
  have clip : ∀ F ∈ CompactPhysical.space b h, clipped F :=
    fun F hm => (CompactPhysical.fit b h F hm).2
  constructor
  · exact fun x y => node_bound_of_price price b.seed x y _ hC inside clip
  · intro Γ s P L hh
    have bound := atPole P L b.seed (CompactPhysical.space b h) hC inside clip
    rw [hh] at bound
    exact bound

end Koala6980.Height2415
#print axioms Koala6980.Height2415.ready_of_prices
end Pack

section Pack
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Koala6980.Height2415
open P1 (K I)
open Koala6979.Finish14

theorem family_supply (known : BoundsReady) {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt 34183 u del) (F : P1.FamilyAt 179516 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2393) :
    ∃ E, E.card ≤ 298000 ∧ Supply87 Γ E F.scalar :=
  supply87 (family_contact2415 M F known lo hi)
    (family_contact88_1 M F known lo hi) (family_contact88_2 M F known lo hi)
    (family_contact88_3 M F known lo hi) (family_contact88_4 M F known lo hi)

end Koala6980.Height2415
#print axioms Koala6980.Height2415.family_supply
end Pack

section Pack
set_option autoImplicit false
namespace Koala6980.Height2415
open Koala6971.TrimBank.Window2421
theorem ready_of_poles (p : LocalPoleClaim) : BoundsReady :=
  ready_of_prices (by simpa only [Pivot.cnt,Pivot.gain,Pivot.limit,Fees.nodeGain] using Fees.node_price) p
end Koala6980.Height2415
#print axioms Koala6980.Height2415.ready_of_poles
#print axioms Koala6971.TrimBank.Window2421.local_rank
end Pack

section Pack
set_option autoImplicit false
set_option maxRecDepth 18000
namespace Koala6980.Height2415
open P1 (K I)
open Koala6979.Finish14
open Koala6971.TrimBank.Window2421

theorem certified : BoundsReady :=
  ready_of_poles (fun P L C V _ hC fit clip => pole_bound P L C V hC fit clip)

theorem supply2421 {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt 34183 u del) (F : P1.FamilyAt 179516 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2393) :
    ∃ E, E.card ≤ 298000 ∧ Supply87 Γ E F.scalar :=
  family_supply certified M F lo hi

end Koala6980.Height2415
#print axioms Koala6980.Height2415.certified
#print axioms Koala6980.Height2415.supply2421
end Pack
