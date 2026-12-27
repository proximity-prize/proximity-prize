import ProximityPrize.SubmissionBinaryLower.AstraGraph73
import ProximityPrize.SubmissionBinaryLower.AstraLanes73

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
open Lanes73

def laneSlot73 (z : L) (f : Fibre) (hit dep : K → ℕ) : Slot47 where
  d := deck z f
  live i := dep i ≠ 0
  word i := word z f (hit i) (dep i)

theorem laneSlot73_points (z : L) {f : Fibre} {hit dep : K → ℕ} {i : K} {h : ℕ}
    (st : State f h (hit i) (dep i)) :
    let d := laneSlot73 z f hit dep
    d.credit i = 10000*h+40500*hit i ∧ d.cnt i i = dep i ∧
    dep i + 2*hit i ≤ h ∧ (grid f = 1 → (d.scored i [z] ↔ hit i = 1)) := by
  dsimp only
  rw [Slot47.self]
  by_cases hz : dep i = 0 <;> simpa [Slot47.credit, Slot47.scored, laneSlot73, hz] using Lanes73.points z st

theorem laneSlot73_pair (z : L) {f : Fibre} {hit dep : K → ℕ} {i j : K} {h₁ h₂ m : ℕ}
    (si : State f h₁ (hit i) (dep i)) (sj : State f h₂ (hit j) (dep j))
    (bound : (f ≠ .exceptional ∨ hit i = hit j) → min (dep i) (dep j) ≤ m) :
    (laneSlot73 z f hit dep).cnt i j ≤ m := by
  let d := laneSlot73 z f hit dep
  by_cases same : f ≠ .exceptional ∨ hit i = hit j
  · have l : d.both i j ⊆ d.both i i := by
      intro k hk
      obtain ⟨hk,hi,_⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk,hi,hi⟩
    have r : d.both i j ⊆ d.both j j := by
      intro k hk
      obtain ⟨hk,_,hj⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk,hj,hj⟩
    refine le_trans (le_min ?_ ?_) (bound same)
    · rw [← (laneSlot73_points (hit:=hit) (dep:=dep) (i:=i) z si).2.1]
      exact Finset.card_le_card l
    · rw [← (laneSlot73_points (hit:=hit) (dep:=dep) (i:=j) z sj).2.1]
      exact Finset.card_le_card r
  obtain ⟨eq,ne⟩ := not_or.mp same
  have ef := not_not.mp eq
  subst f
  have empty : d.both i j = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro k hk
    obtain ⟨hk,⟨li,pi⟩,lj,pj⟩ := Finset.mem_filter.mp hk
    exact separated z si sj ne li lj (d.d.pos k hk) pi pj
  change (d.both i j).card ≤ m
  rw [empty,Finset.card_empty]
  exact Nat.zero_le _

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
