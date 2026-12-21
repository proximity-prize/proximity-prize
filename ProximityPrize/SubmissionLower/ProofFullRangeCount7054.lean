import ProximityPrize.SubmissionLower.ProofFullFastStash7054

set_option autoImplicit false
set_option Elab.async false

section FullRangeCount7054

set_option maxHeartbeats 2110000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35387 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178914 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

variable {d₁ d₂ : Seed} {s₁ s₂ : Strip} {r₁ r₂ : ℕ} {A : Finset K} {stage : Suite}

def Subcase (s : Strip) (d : Seed) (lo hi r n : ℕ) : Prop :=
  ∃ f : Seed, Ready f.grid ∧ Safe f lo hi 1 ∧
    Schedule (whole f) hi n (Leaf s.base (whole f).base d f lo hi r)

def Case (s : Strip) (d : Seed) (lo hi N : ℕ) : Prop :=
  Schedule s hi N (Subcase s d lo hi)

theorem Case.count (h : Case s₀ d lo hi N)
    (rule : IsolatedJet22JSpec7014) (hm : Interval M₀ lo hi)
    {q : Stash M₀ P d lo hi 0} (hq : Within q s₀) :
    Γ.card ≤ N := by
  obtain ⟨r,n,⟨f,hf,hf',hs⟩,hq'⟩ := Schedule.take h hm hq
  obtain ⟨Y₀⟩ := hf'.obtain P hm hf (.inr rfl)
  have hu := Within.full Y₀
  obtain ⟨i,j,hL,hc⟩ := hs.take hm hu
  obtain ⟨A,hA,ha,hl⟩ := (hq'.both hc).take
  have hx := Leaf.count hL rule hm hq hu (Schedule.ok h) hs.ok hA ha
  exact Nat.cast_le (α:=ℚ) |>.mp (by linarith only [hx,hl])

inductive Covered (d : Seed) (lo hi N : ℕ) : Box → Prop
  | last {a : Box} (h : Case (strip d a (finish d)) d lo hi N) : Covered d lo hi N a
  | more {a b : Box} (h : Case (strip d a b) d lo hi N)
      (next : Covered d lo hi N b) : Covered d lo hi N a

theorem Covered.count (h : Covered d lo hi N a₀)
    (rule : IsolatedJet22JSpec7014) (hm : Interval M₀ lo hi)
    (q : Stash M₀ P d lo hi 0) (hq : Below q a₀) : Γ.card ≤ N := by
  induction h with
  | last h => exact h.count rule hm hq.last
  | @more a b h _ ih =>
    rcases hq.split b with h₁ | h₂
    · exact h.count rule hm h₁
    exact ih h₂

structure Works (lo hi N : ℕ) : Prop where
  run : ∀ {u₀ δ} {M₀ : P1.ModelAt 35387 u₀ δ} {Γ : Finset K},
    P1.FamilyAt 178914 M₀ Γ → IsolatedJet22JSpec7014 → Interval M₀ lo hi → Γ.card ≤ N

theorem collect {d : Seed} (hg : Ready d.grid) (hd : Safe d lo hi 0)
    (hh : Covered d lo hi N empty) : Works lo hi N := by
  constructor
  intro _ _ M Γ P hr hm
  obtain ⟨q⟩ := hd.obtain P hm hg (.inl rfl)
  exact hh.count hr hm q (Below.first q)

end Range

end
end Koala7054.Columns

end FullRangeCount7054
