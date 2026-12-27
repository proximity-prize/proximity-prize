-- Adapted from Sky002 and Sky034 with shared residual bounds in the row hypotheses.
import ProximityPrize.SubmissionLower.TwiceJointMotion
set_option Elab.async false
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Iris71.Certificate
open Finset
structure Bin.LinkedValid (b : Bin) (p : Parameters) (Q : ℚ) (ι κ : Type*) : Prop where
  grid : b.table.Valid
  strongG : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.G 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Prefix I w t 100000000 b.table.size b.table.right b.table.G
  strongH : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.H 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Prefix I w t 100000000 b.table.size b.table.right b.table.H
  strongJ : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.H 5 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Prefix I w t 100000000 b.table.size b.table.right b.table.H
  weakG : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.g 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Mass I w t (rat 100000000 250000) (rat 100000000 5530000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.g p.U₀ p.U₁
      (b.table.moments 0) (b.table.moments 1)
  weakH : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.h 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Mass I w t (rat 100000000 250000) (rat 100000000 5530000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.h p.forHeight.U₀ p.forHeight.U₁
      (b.table.moments 2) (b.table.moments 3)
  coarse : ∀ {I : Finset ι} {w t : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    CoarseSource L (rat 100000000 250000) (rat 100000000 p.gap) (p.G.E*p.G.V) I w t →
    Mass I w t (rat 100000000 250000) (rat 100000000 5530000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.B p.forBoth.U₀ p.forBoth.U₁
      (b.table.moments 4) (b.table.moments 5)
end Iris71.Certificate

namespace Iris71.Dual
open Certificate Finset
universe u v
variable {κ : Type v} {ι : Type u} {p : Parameters} {P : Phase} {D : Catalog} {I : Finset ι}
variable {r : ι → Entry} {L : Layers (val p.mass)} {Q : ℚ} {b : Bin} {n : ℕ}

theorem LinkedSources.nonneg (h : LinkedSources κ p P D I r L Q) : rat 200 0 ≤ Q := by
  rw [rat,Nat.cast_zero,zero_div]
  exact (sum_nonneg fun i hi => (h.basic i hi).charge).trans h.total

theorem LinkedSources.sum_bound (h : LinkedSources κ p P D I r L Q)
    (hs : b.Selected L Q) (hv : b.LinkedValid p Q ι κ) (hd : Bound.{u} P p D b n) :
    (∑ i ∈ I, (r i).N) ≤ val n := by
  have g := hv.weakG hs.2 h.weakG (h.toSources.mass h.g.nonneg)
  have h' := hv.weakH hs.2 h.weakH (h.toSources.mass h.h.nonneg)
  have H := hv.coarse hs.2 h.H (h.toSources.mass h.H.nonneg)
  have J := hv.coarse hs.2 h.J (h.toSources.mass h.J.nonneg)
  apply hd.result hv.grid _ _ h.basic h.localBound
  · exact ⟨hv.strongG hs.2 h.moveG,hv.strongH hs.2 h.moveH,hv.strongJ hs.2 h.moveJ,
      g.pref,h'.pref,H.pref,J.pref⟩
  · exact ⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
      ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end Iris71.Dual

namespace Iris71.Certificate
universe u v
theorem Bin.Valid.link {p : Parameters} {b : Bin} {ι : Type u} {κ : Type v} {Q : ℚ}
    (h : Bin.Valid.{u,v,u,v,u,v,u,v,u} b p) : b.LinkedValid p Q ι κ :=
  ⟨h.grid,fun x g => h.strongG x g.source,
    fun x g => h.strongH x g.source,fun x g => h.strongH x g.source,
    fun x g => h.weakG x g.source,fun x g => h.weakH x g.source,h.coarse⟩
end Iris71.Certificate
end Twice
