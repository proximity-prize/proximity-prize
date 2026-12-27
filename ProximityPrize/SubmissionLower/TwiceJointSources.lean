import ProximityPrize.SubmissionLower.TwiceShadowCap
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
import ProximityPrize.SubmissionLower.TwiceSky046
import ProximityPrize.SubmissionLower.TwiceJointMotion
import ProximityPrize.SubmissionLower.TwiceCrossReverse
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
theorem Board.fixed_moment {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
    (h : Board N C E (val p.gap) U₀ M ax u) (ss : Survey N G C E p tab) (l₀ : Lens τ ι ν)
    {Q : Motion} (hc : l₀.Compatible Q E)
    (hz : Lens.Invoices Q U₀ M (fun i => (u i).N))
    (filter : Family → Bool) (f : Entry → ℚ) (hb : filter .base = false)
    (hn : ∀ i ∈ U₀, 0 ≤ f (u i))
    (ha : ∀ i ∈ U₀, M i ≠ ⊥ → f (u i) = l₀.bill E (ax i) (M i))
    (hp : ∀ i ∈ U₀, (u i).family ≠ .base → Q.f * f (u i) ≤ (u i).N)
    (hg : ∀ i ∈ U₀, filter (u i).family → l₀.Screen Q (M i)) :
    l₀.FixedSource N C Q tab U₀ (fun i => if filter (u i).family then f (u i) else 0)
      (fun i => (u i).t) (fun i => (u i).N) := by
  have hne (i : κ) (hi : i ∈ U₀) (he : filter (u i).family) : M i ≠ ⊥ := by
    intro h₀
    rw [((h.has i hi).zero h₀).1,hb] at he
    contradiction
  apply l₀.source_fixed (M:=M) (ax:=ax) ss.weights ss.scale hc ss.box _ _ _ _ _ hz
  · intro i hi; split;exact hn i hi;exact le_rfl
  · exact fun i hi => (Dual.val_nn _).trans (h.has i hi).basic.time
  · intro i hi
    split
    next he => exact hp i hi (by intro he';rw [he',hb] at he;contradiction)
    rw [mul_zero]
    exact (h.has i hi).basic.samples
  · intro i hi hn' j hj hm
    split at hn' <;> [skip;contradiction]
    split at hm <;> [skip;contradiction]
    exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
      (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
  intro i hi hn'
  split at hn' <;> [skip;contradiction]
  have he : filter (u i).family := by assumption
  have hm := hne i hi he
  rw [ite_eq_left he]
  exact ⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end Iris71.Geo
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}

variable {Q : Motion} {t₀ b₀ : ℚ}

theorem Survey.linkG (ss : Survey N G C E p tab)
    (hSh : Shadow N C Certificate.shadowGate (Certificate.shadowRate (val p.gap)))
    (hp : firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
    (h : baseLens.FixedSource N C Q tab U₀ w t count) :
    Q.Linked ℕ 3 tab U₀ w t count t₀ (val p.gap) b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
  exact ⟨u.four,q.three,hp i hi hR j f hj he u,
    by have hu := hSh hj u; rwa [he] at hu,.base q.three hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Survey.linkH (ss : Survey N G C E p tab)
    (hSh : Shadow N C Certificate.shadowGate (Certificate.shadowRate (val p.gap)))
    (hp : firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
    (h : firstPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Linked ℕ 4 tab U₀ w t count t₀ (val p.gap) b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
  exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
    by have hu := hSh hj u; rwa [he] at hu,.left,
    h.layer I hI hpos i hi hR j d hj he u⟩

theorem Survey.linkJ (ss : Survey N G C E p tab)
    (hSh : Shadow N C Certificate.shadowGate (Certificate.shadowRate (val p.gap)))
    (hp : firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
    (h : secondPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Linked ℕ 5 tab U₀ w t count t₀ (val p.gap) b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
  exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
    by have hu := hSh hj u; rwa [he] at hu,.right q.four hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Board.linked_sources (h : Board N C E (val p.gap) U₀ M ax u)
    (ss : Survey N G C E p tab)
    (hs : Lens.Invoices p.G U₀ M (fun i => (u i).N))
    (hL : ∀ i ∈ U₀, Dual.Local c D₁ (u i))
    (htot : (∑ i ∈ U₀, (u i).Q) ≤ x)
    (hSh : Shadow N C Certificate.shadowGate (Certificate.shadowRate (val p.gap)))
    (hr : firstPane.FixedPressure N C tab (val 250000) (val p.gap) (val 205000) x) :
    Dual.LinkedSources ℕ p c D₁ U₀ u tab x := by
  have r := ss.recipe
  have hH := invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
  have hg := invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
  have hh := invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
  refine ⟨h.sources ss hs hL htot (hr.pressure ss.left),?_,?_,?_,?_,?_⟩
  · apply ss.linkG hSh hr
    exact h.fixed_moment ss baseLens r.G hs Family.strongG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg) (fun i hi => (h.has i hi).kind.sG r)
  · apply ss.linkH hSh hr
    exact h.fixed_moment ss firstPane.lens (r.H firstPane) hH Family.strongH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh) (fun i hi => (h.has i hi).kind.sH r)
  · apply ss.linkJ hSh hr
    exact h.fixed_moment ss secondPane.lens (r.H secondPane) hH Family.strongJ Entry.J rfl
      (fun i hi => (h.has i hi).basic.reverse) (fun i hi => (h.has i hi).reverse)
      (fun i hi => (h.has i hi).priceJ r.fh) (fun i hi => (h.has i hi).kind.sJ r)
  · apply ss.linkG hSh hr
    exact h.fixed_moment ss baseLens r.g hg Family.useG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg') (fun i hi => (h.has i hi).kind.g r)
  · apply ss.linkH hSh hr
    exact h.fixed_moment ss firstPane.lens r.h hh Family.useH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh') (fun i hi => (h.has i hi).kind.h r)
end Iris71.Geo
end
end
end Twice
