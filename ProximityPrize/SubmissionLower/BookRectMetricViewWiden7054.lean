import ProximityPrize.SubmissionLower.BookRectMetricViewFiber7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricViewWiden7054

set_option maxHeartbeats 1420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}
lemma groupPool.widen {q₀ : ℕ} (h : ¬baseOf (dense M F A (cutBox d₀ w a) b₀ e q₀ m) ⊥)
    (hs : A ⊆ Γ) (hγ : γ ∈ A)
    (hf : f ∈ dense M F A (cutBox d₀ w a) b₀ e q₀ (2*(m-b)))
    (hc : ∀ k, HasCap4 (f.coeff k) (cutBox d₀ w b₀))
    (ht : Visible f (mark M F γ))
    (hq : Polynomial.C q ∈ dense M F A (cutBox d₀ w a) b₀ e q₀ (m-b))
    (hr : Signal q (mark M F γ))
    (hd : d ≤ b) (hq₀ : 0 < q₀) (hqe : q₀ ≤ e) (hn : 2*((m-b)/q₀+1) ≤ g+1) (hg : g < p7000)
    (hw₀ : w₀ ≤ w) (hw : w₀ ≤ g+g) (hx : d₀+a+b₀ < p7000)
    (hu : Tuned (dense M F A (cutBox d₀ w₀ a) b₀ e q₀ (m-b)) d₀ w₀ a b₀ g g)
    (ha : OpenAt (weightedRamp M F A (cutBox d₀ w a) b₀ e q₀ m h) 4 d (mark M F γ))
    (hz : ¬cloud (weightedRamp M F A (cutBox d₀ w a) b₀ e q₀ m h) d b (mark M F γ)) :
    Allowed (groupPool b h) m d b (mark M F γ) := by
  refine ⟨groupPool.marks h b hγ,?_⟩
  intro W hW
  have hi := groupPool.includes h b W
  refine ⟨fun V hp hl hc hv => ha V hp (hl.trans hW) hc (fun f hf => hv f (hi _ hf)),?_⟩
  intro V hp hl hd' hb
  have hl' := hl.trans hW
  have ht' : baseOf ((weightedRamp M F A (cutBox d₀ w a) b₀ e q₀ m h).floor b) V :=
    fun f hf => hb f (hi _ hf)
  have hs' : Second (weightedRamp M F A (cutBox d₀ w a) b₀ e q₀ m h) d b V :=
    ⟨hp,le_antisymm (Nat.le_of_not_gt fun hl =>
      ha V hp hl' hl (base_weaken ht' hd)) hd',ht',ha.along hl',hd⟩
  have hm := groupPool.again h hs hf hc (by omega) ht hγ hl' hs' hl hb
  have hcq : HasCap4 q (cutBox d₀ w a) := by simpa using hq.1.cap 0
  have hv := (hr.along hl').cross hp ((slice_degree hcq).trans_lt (by omega)) (ht' _ hq) hm
  have ht₀ : baseOf (dense M F A (cutBox d₀ w₀ a) b₀ e q₀ (m-b)) V := by
    intro p hp
    exact ht' p ⟨hp.1.mono ⟨⟨le_rfl,hw₀,Nat.div_le_div_right hw₀,hw₀⟩,le_rfl⟩ le_rfl,hp.2⟩
  exact hz ⟨V,hs',(hu.no_peak hp hs'.dim hq₀ hqe hn hg hw hx ht₀).resolve_left (not_not.mpr hv),
    hv,hl'⟩




end Ladder
end Rect

end
end Koala7054

end RectMetricViewWiden7054
