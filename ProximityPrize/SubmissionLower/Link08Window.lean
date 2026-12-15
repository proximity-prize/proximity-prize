import ProximityPrize.SubmissionLower.Link08Ledger
import ProximityPrize.SubmissionLower.Critical04

/-!
Price the complement of the main pool on the original family. Two
graphs may share the direct allowance. For a large first factor the
two-cut construction pays a smaller bill on the combined projection.
-/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Link08
noncomputable section
open Finset
open scoped Classical
open K1 (I K)
open K1_14 (Jet)
open Part29 (Chart)
open Join04 (off off_sub)

def doubleWidth : ℕ → ℕ
  | 2 => 23
  | 3 => 16
  | 4 => 13
  | 5 => 10
  | 6 => 9
  | 7 => 8
  | _ => 0

theorem tariffs {d a : ℕ} (e : Endpoint d) (low : 2 ≤ a) (high : a ≤ 7) :
    2 * fee d a (doubleWidth a) ≤ directLimit d := by
  rcases e with rfl | rfl <;> interval_cases a <;> decide

variable {u : P1.Words} {del : Finset I} {M : P1.ModelAt 33949 u del}
  {Γ Δ : Finset K} {F : P1.FamilyAt 179633 M Γ} {c : Chart F}
  {G H : Jet} {a b d : ℕ}

/-- The two supports may have different degrees and can overlap.
The price test permits a trade between their seed widths. -/
def Duo (F : P1.FamilyAt 179633 M Γ) (T : Finset K) (d : ℕ) : Prop :=
  ∃ (G H : Jet) (a s b t : ℕ), Graph G a s ∧ Graph H b t ∧
    fee d a s + fee d b t ≤ directLimit d ∧ ∀ x ∈ T, On F G x ∨ On F H x

theorem double_cover (endpoint : Endpoint d)
    (g : Graph G a (doubleWidth a)) (k : Graph H b (doubleWidth b))
    (roots : ∀ x ∈ Δ, On F G x ∨ On F H x) : Duo F Δ d := by
  have first := tariffs endpoint g.low g.high
  have second := tariffs endpoint k.low k.high
  exact ⟨G,H,a,_,b,_,g,k,by omega,roots⟩

theorem Ledger.with_direct (h : Ledger c Δ) (lo : 2416 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2733) (sub : Δ ⊆ Γ)
    (paid : (Γ \ Δ).card ≤ directLimit d) : Γ.card ≤ ceiling d := by
  have split := card_sdiff_add_card_eq_card sub
  have price := h.count lo hi sub
  unfold ceiling
  omega

theorem Ledger.with_pair (h : Ledger c Δ) (lo : 2416 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2733) (sub : Δ ⊆ Γ)
    (deg : FitsDegree M d) (pair : Duo F (Γ \ Δ) d) : Γ.card ≤ ceiling d := by
  obtain ⟨G,H,a,s,b,t,g,k,cheap,roots⟩ := pair
  exact h.with_direct lo hi sub ((pair_price g k deg lo hi sdiff_subset roots).trans cheap)

theorem early_roots (F : P1.FamilyAt 179633 M Γ) (G : Jet) :
    ∀ x ∈ Γ \ off F G, On F G x := by
  intro x hx
  obtain ⟨m,out⟩ := mem_sdiff.mp hx
  by_contra nz
  exact out (mem_filter.mpr ⟨m,nz⟩)

theorem from_selection (c : Chart F) (lo : 2416 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2733) (deg : FitsDegree M d)
    (endpoint : Endpoint d)
    (s : Join04.Selection F) (h : Ledger c (off F s.early)) : Γ.card ≤ ceiling d := by
  have sub := off_sub F s.early
  by_cases pair : Duo F (Γ \ off F s.early) d
  · exact h.with_pair lo hi sub deg pair
  have ctx : Join04.Context c (Γ \ off F s.early) s.early :=
    ⟨lo,hi,sdiff_subset,early_roots F s.early,Join04.fixed_estimate F hi⟩
  rcases resolve ctx (eligible_early s.early_kind) with small | closed
  · exact h.with_direct lo hi sub (small.count ctx endpoint deg)
  exact (h.with_rescue lo hi sub closed).trans (by rcases endpoint with rfl | rfl <;> decide)

/-- No assumptions on a graph cover, chart, auxiliary selection or
payment ledger. Each is produced or discharged on the given family. -/
theorem family (F : P1.FamilyAt 179633 M Γ) (lo : 2416 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2733) (deg : FitsDegree M d)
    (endpoint : Endpoint d) : Γ.card ≤ ceiling d := by
  obtain ⟨c⟩ := Part29.chart_exists F
  obtain ⟨s⟩ := Join04.select_rows c lo hi
  obtain ⟨A,start⟩ := Crit04.introduction F hi s
  exact from_selection c lo hi deg endpoint s (ledger c hi start)

/-- First 27 signed heights, priced at their own degree endpoint. -/
theorem window : Part03.WindowBound 2416 2442 273917986232393485 := by
  intro u del M Γ F lo hi
  exact family (d := 133513) F (by omega) (by omega)
    ⟨by omega,by decide⟩ (Or.inl rfl)

/-- The remaining heights use the wider physical bound. -/
theorem continuation : Part03.WindowBound 2443 2733 274168767830948827 := by
  intro u del M Γ F lo hi
  exact family (d := 133804) F (by omega) (by omega)
    ⟨by omega,by decide⟩ (Or.inr rfl)

theorem middle : Part03.WindowBound 2416 2733 274168767830948827 := by
  intro u del M Γ F lo hi
  by_cases cut : M.overhead ≤ 2442
  · exact (window u del M Γ F lo cut).trans (by decide)
  exact continuation u del M Γ F (by omega) hi

theorem assigned : Part03.WindowBound 2416 2733 274816574288743053 :=
  fun u del M Γ F lo hi => (middle u del M Γ F lo hi).trans (by decide)

#print axioms tariffs
#print axioms double_cover
#print axioms Ledger.with_pair
#print axioms from_selection
#print axioms family
#print axioms window
#print axioms middle
#print axioms assigned
end
end Koala6980.Link08

#print axioms Koala6980.Link08.middle
