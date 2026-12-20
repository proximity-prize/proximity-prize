import ProximityPrize.SubmissionLower.ScopedFunding7040
import ProximityPrize.SubmissionLower.Triad7039

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000

namespace Koala7039

open Finset MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 jetPoint)
open Koala7000.StaticDiff (T7000)
open Koala7000.MiddleBanks
open Koala7000.Cascade26A
open Koala7000.Anchor25QCert
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact
open Koala7039.Projection
open scoped Classical

noncomputable section

/-- The exceptional profiles with a checked quote instead of a projection charge. -/
def HighTailCheap (m d r h : ℕ) : Prop :=
  h = 1 ∧ ((r = 2 ∧ (d = 9 ∨ d = 10 ∨ d = 11)) ∨
    (r = 3 ∧ (d = 5 ∨ (m ≤ 3200 ∧ (d = 6 ∨ d = 10 ∨ d = 11)))))

structure HighTailQuotes (W : WindowCert) : Prop where
  regular : ∀ {m : ℕ}, W.lo ≤ m → m ≤ W.hi → ∀ x, ¬exceptional x →
    LocalQuote (xPlan W) m x (scopedPlainCeiling (xPlan W))
  cheap : ∀ {m : ℕ}, W.lo ≤ m → m ≤ W.hi → ∀ x,
    HighTailCheap m x.1.1 x.1.2.2.2 x.1.2.2.1 →
      LocalQuote (xPlan W) m x (scopedPlainCeiling (xPlan W))

/-- A quotient table rated against the support and shape caps of a height group. -/
structure HighTailRatedGroup (l u deg rank layer support : ℕ)
    (cap : Ceiling := (384,129,62,4200000)) : Prop where
  regular : ∀ {m d r h H : ℕ}, l ≤ m → m ≤ u → H ≤ support →
    d ≤ deg → r ≤ rank → h ≤ layer → ¬exceptional ((d,0,h,r),0) →
      QuoteWithin true m d r h H cap
  cheap : ∀ {m d r h H : ℕ}, l ≤ m → m ≤ u → H ≤ support → HighTailCheap m d r h →
    QuoteWithin true m d r h H cap

theorem high_tail_quotes_from_group {W : WindowCert} {l u deg rank layer support : ℕ} {cap : Ceiling}
    (tables : HighTailRatedGroup l u deg rank layer support cap) (hl : l ≤ W.lo) (hu : W.hi ≤ u)
    (high : 2600 < W.hi) (hs : rowEightSupport (xPlan W) ≤ support)
    (hd : (W.ones 8).D / ((W.ones 8).g + 1) ≤ deg)
    (hr : (W.ones 8).w / ((W.ones 8).g + 1) ≤ rank)
    (hh : (W.ones 8).u / ((W.ones 8).g + 1) ≤ layer)
    (ceiling : scopedPlainCeiling (xPlan W) = cap) : HighTailQuotes W where
  regular := by
    intro m hml hmh x regular H hH xd xr xh
    have quote := tables.regular (hl.trans hml) (hmh.trans hu) (hH.trans hs)
      (xd.trans hd) (xr.trans hr) (xh.trans hh) (by
        simpa only [exceptional,bonus,wideCase] using regular)
    change QuoteWithin (decide (2600 < W.hi)) m x.1.1 x.1.2.2.2 x.1.2.2.1 H
      (scopedPlainCeiling (xPlan W))
    rw [ceiling, decide_eq_true high]
    exact quote
  cheap := by
    intro m hml hmh x cheap H hH _ _ _
    have quote := tables.cheap (hl.trans hml) (hmh.trans hu) (hH.trans hs) cheap
    change QuoteWithin (decide (2600 < W.hi)) m x.1.1 x.1.2.2.2 x.1.2.2.1 H
      (scopedPlainCeiling (xPlan W))
    rw [ceiling, decide_eq_true high]
    exact quote

structure HighTailFunding (W : WindowCert) : Prop where
  lo : 2901 ≤ W.lo
  hi : W.hi ≤ 3349
  band : W.hi ≤ 3000 ∨ 3001 ≤ W.lo
  sizes : sizeOK W ∧ W.ones 4 = W.ones 5 ∧ common (xPlan W) ∧ W.h0.A ≤ 25000
  plain : scopedFeasible W .plain 50000000000
  twoSmall : scopedFeasible W .small 22000000000000000
  twoWide : scopedFeasible W .wide 28100000000000000
  twoLarge : scopedFeasible W .large 30900000000000000
  twoEarlyEight : W.hi ≤ 3000 → scopedFeasible W (.custom 8 1 2) 33170000000000000
  twoLateEight : 3001 ≤ W.lo → scopedFeasible W (.custom 8 1 2) 32400000000000000
  threeShort : scopedFeasible W (.custom 7 2 3) 37090000000000000
  threeEarlyNine : W.hi ≤ 3000 → scopedFeasible W (.custom 9 2 3) 41060000000000000
  threeLateNine : 3001 ≤ W.lo → scopedFeasible W (.custom 9 2 3) 39820000000000000
  threeSix : 3201 ≤ W.hi → scopedFeasible W (.custom 6 2 3) 37090000000000000
  threeLong : 3201 ≤ W.hi → scopedFeasible W (.custom 10 2 3) 42950000000000000

/-- Coverage of the single-source projection for a funded class and height range. -/
def HighTailProjectionBound (C : Poly4 → ℕ → ℕ → Prop) (l d k : ℕ) : Prop :=
  ∀ {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K}
    {F : P1.FamilyAt 179050 M Γ} {p : Poly4} {a : ℕ},
    391 ≤ M.overhead → M.overhead ≤ 3349 → l ≤ M.overhead.toNat → M.overhead.toNat ≤ 3349 →
    C p d a → p.degreeOf 3 = a → 1 ≤ a → a ≤ 398 →
    ∀ {Δ : Finset K}, Δ ⊆ Γ →
      (∀ γ ∈ Δ, MvPolynomial.eval (jetPoint M F γ) p = 0) → Δ.card ≤ k

structure HighTailProjections : Prop where
  twoSmall : HighTailProjectionBound Pencil 2901 4 22000000000000000
  twoWide : HighTailProjectionBound Pencil 2901 6 28100000000000000
  twoLarge : HighTailProjectionBound Pencil 2901 7 30900000000000000
  twoEarlyEight : HighTailProjectionBound Pencil 2901 8 33170000000000000
  twoLateEight : HighTailProjectionBound Pencil 3001 8 32400000000000000
  threeShort : HighTailProjectionBound Triad 2901 8 37090000000000000
  threeEarlyNine : HighTailProjectionBound Triad 2901 9 41060000000000000
  threeLateNine : HighTailProjectionBound Triad 3001 9 39820000000000000
  threeLong : HighTailProjectionBound Triad 3201 11 42950000000000000

theorem high_tail_cover {W : WindowCert} (quotes : HighTailQuotes W) {u del}
    (M : P1.ModelAt 35115 u del) (hl : W.lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ W.hi) :
    ScopedCover M W := Or.inr (quotes.regular hl hh)

/-- A window may handle a cheap profile with a quote or a separately funded projection. -/
def HighTailCheapService (W : WindowCert) : Prop :=
  ∀ {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K} {F : P1.FamilyAt Koala7000.StaticDiff.T7000 M Γ}
    {A : Finset K} {D : Donors (xPlan W) A (kernels M F)} {p : Poly4},
    391 ≤ M.overhead → M.overhead ≤ 3349 → W.lo ≤ M.overhead.toNat → M.overhead.toNat ≤ W.hi →
    A ⊆ Γ → ScopedCarrier M F W A D → Irreducible p → Terminal D p →
    HighTailCheap M.overhead.toNat (exactClass4 p).1.1 (exactClass4 p).1.2.2.2 (exactClass4 p).1.2.2.1 →
    ScopedSettled M F A W p

theorem high_tail_budget_of_service {W : WindowCert} (f : HighTailFunding W)
    (serve : HighTailCheapService W) (projection : HighTailProjections) : ScopedBudget39 W where
  sizes := f.sizes.1
  copy := f.sizes.2.1
  init := f.sizes.2.2.1
  hA := f.sizes.2.2.2
  plain := f.plain
  hard := by
    intro u del M Γ F A D _ hhi hl hh hs b p hi hp _ he
    have hmLo := f.lo.trans hl
    have hmHi := hh.trans f.hi
    have h391 : 391 ≤ M.overhead := by omega
    let x := exactClass4 p
    change exceptional x at he
    by_cases cheap : HighTailCheap M.overhead.toNat x.1.1 x.1.2.2.2 x.1.2.2.1
    · exact serve h391 hhi hl hh hs b hi hp cheap
    have hc := chamber4_exactClass4 p
    change Chamber4 x.1 at hc
    unfold Chamber4 at hc
    have ha := hp.a
    have hmax := hp.maxA
    change 1 ≤ x.2 at ha
    have hS : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
    have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
      fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2
    unfold exceptional bonus wideCase at he
    unfold HighTailCheap at cheap
    by_cases hr : x.1.2.2.2 = 2
    · have hu : x.1.2.2.1 = 1 := by omega
      have pc (d : ℕ) (hd : x.1.1 ≤ d) : Pencil p d x.2 := by
        refine ⟨hi, ?_, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩
        · rw [degreeOf_eq_sup]; exact hu
        · refine ⟨⟨hd, ?_, hu.le, hr.le⟩, le_rfl⟩
          change x.1.2.1 ≤ 2
          omega
      by_cases h4 : x.1.1 ≤ 4
      · refine scoped_paid_settled b f.twoSmall ?_ ?_
        · change leClass4 Reserve.small.loss x
          simp only [Reserve.loss,leClass4,leCap4]; omega
        · exact projection.twoSmall h391 hhi hmLo hmHi (pc 4 h4) rfl ha hmax hS hv
      by_cases h6 : x.1.1 ≤ 6
      · refine scoped_paid_settled b f.twoWide ?_ ?_
        · change leClass4 Reserve.wide.loss x
          simp only [Reserve.loss,leClass4,leCap4]; omega
        · exact projection.twoWide h391 hhi hmLo hmHi (pc 6 h6) rfl ha hmax hS hv
      by_cases h7 : x.1.1 ≤ 7
      · refine scoped_paid_settled b f.twoLarge ?_ ?_
        · change leClass4 Reserve.large.loss x
          simp only [Reserve.loss,leClass4,leCap4]; omega
        · exact projection.twoLarge h391 hhi hmLo hmHi (pc 7 h7) rfl ha hmax hS hv
      have h8 : x.1.1 ≤ 8 := by omega
      rcases f.band with early|late
      · refine scoped_paid_settled b (f.twoEarlyEight early) ?_ ?_
        · change leClass4 (Reserve.custom 8 1 2).loss x
          simp only [Reserve.loss,leClass4,leCap4]; omega
        · exact projection.twoEarlyEight h391 hhi hmLo hmHi (pc 8 h8) rfl ha hmax hS hv
      · refine scoped_paid_settled b (f.twoLateEight late) ?_ ?_
        · change leClass4 (Reserve.custom 8 1 2).loss x
          simp only [Reserve.loss,leClass4,leCap4]; omega
        · exact projection.twoLateEight h391 hhi (late.trans hl) hmHi (pc 8 h8) rfl ha hmax hS hv
    · have hu : x.1.2.2.1 = 1 := by omega
      have hr3 : x.1.2.2.2 = 3 := by omega
      have pc (d : ℕ) (hd : x.1.1 ≤ d) : Triad p d x.2 := by
        refine ⟨hi, ?_, hasCap4_mono ?_ (hasCap4_exactClass4 p), hr3, by omega⟩
        · rw [degreeOf_eq_sup]; exact hu
        · refine ⟨⟨hd, ?_, hu.le, hr3.le⟩, le_rfl⟩
          change x.1.2.1 ≤ 3
          omega
      by_cases h8 : x.1.1 ≤ 8
      · by_cases h6 : x.1.1 = 6
        · refine scoped_paid_settled b (f.threeSix (by omega)) ?_ ?_
          · change leClass4 (Reserve.custom 6 2 3).loss x
            simp only [Reserve.loss,leClass4,leCap4]; omega
          · exact projection.threeShort h391 hhi hmLo hmHi (pc 8 h8) rfl ha hmax hS hv
        · refine scoped_paid_settled b f.threeShort ?_ ?_
          · change leClass4 (Reserve.custom 7 2 3).loss x
            simp only [Reserve.loss,leClass4,leCap4]; omega
          · exact projection.threeShort h391 hhi hmLo hmHi (pc 8 h8) rfl ha hmax hS hv
      by_cases h9 : x.1.1 ≤ 9
      · rcases f.band with early|late
        · refine scoped_paid_settled b (f.threeEarlyNine early) ?_ ?_
          · change leClass4 (Reserve.custom 9 2 3).loss x
            simp only [Reserve.loss,leClass4,leCap4]; omega
          · exact projection.threeEarlyNine h391 hhi hmLo hmHi (pc 9 h9) rfl ha hmax hS hv
        · refine scoped_paid_settled b (f.threeLateNine late) ?_ ?_
          · change leClass4 (Reserve.custom 9 2 3).loss x
            simp only [Reserve.loss,leClass4,leCap4]; omega
          · exact projection.threeLateNine h391 hhi (late.trans hl) hmHi (pc 9 h9) rfl ha hmax hS hv
      · refine scoped_paid_settled b (f.threeLong (by omega)) ?_ ?_
        · change leClass4 (Reserve.custom 10 2 3).loss x
          simp only [Reserve.loss,leClass4,leCap4]; omega
        · exact projection.threeLong h391 hhi (by omega) hmHi (pc 11 (by omega)) rfl ha hmax hS hv

theorem high_tail_budget {W : WindowCert} (f : HighTailFunding W)
    (quotes : HighTailQuotes W) (projection : HighTailProjections) : ScopedBudget39 W := by
  apply high_tail_budget_of_service f ?_ projection
  intro _ _ _ _ _ _ _ p _ _ hl hh _ b _ hp cheap
  exact scoped_menu_settled_with b hp (Or.inr (quotes.cheap hl hh (exactClass4 p) cheap))

#print axioms high_tail_budget

end
end Koala7039
