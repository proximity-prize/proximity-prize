import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Koala7014.ReverseCheck
open Koala7000.MiddleBanks (WindowCert)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)

/-- One certificate covers all survivor caps compatible with a fixed terminal count. -/
def WindowCheck19 (W : WindowCert) (budget : ℕ) : Prop :=
  reverseGuardsBool W = true ∧
  ∀ {Xstar : Cap4}, Chamber4 Xstar → leCap4 (reserve19 W) Xstar →
    leCap4 Xstar (curOfOnes W.ones ⟨1, by decide⟩).1 →
    reverseExpr (priceAt W Xstar) Xstar ≤ (budget : ℤ)

/-- The check either uses the actual heavy count or groups all larger counts. -/
def Choice21 (V : WindowCert) (z h budget : ℕ) : Prop :=
  ∃ (n : ℕ) (sw : Bool), n ≤ h ∧ (sw = false → n = h) ∧
    WindowCheck19 (phase19 V z n sw) budget

/-- Products of two distinct high-window narrow components force a proper
generic partner for at least one of them. -/
def AllCharges19 (V : WindowCert) (budget : ℕ) : Prop :=
  ∀ z h : ℕ, h ≤ z → z ≤ (if isHiWindow V then 1 else 5) → Choice21 V z h budget

theorem allCharges_cases19 {V : WindowCert} {b : ℕ}
    (hi : isHiWindow V = true)
    (h00 : Choice21 V 0 0 b)
    (h10 : Choice21 V 1 0 b)
    (h11 : Choice21 V 1 1 b) : AllCharges19 V b := by
  intro z n hn hz
  rw [if_pos hi] at hz
  have hz1 : z = 0 ∨ z = 1 := by omega
  rcases hz1 with rfl | rfl
  · obtain rfl : n = 0 := by omega
    exact h00
  · have hn1 : n = 0 ∨ n = 1 := by omega
    rcases hn1 with rfl | rfl
    · exact h10
    · exact h11

def AllBranches20 (W : WindowCert) (budget : ℕ) : Prop :=
  ∀ d w v : ℕ, d ≤ W.h1.D → w ≤ W.h1.w → w ≤ 2 * d →
    ∃ b : Branch19, contains20 b d w v ∧ AllCharges19 (splitW W b) budget

def fastHi20 (W : WindowCert) (D : FastRevData) (price : ℕ) : Bool :=
  reverseGuardsBool W && isHiWindow W &&
    decide (mkFastRevData { W with tight := true } = D) &&
    checkBoxFuel D price 23 D.d D.u1d D.z D.u1t D.z D.u1u (2 * D.z) D.u1w

theorem high20 {W : WindowCert} (D : FastRevData) {price : ℕ}
    (h : fastHi20 W D price = true) : WindowCheck19 W price := by
  simp only [fastHi20, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, hi⟩, hd⟩, hb⟩ := h
  exact ⟨hg, fun hc hl hu => reverse_checked_hi19 hi hd hb hc hl hu⟩

def fastLo20 (W : WindowCert) (D E : FastRevData) (price : ℕ) : Bool :=
  reverseGuardsBool W &&
    decide (mkFastRevData { W with tight := false } = D) &&
    decide (mkFastRevData { W with tight := true } = E) &&
    checkBoxFuel D price 23 0 D.u1d 0 D.u1t 0 (cutLevel W - 1) 0 D.u1w &&
    checkBoxFuel E price 23 0 E.u1d 0 E.u1t (cutLevel W) E.u1u 0 E.u1w

theorem low20 {W : WindowCert} (D E : FastRevData) {price : ℕ}
    (h : fastLo20 W D E price = true) : WindowCheck19 W price := by
  simp only [fastLo20, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hg, hd⟩, he⟩, hb⟩, hc⟩ := h
  exact ⟨hg, fun hx _ hu => reverse_check_cut hd he hb hc hx hu⟩

end Koala7014.ReverseCheck
