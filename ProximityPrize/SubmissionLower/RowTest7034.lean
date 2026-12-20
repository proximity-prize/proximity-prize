import ProximityPrize.SubmissionLower.BandTest7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open Finset
open Koala7000.TriNodeRank (triLayerIndex triLayerRank triLayerCount triCount triDegreeSum triIndexSum triRank)
open K1 (I)
open scoped BigOperators


def limitTest (B : Band) : Bool :=
  decide (B.d ≤ B.y.d ∧ B.r ≤ B.y.r ∧ 10000 ≤ B.y.a ∧ B.b1 ≤ B.y.b ∧
    B.y.a ≤ 46000000 ∧ B.d+B.y.d ≤ 279 ∧ B.r+B.y.r ≤ 65 ∧ B.y.r ≤ B.y.d ∧
    B.y.r-B.r ≤ B.y.d-B.d ∧ dep B.y ≤ B.g ∧ B.c*B.hi < B.s*179050 ∧
    maxPrice B ≤ extra B.r ∧
    ((131071:ℤ)+3350)*(B.y.d-B.d : ℕ) + B.hi ≤
    plain B.s B.c B.hi + 2*3350*((B.g : ℤ)-(B.d+B.r : ℕ)))

def certTest (B : Band) (w₀ w₁ w₂ w₃ : SupportLine) : Bool :=
  limitTest B &&
  (testPrice B 0 B.b0 w₀ && testPrice B 10000 B.b0 w₁ &&
   testPrice B 0 B.b1 w₂ && testPrice B 10000 B.b1 w₃)

def Win (x : Box) (h l : ℕ) (v : I → ℕ) :=
  ∃ (y : Box) (s c g : ℕ), Usable x y s c g h l v ∧ Rates x y

def RangeWin (d r b0 b1 lo hi : ℕ) :=
  ∀ {a b h l : ℕ} {v : I → ℕ}, CaseData ⟨d,r,a,b⟩ h l v →
    b0 ≤ b → b ≤ b1 → lo ≤ l → l ≤ hi → Win ⟨d,r,a,b⟩ h l v

lemma of_test (B : Band) (w₀ w₁ w₂ w₃ : SupportLine) (h : certTest B w₀ w₁ w₂ w₃ = true) :
    RangeWin B.d B.r B.b0 B.b1 B.lo B.hi := by
  simp only [certTest,limitTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hr,hA,hB,ha',hd',hr',hj,hz,hg,hs,hf,hw⟩,⟨⟨t0,t1⟩,t2⟩,t3⟩ := h
  intro a b h l v hc hb0 hb1 hlo hhi
  have ha : a ≤ 10000 := hc.small_box.2.2.1
  have hv : CaseData (B.atBox a b) h l v := hc
  have hxy : B.atBox a b ≤ B.y := ⟨hd,hr,ha.trans hA,hb1.trans hB⟩
  refine ⟨B.y,B.s,B.c,B.g,⟨hxy,hg,(Nat.mul_le_mul_left _ hhi).trans_lt hs,
      width_from _ _ _ _ _ hc.hmin hhi hxy hg hw,?_⟩,rates_of ha hb0 hb1 hc.rd ha' hd' hr' hj hf⟩
  exact profits_interior ha hb0 hb1 hA hB
    (testPrice_ok hj hz t0 hlo hhi hv) (testPrice_ok hj hz t1 hlo hhi hv)
    (testPrice_ok hj hz t2 hlo hhi hv) (testPrice_ok hj hz t3 hlo hhi hv)

lemma narrowB {d r a₀ a₁ b₀ b₁ lo hi : ℕ} (h₀ : a₀ ≤ b₀) (h₁ : b₁ ≤ a₁)
    (h : RangeWin d r a₀ a₁ lo hi) : RangeWin d r b₀ b₁ lo hi := by
  intro a b o l v hc hb₀ hb₁ hlo hhi
  exact h hc (h₀.trans hb₀) (hb₁.trans h₁) hlo hhi

lemma mergeL {d r a b m z k : ℕ} (left : RangeWin d r a b m k)
    (right : RangeWin d r a b (k+1) z) : RangeWin d r a b m z := by
  intro i j h l v hx hl hr hs ht
  by_cases hp : l ≤ k
  · exact left hx hl hr hs hp
  exact right hx hl hr (by omega) ht

lemma mergeB {d r a b m z k : ℕ} (left : RangeWin d r a k m z)
    (right : RangeWin d r (k+1) b m z) : RangeWin d r a b m z := by
  intro i j h l v hx hl hr hs ht
  by_cases hp : j ≤ k
  · exact left hx hl hp hs ht
  exact right hx (by omega) hr hs ht


end
end Koala7034
