import ProximityPrize.SubmissionLower.BookShellStep7065
import ProximityPrize.SubmissionLower.BookShellLedger7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset Module
open scoped Classical BigOperators
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7000.StaticDiff (b7000)
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount Motion Roof

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {A W r R : ℕ} {U : Submodule L Source2}
  {T G B : ℚ} {b c f : Parcel} {I J H : ℕ → ℚ}

def estimate (R : ℕ) (a d g : ℕ → ℚ) (s : Window) :=
  due (1000+R) (beginAt s) (a s.t) + due (1000+R) (middleAt s) (d s.t) +
    due 0 (coreAt s) (g s.t)

lemma ordinary (R : ℕ) (a d g : ℕ → ℚ) (s : Window) :
    1000*(a s.t+d s.t+g s.t) ≤ estimate R a d g s := by
  unfold estimate due
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)

lemma fallback (R : ℕ) (a d g : ℕ → ℚ) (s : Window) :
    (1000+(R:ℚ))*(a s.t+d s.t) ≤ estimate R a d g s := by
  unfold estimate due beginAt middleAt coreAt
  refine le_trans ?_ (add_le_add (add_le_add (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _))
  push_cast
  exact le_of_eq (by ring)

/-- The full rank estimate uses both shells and the core. When the core lacks a
    bounded-weight witness, the projection bound pays the two shells alone. -/
theorem step_bill (h : Limit M F b.D b.w A W T G B U)
    (he : W < p7000) (hd : 1000*W ≤ R*(p7000-W))
    (hb : Priced M F A W b I) (hc : Priced M F A W c J) (hf : Priced M F A W f H)
    (hbc : Encloses b c) (hcf : Encloses c f) (hl : f.l = 0)
    (s : Window) (r : ℕ) (hr : s.t ≤ r) :
    1000*Layer.rank M U b.D b.w A W r ≤
      1000*Layer.rank M U b.D b.w A W (r+1) +
        ((A:ℚ)+1)*estimate R (b.cost I) (c.cost J) (f.cost H) s := by
  have hA : (0:ℚ) ≤ (A:ℚ)+1 := by positivity
  have hR : (0:ℚ) ≤ 1000+(R:ℚ) := by positivity
  have hs := mul_le_mul_of_nonneg_left (ordinary R (b.cost I) (c.cost J) (f.cost H) s) hA
  have ht := mul_le_mul_of_nonneg_left (fallback R (b.cost I) (c.cost J) (f.cost H) s) hA
  by_cases hne : shelf M U b.D b.w A W r = ⊥
  · have hn := mul_nonneg hA (add_nonneg (add_nonneg (hb.cost_nn s.t) (hc.cost_nn s.t))
      (hf.cost_nn s.t))
    rw [rank_zero hne]
    have hx : 0 ≤ Layer.rank M U b.D b.w A W (r+1) := by unfold Layer.rank; positivity
    linarith only [hs,hn,hx]
  have hrW : r < W := by
    by_contra! hg
    exact hne (pool_gone (by have : b7000 = 131071 := rfl; omega) hg)
  obtain ⟨hw,x,hx,hx',hmiss⟩ := step h hrW he hd hne
  have h₁ := shell_bound hb hc hbc hr hrW hw
  rw [hx]
  by_cases hwc : witness M F c.D c.w A r
  · have h₂ := shell_bound hc hf hcf hr hrW hwc
    by_cases hwf : witness M F f.D f.w A r
    · have h₃ := core_bound hf hl hr hrW hwf
      linarith only [hx',h₁,h₂,h₃,hs]
    · have h₃ := hmiss f (hcf.degree.trans hbc.degree) (hcf.width.trans hbc.width) hwf
      linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hR,mul_le_mul_of_nonneg_left h₂ hR,ht]
  · have h₂ := hmiss c hbc.degree hbc.width hwc
    have h₃ := mul_nonneg hR (mul_nonneg hA (hc.cost_nn s.t))
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hR,h₃,ht]

def coversTime : ℕ → List Window → Bool
  | r, [] => decide (p7000 ≤ r)
  | r, s::ss => decide (s.t = r) && coversTime (s.t+s.d) ss

lemma sum_windows {a : ℚ} {u i j k : ℕ → ℚ} {ss : List Window}
    (endAt : ∀ r, p7000 ≤ r → u r = 0)
    (inc : ∀ (s : Window) (r : ℕ), s.t ≤ r → u r ≤ u (r+1) + a * estimate R i j k s)
    (hs : coversTime r ss = true) :
    u r ≤ a * (ledger (1000+R) beginAt i ss + ledger (1000+R) middleAt j ss +
      ledger 0 coreAt k ss) := by
  induction ss generalizing r with
  | nil =>
    have h : p7000 ≤ r := of_decide_eq_true hs
    simp [endAt r h,ledger]
  | cons s ss ih =>
    simp only [coversTime,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨rfl,hs⟩ := hs
    have hblock (n : ℕ) : u s.t ≤ u (s.t+n) + a*((n:ℚ)*estimate R i j k s) := by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [←Nat.add_assoc s.t n 1,Nat.cast_succ]
        linarith only [hn,inc s (s.t+n) (Nat.le_add_right ..)]
    have hu := hblock s.d
    unfold estimate at hu
    rw [ledger,ledger,ledger]
    linarith only [hu,ih hs]

end
end Koala7054.Layer.Persistent.Shell
