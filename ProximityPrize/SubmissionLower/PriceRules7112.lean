import ProximityPrize.SubmissionLower.PriceKernel7114
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual
variable {n d a b : ℕ} {x y : ℚ} {e : Dual.Entry}

/-- An upper bound for a coordinate and its lower price per point give an
    inverse population estimate. A zero denominator simply gives no estimate. -/
theorem portion_bound (hx : 0 ≤ x) (h : value n * x ≤ y) (h' : y ≤ value d) :
    value (portion n d) * x ≤ 1 := by
  by_cases hd : d = 0
  · simp [hd,portion,value,rat]
  have hd' : 0 < value d := val_pos (Nat.pos_of_ne_zero hd)
  have he : value (portion n d) * value d ≤ value n := by
    have hi := (Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (n*100000000) d)
    unfold value rat portion
    push_cast at hi ⊢
    linarith only [hi]
  apply le_of_mul_le_mul_right _ hd'
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he hx).trans (h.trans h')

theorem more_portion (h : value a * x ≤ 1) (k : value b * x ≤ 1) :
    value (max a b) * x ≤ 1 := by
  rcases le_total a b with hab|hba
  · rw [max_eq_right hab]; exact k
  rw [max_eq_left hba]; exact h

namespace Price
structure Covers (p : Price) (e : Dual.Entry) : Prop where
  nonneg : 0 ≤ e.N
  late : e.t ≤ value p.time
  child : value p.q * e.N ≤ e.Q
  base : value p.g * e.N ≤ e.g
  left : value p.h * e.N ≤ e.h
  direct : value p.direct * e.N ≤ e.H
  reverse : value p.other * e.N ≤ e.J
  jet : value p.jet ≤ e.g
  height : value p.front ≤ e.h
  fee : e.N ≤ value p.fee
  first : value p.g * e.N ≤ value p.first
  second : value p.h * e.N ≤ value p.second

variable {p : Price} {hi : ℕ}

theorem Covers.applies (z : p.Covers e) (he : e.Q ≤ rat 200 hi) : (p.quote hi).Applies e := by
  refine ⟨z.nonneg,z.late,z.child,?_,?_,?_⟩
  · rintro (_|_|_|i)
    · exact z.base
    · exact z.left
    · exact z.direct
    · exact z.reverse
  · rintro (_|_|_|i)
    · exact z.jet
    · exact z.height
    · change value 0 ≤ e.H; rw [show value 0 = 0 by norm_num [value,rat]];exact (mul_nonneg (val_nn _) z.nonneg).trans z.direct
    · change value 0 ≤ e.J; rw [show value 0 = 0 by norm_num [value,rat]];exact (mul_nonneg (val_nn _) z.nonneg).trans z.reverse
  · have hs : value 100000000*e.N ≤ e.N := by norm_num [value,rat]
    have hq : e.Q ≤ value (hi*500000) := he.trans_eq (by unfold value rat;push_cast;ring)
    exact more_portion (more_portion (portion_bound z.nonneg hs z.fee)
     (portion_bound z.nonneg z.child hq)) (more_portion
      (portion_bound z.nonneg le_rfl z.first) (portion_bound z.nonneg le_rfl z.second))

end Price
end Iris71.Certificate.Corridor.Auction
end
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

end Iris71.Certificate.Corridor.Auction
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 800000
set_option maxRecDepth 25000

variable {m : Sheet} {s : Script} {p : Part} {n i k : ℕ} {e : Entry} {P : ℕ → Prop}

structure Part.Holds (p : Part) (m : Sheet) (k : ℕ) (P : ℕ → Prop) (e : Entry) : Prop where
  order : p.i ≤ p.j
  stop : p.j ≤ m.n
  before : value (m.tick p.i) ≤ e.t
  after : e.t ≤ value (m.tick p.j)
  path : P p.tag
  near : 9 ≤ k → value p.lo ≤ e.G
  far : 9 ≤ k → e.G ≤ value p.hi

structure RouteData (m : Sheet) (k : ℕ) (P : ℕ → Prop) (e : Entry) : Prop where
  split : ∀ a, 3 < k → k < 9 → P a → (m.book a).l ≠ 0 →
    P (m.book a).l ∨ P (m.book a).r
  cap : ∀ p : Part, p.Holds m k P e → 9 ≤ k → e.G ≤ value ((m.window p).cap k)
  axis : ∀ p : Part, p.Holds m k P e → 3 < k → k < 9 →
    (m.book p.tag).possible (m.window p) = true
  prices : ∀ (p : Part) (v y : ℕ), p.Holds m k P e →
    m.legal p k v y = true → (m.ticket p k v y).Covers e

theorem RouteData.high (h : RouteData m k P e) (hp : p.Holds m k P e) (hk : 9 ≤ k) :
    e.G ≤ value (m.top p k) := by
  unfold Sheet.top
  rcases le_total p.hi ((m.window p).cap k) with hl|hr
  · rw [min_eq_left hl]; exact hp.far hk
  rw [min_eq_right hr]; exact h.cap p hp hk

theorem RouteData.occupied (h : RouteData m k P e) (hp : p.Holds m k P e) :
    m.vacant p k = false := by
  unfold Sheet.vacant
  split_ifs with h₁ h₂
  · rfl
  · simp only [h.axis p hp (by omega) h₂,Bool.not_true]
  have he := val_le.mp ((hp.near (by omega)).trans (h.high hp (by omega)))
  exact decide_eq_false (Nat.not_lt.mpr he)

theorem RouteData.branch {t : ℕ} (h : RouteData m k P e) (hp : p.Holds m k P e)
    (ok : t=1 ∨ 9 ≤ k ∨ 3 < k ∧ (m.book p.tag).l ≠ 0) :
    (m.child p k t false).Holds m k P e ∨ (m.child p k t true).Holds m k P e := by
  have ha := hp.order
  have hb := hp.stop
  have h₀ : p.i ≤ (p.i+p.j)/2 := by omega
  have h₁ : (p.i+p.j)/2 ≤ p.j := by omega
  by_cases ht : t = 1
  · subst t
    rcases le_total e.t (value (m.tick ((p.i+p.j)/2))) with hl|hr
    · exact Or.inl ⟨h₀,h₁.trans hb,hp.before,hl,hp.path,hp.near,hp.far⟩
    exact Or.inr ⟨h₁,hp.stop,hr,hp.after,hp.path,hp.near,hp.far⟩
  by_cases hk : k < 9
  · have hx : 3 < k ∧ (m.book p.tag).l ≠ 0 :=
      (ok.resolve_left ht).resolve_left (not_le.mpr hk)
    simp only [Sheet.child,if_neg ht,if_pos hk,Bool.true_eq_false,if_true,if_false]
    rcases h.split p.tag hx.1 hk hp.path hx.2 with hl|hr
    · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hl,hp.near,hp.far⟩
    exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hr,hp.near,hp.far⟩
  simp only [Sheet.child,if_neg ht,if_neg hk,Bool.true_eq_false,if_true,if_false]
  rcases le_total e.G (value ((p.lo+m.top p k)/2)) with hl|hr
  · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,hp.near,fun _ => hl⟩
  exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,fun _ => hr,h.high hp⟩

def Covered (m : Sheet) (e : Entry) := ∃ a : Price, a.Covers e ∧ m.earned a = true

theorem Script.sound (h : RouteData m s.kind P e) (hp : p.Holds m s.kind P e)
    (hc : s.check m n p i = true) : Covered m e := by
  induction n generalizing p i with
  | zero => simp [check] at hc
  | succ n ih =>
    rw [check] at hc
    split at hc
    · simp only [Sheet.leaf,h.occupied hp,Bool.false_or,Bool.and_eq_true] at hc
      exact ⟨_,h.prices p _ _ hp hc.1,hc.2⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases h.branch hp hc.1.1 with hl|hr
    · exact ih hl hc.1.2
    exact ih hr hc.2

end Iris71.Certificate.Corridor.Auction
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
theorem Passed.mem {m : Sheet} {s : Script} {l : List Script} (h : Passed m l)
    (hs : s ∈ l) : s.fits m = true := by
  induction h with
  | nil => simp at hs
  | step a _ ih =>
    rcases List.mem_cons.mp hs with h|h
    · subst s; exact a
    exact ih h

def QuotePanel.Classified (p : QuotePanel) (e : Entry) : Prop :=
  p.free.Covers e ∨ ∃ s ∈ p.scripts, ∃ P : ℕ → Prop, RouteData p.sheet s.kind P e ∧
    (p.sheet.beginAt s).Holds p.sheet s.kind P e

theorem Verified.covered {p : QuotePanel} {e : Entry} (h : Verified p) (he : p.Classified e) :
    Covered p.sheet e := by
  rcases he with u|⟨s,hs,P,hp,hq⟩
  · exact ⟨p.free,u,h.free⟩
  exact Script.sound hp hq (h.rows.mem hs)
end Iris71.Certificate.Corridor.Auction
