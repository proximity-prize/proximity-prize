import ProximityPrize.SubmissionLower.WideCore7117
import ProximityPrize.SubmissionLower.PeakJourney7114
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
variable {x : Quote} {e : Entry} {z : ℚ} {g G : ℕ}
structure WideJourney (m : Program) (k : ℕ) (P : ℕ → Prop) (e : Entry) (z : ℚ) : Prop where
  split : ∀ a, 3 < k → k < 9 → P a → (m.sheet.book a).l ≠ 0 →
    P (m.sheet.book a).l ∨ P (m.sheet.book a).r
  cap : ∀ p : Part, p.Holds m.sheet k P e → 9 ≤ k → e.G ≤ value ((m.sheet.window p).cap k)
  active : ∀ p : Part, p.Holds m.sheet k P e → m.vacant p k = false
  prices : ∀ (p : Part) (v y : ℕ), p.Holds m.sheet k P e →
    m.sheet.legal p k v y = true → Applies (m.wideBid p k v y) e z

variable {m : Program} {k i n : ℕ} {s : Script} {P : ℕ → Prop} {p : Part}

theorem WideJourney.high (h : WideJourney m k P e z) (hp : p.Holds m.sheet k P e) (hk : 9 ≤ k) :
    e.G ≤ value (m.sheet.top p k) := by
  unfold Sheet.top
  rcases le_total p.hi ((m.sheet.window p).cap k) with hl|hr
  · rw [min_eq_left hl]; exact hp.far hk
  rw [min_eq_right hr]; exact h.cap p hp hk

theorem WideJourney.branch {t : ℕ} (h : WideJourney m k P e z) (hp : p.Holds m.sheet k P e)
    (ok : t=1 ∨ 9 ≤ k ∨ 3 < k ∧ (m.sheet.book p.tag).l ≠ 0) :
    (m.sheet.child p k t false).Holds m.sheet k P e ∨ (m.sheet.child p k t true).Holds m.sheet k P e := by
  have ha := hp.order
  have hb := hp.stop
  have h₀ : p.i ≤ (p.i+p.j)/2 := by omega
  have h₁ : (p.i+p.j)/2 ≤ p.j := by omega
  by_cases ht : t = 1
  · subst t
    rcases le_total e.t (value (m.sheet.tick ((p.i+p.j)/2))) with hl|hr
    · exact Or.inl ⟨h₀,h₁.trans hb,hp.before,hl,hp.path,hp.near,hp.far⟩
    exact Or.inr ⟨h₁,hp.stop,hr,hp.after,hp.path,hp.near,hp.far⟩
  by_cases hk : k < 9
  · have hx : 3 < k ∧ (m.sheet.book p.tag).l ≠ 0 :=
      (ok.resolve_left ht).resolve_left (not_le.mpr hk)
    simp only [Sheet.child,if_neg ht,if_pos hk,Bool.true_eq_false,if_true,if_false]
    rcases h.split p.tag hx.1 hk hp.path hx.2 with hl|hr
    · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hl,hp.near,hp.far⟩
    exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hr,hp.near,hp.far⟩
  simp only [Sheet.child,if_neg ht,if_neg hk,Bool.true_eq_false,if_true,if_false]
  rcases le_total e.G (value ((p.lo+m.sheet.top p k)/2)) with hl|hr
  · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,hp.near,fun _ => hl⟩
  exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,fun _ => hr,h.high hp⟩

theorem WideJourney.sound (h : WideJourney m s.kind P e z) (hp : p.Holds m.sheet s.kind P e)
    (hc : m.wideRun s n p i = true) : Award m e z := by
  induction n generalizing p i with
  | zero => simp [Program.wideRun] at hc
  | succ n ih =>
    rw [Program.wideRun] at hc
    split at hc
    · simp only [Program.wideLeaf,h.active p hp,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hc
      exact ⟨_,h.prices p _ _ hp hc.1,hc.2⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases h.branch hp hc.1.1 with hl|hr
    · exact ih hl hc.1.2
    exact ih hr hc.2

theorem WideChecked.mem {l : List Script} (h : WideChecked m l)
    (hs : s ∈ l) : (m.forKind s.kind).wideFits s = true := by
  induction h with
  | nil => simp at hs
  | step a _ ih =>
    rcases List.mem_cons.mp hs with h|h
    · subst s; exact a
    exact ih h

def WideClassified (c : Concert) (e : Entry) (z : ℚ) : Prop :=
  Applies (c.core.free c.stop) e z ∨
  ∃ s ∈ c.scripts, ∃ P : ℕ → Prop, WideJourney (c.core.forKind s.kind) s.kind P e z ∧
    ((c.core.forKind s.kind).sheet.beginAt s).Holds (c.core.forKind s.kind).sheet s.kind P e

theorem WideCertified.award {c : Concert} (h : WideCertified c) (he : WideClassified c e z) :
    Award c.core e z := by
  rcases he with u|⟨s,hs,P,hp,hq⟩
  · exact ⟨_,u,h.free⟩
  exact hp.sound hq (h.rows.mem hs)
end Iris71.Certificate.Corridor.Auction.Peak
