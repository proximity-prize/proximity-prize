import Mathlib.Tactic.Linarith

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6).
-/

set_option autoImplicit false
namespace Koala6992

def Top94 (n b u : ℕ) : Prop :=
  (n≤8 → u≤8) ∧ (b*u≤n ∨ (4≤n ∧ b≤1 ∧ u≤6) ∨ (8≤n ∧ b≤2 ∧ u≤6) ∨
    (9≤n ∧ b≤1 ∧ u≤10) ∨ (9≤n ∧ b≤2 ∧ u≤8) ∨ (9≤n ∧ b≤3 ∧ u≤6))

theorem Top94.le {n b u b' u':ℕ} (h:Top94 n b u) (hb:b'≤b) (hu:u'≤u):Top94 n b' u':=by
  unfold Top94 at *
  have:=Nat.mul_le_mul hb hu
  omega

theorem Top94.small {n b u:ℕ} (h:Top94 n b u) (pos:0<b) (tiny:n≤6):u≤6:=by
  unfold Top94 at *
  have:=Nat.le_mul_of_pos_left u pos
  omega

theorem Top94.cost {n b u:ℕ} (h:Top94 n b u) (lim:n≤9):
    b*u≤18 ∧ (n≤8 → b*u≤12 ∧ (6<u → b*u≤10)) ∧ (6<u → b*u≤16) := by
  rcases h.2 with hp|⟨_,hb,hu⟩|⟨_,hb,hu⟩|⟨_,hb,hu⟩|⟨_,hb,hu⟩|⟨_,hb,hu⟩
  · omega
  all_goals have:=Nat.mul_le_mul hb hu;omega

theorem Top94.over {n b u:ℕ} (h:Top94 n b u) (over:n<b*u):
    b≤4 ∧ b*u<2*n+1 ∧ (5≤u ∨ (8≤n ∧ 4≤u)) := by
  rcases h.2 with hp|⟨ln,hb,hu⟩|⟨ln,hb,hu⟩|⟨ln,hb,hu⟩|⟨ln,hb,hu⟩|⟨ln,hb,hu⟩
  · omega
  all_goals have:=Nat.mul_le_mul_right u hb;omega

end Koala6992
