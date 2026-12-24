import ProximityPrize.SubmissionLower.FractionBridge7063

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns.Tight
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
open Fast Range Rise
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.StaticDiff (b7000 Cstat)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open K1 (K)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7054.Layer

variable {D w q k s b r a τ x M u : ℕ}
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}
variable {lo hi x₀ x₁ h₀ h₁ f N A B S : ℕ} {ρ σ : ℤ}
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K}
  {P : P1.FamilyAt 178798 M₀ Γ} {π : Grid}


open Koala7000.StaticSurface (exactCap4)
variable {ss tt : ℕ}
variable {d₁ d₂ : Seed} {s₂ : Strip} {r₁ r₂ : ℕ} {A₀ B₀ : Finset K} {g₀ : Poly4}
variable {d fseed : Seed} {L : Cap4} {loss : ℤ}


/-- A window records its consequence on every primary hold and visible subfamily. -/
def windowRank (d : Seed) (lo hi ss tt r n : ℕ) : Prop :=
  ∀ {u δ} {M : P1.ModelAt 35619 u δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M Γ}
    {B : Finset K} {q : Poly4},
    IsolatedJet22JSpec7014 → Interval M lo hi → FracPrice lo ss tt → B ⊆ Γ →
    Hold M P d.grid.D d.grid.w d.a r q → (∀ γ ∈ B, clear M P q γ) → (B.card:ℚ) ≤ n

lemma windowRank_of_semantic (h : windowSemantic d lo hi ss tt r n) :
    windowRank d lo hi ss tt r n := by
  intro _ _ _ _ _ _ _ rule hm hp hB hq hg
  exact windowSemantic_limit h rule hm hp hB hq hg

lemma windowRank_due (h : windowRank d lo hi ss tt r n) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hprice : FracPrice lo ss tt) (hx : d.grid.w ≤ d.grid.D) (hu : (finish d).run = true)
    (hb : n + 542000 * (finish d).size + z ≤ N)
    (hn : N < Γ.card) :
    forcedAt M₀ P d hi r z := by
  have he := Box.estimate hu
  have ht := Box.room hu
  rw [Rise.shape hx] at he ht
  apply force_limit hm.rangeOK ht (ceiling_peak hm.top) (constant_le hm.rangeOK) hn
  intro B hB q hq hg
  have hd := h rule hm hprice hB hq hg
  have hy : (n:ℚ) + 542000 * ((finish d).size:ℚ) + z ≤ N := by exact_mod_cast hb
  linarith only [hd,he,hy]


def doorsRank (d : Seed) (lo hi ss tt : ℕ) : List Stop → Prop
 | [] => True
 | t::ts => windowRank d lo hi ss tt t.v t.n ∧ doorsRank d lo hi ss tt ts

lemma doorsRank_sound {ts : List Stop} (h : doorsRank d lo hi ss tt ts) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hprice : FracPrice lo ss tt) (hx : d.grid.w ≤ d.grid.D) (hu : (finish d).run = true)
    (hb : ts.all (costOK d N) = true) (hn : N < Γ.card) :
    secured M₀ P d hi ts := by
  intro t ht
  have hw : windowRank d lo hi ss tt t.v t.n := by
    clear hb
    induction ts with
    | nil => simp at ht
    | cons a ts ih =>
      rcases List.mem_cons.mp ht with h'|h'
      · subst t;exact h.1
      exact ih h.2 h'
  exact windowRank_due hw rule hm hprice hx hu (of_decide_eq_true (List.all_eq_true.mp hb _ ht)) hn

end
end Koala7054.Columns.Tight
