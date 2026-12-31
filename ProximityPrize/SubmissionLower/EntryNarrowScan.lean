import ProximityPrize.SubmissionLower.EntryNarrowTape
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {F H G J D : Form k} {b u n m p q r t A U l d : ℕ} {f : Family} {T : Finset K}
  {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
namespace Trail

variable {s v : Cell} {L i l h : ℕ} {ds : List Move}

def consume (s : Cell) (n p q : ℕ) : ℕ → ℕ → List Move → Bool
  | i, _, [] => decide (14 < i)
  | i, l, d::ds =>
    let a := Move.top l d
    Move.works s n p q l i d &&
      (if a < (if i ≤ 5 then 47 else 40) then consume s n p q i (a+1) ds
        else consume s n p q (i+1) ((i+3)/3) ds)

theorem consume.ok (hc : consume s n p q i l ds = true)
    (hi : i ≤ u) (hu : u ≤ 14) (hb : b ≤ if u ≤ 5 then 47 else 40) (h₀ : u ≤ 3*b)
    (hl : i=u → l ≤ b) :
    Accept s n p q b u := by
  induction ds generalizing i l with
  | nil =>
    rw [consume,decide_eq_true_eq] at hc
    omega
  | cons d ds ih =>
    rw [consume,Bool.and_eq_true] at hc
    obtain ⟨hp,hnext⟩ := hc
    by_cases he : i=u ∧ b ≤ Move.top l d
    · obtain ⟨rfl,hh⟩ := he
      exact Move.result hp (hl rfl) hh
    by_cases hh : Move.top l d < (if i ≤ 5 then 47 else 40)
    · rw [if_pos hh] at hnext
      exact ih hnext hi (by omega)
    rw [if_neg hh] at hnext
    have hi' : i+1 ≤ u := by
      by_contra! hx
      have heq : i=u := by omega
      subst i
      omega
    exact ih hnext hi' (by omega)

def Checked (s : Cell) (n p q : ℕ) : Prop :=
  ∀ b u : ℕ, 3 ≤ u → u ≤ 14 → u ≤ 3*b → b ≤ (if u ≤ 5 then 47 else 40) → Accept s n p q b u

theorem checked (ds : List Move) (hc : consume s n p q 3 1 ds=true) :
    Checked s n p q := by
  intro b u hl hu hw hb
  exact consume.ok hc hl hu hb hw (by omega)

end Trail
end Aster71.Contact.Entry
end
