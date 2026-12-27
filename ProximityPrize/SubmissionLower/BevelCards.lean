import ProximityPrize.SubmissionLower.BevelRetries
-- EarlyRoute
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.Arc181
import ProximityPrize.SubmissionLower.Arc053
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Aster71.Tests
open Layers Raw Census Finset Biv
theorem stopped {W : Trial} {b t : ℕ}
    (hl : limits W (fun e i => decide (graphI e i (W.price i) true)) = true)
    (h : possible W b t) : GraphStop b t (W.price t) true :=
  graph_sound (of_decide_eq_true (limits_sound hl h))

end Aster71.Tests
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]


namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
theorem improve (src : Inlet ρ fam R E)
    (h : First fam jets R H) (hlo : 5 ≤ Raw.index H) (hg : garden H.totalDegree (Raw.index H)) :
    Rich fam jets R H (boostPrice H.totalDegree (Raw.index H)) := by
  obtain ⟨q⟩ := src.table
  have he := test_ready hg hlo
  unfold boostI at he
  rcases of_decide_eq_true he with he|⟨h₁,h₂,h₃,h₄⟩
  · rw [he]
    exact h.toRich
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := h.toRich.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 229) _) h₄)
  obtain ⟨checked,halt⟩ := test_ok H.totalDegree (Raw.index H)
  obtain ⟨hg',hk⟩ := hG.focus q src.seed checked hd
  exact hg'.reject q src.seed (stopped halt (hg'.possible src.seed hk))

end Inlet
end Aster71.Contact
end
end
