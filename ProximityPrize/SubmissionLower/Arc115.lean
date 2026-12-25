import ProximityPrize.SubmissionLower.Arc064
set_option Elab.async true
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests

def priority (b u : ℕ) := 207*u+b

end Aster71.Raw
end
end

section
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def goodLast (V : Trial) := V.Checked ∧ limits V (fun e v => decide (graphI e v (V.price v) true)) = true
def secondI (W V : Trial) (b u n floor e v : ℕ) :=
  let burden := n+197+V.price (84-u-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     burden < target ∧
     (graphI e v m true ∨ (v≤4 ∧ e≤26 ∧ due v ≤ m) ∨
       (priority b u < priority e v ∧ primary.price v ≤ m) ∨
       (e=b ∧ v=u ∧ n≤m) ∨
       (b=2 ∧ u=6 ∧ e=10 ∧ v=5 ∧ floor=74500000000000000 ∧ 90600000000000000≤m))))

def passesI (W : Trial) (next : ℕ → ℕ → Trial) (b u n floor : ℕ) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+197+W.price (84-u) < target) &&
    limits W (fun e v => secondI W (next e v) b u n floor e v)
end Aster71.Tests
end
end
