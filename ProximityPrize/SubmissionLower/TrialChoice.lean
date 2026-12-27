import ProximityPrize.SubmissionLower.Arc033
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
section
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




def priority (b u : ℕ) := 211*u+b

def ShortPick (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  (∀ G,Atom R G → (index G ≤ 12 ∧ G.totalDegree ≤ broad.limit (index G)) → priority H.totalDegree (index H) < priority G.totalDegree (index G) →
    (hits f y G).card ≤ primary.price (index G)) ∧
  (∀ G,Atom R G → G.totalDegree = H.totalDegree → index G = index H →
    (hits f y G).card ≤ (hits f y H).card)

end Aster71.Raw
end
end
