import ProximityPrize.SubmissionLower.Plain107
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false

noncomputable section
namespace Aster71.Swell
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry
open Layers Census Contact Step14 SlopeTrim
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
def SquareReach(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (a w l k:ℕ)(h:Polynomial Φ):Prop:=
 (∃n,h∈Banner.roof φ l a w n) ∧
  ∀[CharP Φ 2130706433] (d₀:Derivation ℤ E E) (δ:Derivation ℤ Φ Φ),
   Banner.principal φ H→Fractions φ.toRingHom→φ (pderiv 3 H)≠0 →
   Follows φ H d₀ δ→H.totalDegree<2130706433→H.totalDegree*a<2130706433 →
   Guarded E δ h k

def SquareReady(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (A:FrameBounds)(l c:ℕ)(xs:Nodes):Prop:=
 ∃(ω:Coord→ℕ) (m:ℕ) (K₀:ℕ→ℕ),
  (∀x:Shape,ord x≤A.index→Finsupp.weight ω x≤m) ∧
  (∀i≤m,K₀ i≤ idx H*A.index/(6*radius (idx H))) ∧
  (∑i∈range (m+1),increment A (A.residual H) ω (weightedTotalDegree ω H) i *
   march (K₀ i) 0 xs.origin xs.rest≤c) ∧
  ∀i≤m, ∀h:Polynomial Φ,h≠0→h∈roof φ l A ω (i+1) →
   SquareReach φ H A.degree A.index l (K₀ i) h
end Aster71.Swell
end
