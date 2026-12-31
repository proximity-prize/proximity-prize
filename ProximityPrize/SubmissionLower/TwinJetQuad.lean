import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.TwinJetBand
import ProximityPrize.SubmissionLower.TwinJetGuard
import ProximityPrize.SubmissionLower.UpperSinglePlain
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.Quad107
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
open Bevel.Tilt Bevel.Tilt.Four
open Deck
def SinglyRuled(ρ:K →+* k)(fam:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](H:Form k):Prop:=
 ∀(L:Type) [Field L] [Algebra E L] (φ:MvPolynomial Coord E →ₐ[E] L),
  Banner.principal φ (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) →
  Fractions φ.toRingHom →
  ∃(table:MidConcrete k fam (fieldJet E ρ fam)) (η:Derivation ℤ L L),
   Follows φ (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) table.d η ∧
   ¬ Plane.Multiplicity φ η 2

end Aster71.Swell
end
