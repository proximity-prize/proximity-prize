import ProximityPrize.SubmissionLower.QuadPoleEarly
import ProximityPrize.SubmissionLower.QuadPoleHead
import ProximityPrize.SubmissionLower.QuadPoleBound
import ProximityPrize.SubmissionLower.QuadFiberCount
import ProximityPrize.SubmissionLower.QuadManyRelation
import ProximityPrize.SubmissionLower.TwinJetFlow
import ProximityPrize.SubmissionLower.QuadRegular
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
variable{Λ:Finset k}{g:k→ Polynomial k}{P₀ Q₀:Plane.QuadTaylor.Form k}
open Plane.QuadTaylor
theorem FamilyFlow.inverse_fixed(hf:FamilyFlow ρ fam D S Λ g P₀ Q₀)
  (hfixed:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (σ:k →+* k)(hσ:∀z:k,σ z^2130706433=z):
  ∀z∈Λ,(g z).map σ=g z:=by
 intro z hz
 obtain⟨y,hy,_,he⟩:=hf.source z hz
 rw[←he]
 ext i
 rw[Polynomial.coeff_map,Polynomial.coeff_map]
 have h₀:((fam.g y).coeff i)^2130706433=(fam.g y).coeff i:=by
  have h:=Koala73.Slices.Orbit.turn_coeff (fam.g y) i
  rw[hfixed y hy] at h
  exact h.symm
 have h₁:(ρ ((fam.g y).coeff i))^2130706433=ρ ((fam.g y).coeff i):=by
  rw[←map_pow,h₀]
 calc
  _=σ ((ρ ((fam.g y).coeff i))^2130706433):=congrArg σ h₁.symm
  _=_:=(map_pow σ _ 2130706433).trans (hσ _)








end Aster71.Swell
end
