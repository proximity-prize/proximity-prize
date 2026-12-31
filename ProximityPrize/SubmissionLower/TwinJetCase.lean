import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.TwinJetAffected
import ProximityPrize.SubmissionLower.TwinJetQuad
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
def Widespread(ρ:K →+* k)(fam:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](H:Form k):Prop:=
 ∀(L:Type) [Field L] [Algebra E L] (φ:MvPolynomial Coord E →ₐ[E] L),
  Banner.principal φ (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) →
  Fractions φ.toRingHom →

  ∃(table:MidConcrete k fam (fieldJet E ρ fam)) (h:Polynomial L) (a w l n c:ℕ),
   h≠0∧h∈Banner.roof φ l a w (n+1)∧w≤a∧a≤l∧l<18000000 ∧
   H.totalDegree*a<2130706433∧n≤w∧Banner.width (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)*n<12*(c+1)∧l/180≤c∧a≤38*(l/180+1)∧(H.totalDegree=18→a≤37*(l/180+1))∧w≤15*(l/180+1) ∧
   BadLedger φ table.d (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) (fieldJet E ρ fam) (Raw.hits fam (fieldJet E ρ fam) H)
    (fun z=>lifted E (ρ z)) h c

open Gauge Pool

theorem BadLedger.fail{d₀:Derivation ℤ E E}{P:MvPolynomial Coord E}{I₀:Finset K}
  {j₀:K→ Coord→E}{ζ:K→E}{a:ℕ}
  (hb:BadLedger φ d₀ P j₀ I₀ ζ y a):
  ∃η:Derivation ℤ Φ Φ,Follows φ P d₀ η∧ ¬ Guarded E η y a:=by
 obtain⟨η,μ,v,B,hη,_,hm,_,hbad⟩:=hb
 obtain⟨z,hz⟩:=Finset.card_pos.mp (Nat.lt_trans (by decide) hm)
 obtain⟨f,hf,h₁,h₂,h₃,_⟩:=(hbad z hz).2
 exact⟨η,hη,fun H=>h₃ (H f hf h₁ h₂)⟩

theorem Widespread.singlyRuled(hw:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H):
  SinglyRuled ρ fam E H:=by
 intro L hL hAL φ hφ hf
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 obtain⟨table,h,a,w,l,n,c,h₀,hr,_,_,_,ha,_,hu,_,_,_,_,hb⟩:=hw L φ hφ hf
 obtain⟨η,hη,hbad⟩:=hb.fail
 refine⟨table,η,hη,fun hm=>hbad ?_⟩
 have hsep:φ (pderiv 3 (toE H))≠0:=fun he=>
  partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hsmall:(toE H).totalDegree<2130706433:=
  hh.full.degree.le.trans_lt (hh.full.small.trans_lt (by decide))
 rw[←hh.full.degree] at ha
 exact Plane.guarded hφ hf hsep hη hsmall ha hm hu h₀ hr

end Aster71.Swell
end
