import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.TwinJetWitness
import ProximityPrize.SubmissionLower.Structural107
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
inductive WitnessReady14(b u r t g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.WitnessCovered ⟨b,u,r,t,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.WitnessCovered ⟨b,u,r,t,1,0⟩ g i j) (h₂:Aster71.Step14.WitnessCovered ⟨b,u,r,t,2,0⟩ g i j)
 | both (ht:t=1) (hb:b≤13) (h₁:Aster71.Step14.WitnessCovered ⟨b,u,r,t,1,1⟩ g i j) (h₂:Aster71.Step14.WitnessCovered ⟨b,u,r,t,1,2⟩ g i j)
  (h₃:Aster71.Step14.WitnessCovered ⟨b,u,r,t,2,1⟩ g i j)(h₄:Aster71.Step14.WitnessCovered ⟨b,u,r,t,2,2⟩ g i j)

theorem WitnessReady14.get(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (h:WitnessReady14 H.totalDegree (Raw.index H) r t v i j):
  ∃gap parity:ℕ,MidMeans ρ fam E H (data14 H r t gap parity) ∧
   (parity=1→H.totalDegree≤13∧summit H%2=0) ∧
   (parity=2→H.totalDegree≤13∧summit H%2=1) ∧
   (t=2→parity=0) ∧
   Aster71.Step14.WitnessCovered (data14 H r t gap parity) v i j:=by
 have hsplit:∃gap:ℕ,(gap=1∨gap=2)∧ ∀p,MidMeans ρ fam E H (data14 H r t gap p):=by
  by_cases hg:twoSpare14 ρ fam E H
  · exact⟨1,Or.inl rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised,fun _=>hg⟩⟩
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  exact⟨2,Or.inr rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv,fun h=>by cases h⟩⟩
 obtain⟨gap,hg,hm⟩:=hsplit
 cases h with
 | fixed h=>exact⟨0,0,MidMeans.standard hh rfl,by omega,by omega,by omega,h⟩
 | pair h₁ h₂=>
  refine⟨gap,0,hm 0,by omega,by omega,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₁
  exact h₂
 | both ht hb h₁ h₂ h₃ h₄=>
  by_cases he:summit H%2=0
  · refine⟨gap,1,hm 1,fun _=>⟨hb,he⟩,by omega,by omega,?_⟩
    rcases hg with rfl|rfl
    · exact h₁
    exact h₃
  refine⟨gap,2,hm 2,by omega,fun _=>⟨hb,by omega⟩,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₂
  exact h₄

theorem JetTrace.n4Ol(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:WitnessReady14 H.totalDegree (Raw.index H) (Bevel.topPair H) 2 v i j):Widespread ρ fam E H:=by
 obtain⟨gap,p,hm,_,_,hp,hc⟩:=hc.get g hh
 obtain rfl:=hp rfl
 obtain⟨sheet,x,h₁,h₂,hc⟩:=hc _ hl hr
 exact τ.n5Ax g hh hd hgate hu ht rfl (pairHigh14 hu) hs hm hc h₁ h₂

end Aster71.Swell
end
