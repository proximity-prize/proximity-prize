import ProximityPrize.SubmissionLower.EntryJointClosed
import ProximityPrize.SubmissionLower.MidQuota
import ProximityPrize.SubmissionLower.EntryNarrowTrail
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
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G J D:Form k}{b u n m c p q r t A U l d:ℕ}{f:Family}{T:Finset K}
 {D₀:Polynomial k}{S₀:Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
theorem Leading.find_small(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hc:f.labels.card=264940000000000000)
  (P:ℕ→ℕ→ Prop)(paid:Auto.Page 1930 11914):
  ∃J W:Form k,Leading ρ f E J W 2069∧W.totalDegree≤150∧Raw.index W≤65∧(W∣F∨P W.totalDegree (Raw.index W)) ∧
   ∀G L:Form k,Leading ρ f E G L 2069→ L.totalDegree≤150→Raw.index L≤65→ P L.totalDegree (Raw.index L) →
    (hits f jets L).card≤(hits f jets W).card:=by
 have hs:∃W:Form k,Leading ρ f E F W 2069∧W.totalDegree≤150∧Raw.index W≤65:=by
  by_contra bad
  have hall:∀G:Form k,Leading ρ f E F G 2069→151≤G.totalDegree∨66≤Raw.index G:=by
   intro G hG
   by_contra! h
   exact bad ⟨G,hG,by omega,by omega⟩
  by_cases big:∃G:Form k,Leading ρ f E F G 2069∧151≤G.totalDegree
  · obtain⟨G,hG,hb⟩:=big
    exact hG.gather_of_paid g fit s hc (hall G hG) hall (.inl hb) paid
  · exact a.gather_of_paid g fit s hc (hall H a) hall (.inr fun G hG=>
     Nat.le_of_not_gt fun hb=>big ⟨G,hG,hb⟩) paid
 obtain⟨W,hW,hw,hu⟩:=hs
 let V:=f.labels.powerset.filter fun t=>
  ∃J L:Form k,Leading ρ f E J L 2069∧L.totalDegree≤150∧Raw.index L≤65∧(L∣F∨P L.totalDegree (Raw.index L)) ∧
   hits f jets L=t
 have keep:∀J L:Form k,Leading ρ f E J L 2069→ L.totalDegree≤150 →
   Raw.index L≤65→(L∣F∨P L.totalDegree (Raw.index L))→hits f jets L∈V:=by
  intro J L a₁ h₁ h₂ hp
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun _ hz=>(mem_filter.mp hz).1),J,L,a₁,h₁,h₂,hp,rfl⟩
 obtain⟨t,ht,hmax⟩:=Finset.exists_max_image V Finset.card ⟨_,keep F W hW hw hu (.inl hW.divides)⟩
 obtain⟨J,L,hL,hb,hv,hp,rfl⟩:=(mem_filter.mp ht).2
 exact⟨J,L,hL,hb,hv,hp,fun G K₀ ag hg ug eg=>hmax _ (keep G K₀ ag hg ug (.inr eg))⟩

end Aster71.Contact.Entry
end
