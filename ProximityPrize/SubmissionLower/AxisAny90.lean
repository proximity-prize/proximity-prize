import ProximityPrize.SubmissionLower.AxisMirrorLedger90
import ProximityPrize.SubmissionLower.AxisC90E62A
import ProximityPrize.SubmissionLower.AxisC90E62B
import ProximityPrize.SubmissionLower.AxisC90F64A
import ProximityPrize.SubmissionLower.AxisC90F64B
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (seedDegree)
open Ray90

def Region90 (g t n e:ℕ) : Prop :=
  (g=5 ∧ 72≤t ∧ 62≤n ∧ 543≤e) ∨
  (g=5 ∧ 69≤t ∧ 62≤n ∧ 600≤e) ∨
  (g=6 ∧ 70≤t ∧ 64≤n ∧ 400≤e) ∨
  (g=6 ∧ 63≤t ∧ 64≤n ∧ 466≤e)

private theorem pay90 {h:ℕ} (lo:2394≤h) (hi:h≤2619) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179516 envelope q)
    {H:Equation} {G:Pade.Row SeedField} (gp:G.primitive) (N:Native G)
    (wh:NativeWitnessBank.witnessed N parents H)
    (z:Fin 2) (t:ℕ) {c need n e:ℕ}
    (gd:G.graphDegree=c) (cp:0<c) (nf:24≤n) (nc:2*c≤n)
    (de:n≤H.natDegree) (az:e≤axisDegree H z) (lt:need≤t)
    (menu:∀x y:ℕ, need≤x+y→Covered c n e x y) : seedDegree N.poly < t := by
  by_contra ht
  have large:need≤axis N.poly 0+axis N.poly 1:=
    lt.trans ((Nat.le_of_not_gt ht).trans (Axis88.seedDegree_le_axis_sum N.poly))
  fin_cases z
  · exact Mirror.spend lo hi Crt word geo pass gp wh de az gd cp nf nc (menu _ _ (by omega))
  · exact spend lo hi Crt word geo pass gp wh de az gd cp nf nc (menu _ _ large)

theorem seedAny90 {h:ℕ} (lo:2394≤h) (hi:h≤2619) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179516 envelope q)
    {H:Equation} {G:Pade.Row SeedField} (gp:G.primitive) (N:Native G)
    (wh:NativeWitnessBank.witnessed N parents H)
    (z:Fin 2) (t:ℕ) (route:Region90 G.graphDegree t H.natDegree (axisDegree H z)) :
    seedDegree N.poly < t := by
  rcases route with ⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 24≤62) (by decide) hn he req coverE62A
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 24≤62) (by decide) hn he req coverE62B
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 24≤64) (by decide) hn he req coverF64A
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 24≤64) (by decide) hn he req coverF64B

end Research6966.AxisWitness89
end
