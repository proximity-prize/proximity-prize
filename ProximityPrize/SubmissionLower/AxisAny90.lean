import ProximityPrize.SubmissionLower.AxisMirrorLedger90
import ProximityPrize.SubmissionLower.AxisC90Q64
import ProximityPrize.SubmissionLower.AxisC90R75
import ProximityPrize.SubmissionLower.AxisC90S64
import ProximityPrize.SubmissionLower.AxisC90R39
import ProximityPrize.SubmissionLower.AxisC90V57
import ProximityPrize.SubmissionLower.AxisC90Q43
import ProximityPrize.SubmissionLower.AxisC90S70
import ProximityPrize.SubmissionLower.AxisC90N43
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
  (g=4 ∧ 55≤t ∧ 64≤n ∧ 604≤e) ∨
  (g=5 ∧ 50≤t ∧ 75≤n ∧ 705≤e) ∨
  (g=5 ∧ 57≤t ∧ 64≤n ∧ 613≤e) ∨
  (g=6 ∧ 45≤t ∧ 39≤n ∧ 950≤e) ∨
  (g=5 ∧ 57≤t ∧ 57≤n ∧ 760≤e) ∨
  (g=4 ∧ 57≤t ∧ 43≤n ∧ 790≤e) ∨
  (g=5 ∧ 50≤t ∧ 70≤n ∧ 840≤e) ∨
  (g=5 ∧ 50≤t ∧ 43≤n ∧ 900≤e)

private theorem pay90 {h:ℕ} (lo:2407≤h) (hi:h≤2599) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179526 envelope q)
    {H:Equation} {G:Pade.Row SeedField} (gp:G.primitive) (N:Native G)
    (wh:NativeWitnessBank.witnessed N parents H)
    (z:Fin 2) (t:ℕ) {c need n e:ℕ}
    (gd:G.graphDegree=c) (cp:0<c) (nf:34≤n) (nc:2*c≤n)
    (de:n≤H.natDegree) (az:e≤axisDegree H z) (lt:need≤t)
    (menu:∀x y:ℕ, need≤x+y→Covered c n e x y) : seedDegree N.poly < t := by
  by_contra ht
  have large:need≤axis N.poly 0+axis N.poly 1:=
    lt.trans ((Nat.le_of_not_gt ht).trans (Axis88.seedDegree_le_axis_sum N.poly))
  fin_cases z
  · exact Mirror.spend lo hi Crt word geo pass gp wh de az gd cp nf nc (menu _ _ (by omega))
  · exact spend lo hi Crt word geo pass gp wh de az gd cp nf nc (menu _ _ large)

theorem seedAny90 {h:ℕ} (lo:2407≤h) (hi:h≤2599) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179526 envelope q)
    {H:Equation} {G:Pade.Row SeedField} (gp:G.primitive) (N:Native G)
    (wh:NativeWitnessBank.witnessed N parents H)
    (z:Fin 2) (t:ℕ) (route:Region90 G.graphDegree t H.natDegree (axisDegree H z)) :
    seedDegree N.poly < t := by
  rcases route with ⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤64) (by decide) hn he req coverQ64
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤75) (by decide) hn he req coverR75
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤64) (by decide) hn he req coverS64
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤39) (by decide) hn he req coverR39
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤57) (by decide) hn he req coverV57
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤43) (by decide) hn he req coverQ43
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤70) (by decide) hn he req coverS70
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤43) (by decide) hn he req cover43

end Research6966.AxisWitness89
end
