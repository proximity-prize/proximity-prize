import ProximityPrize.SubmissionLower.AxisMirrorLedger90
import ProximityPrize.SubmissionLower.AxisC90N43
import ProximityPrize.SubmissionLower.AxisC90N80
import ProximityPrize.SubmissionLower.AxisC90Q99
import ProximityPrize.SubmissionLower.AxisC90S70
import ProximityPrize.SubmissionLower.AxisC90R75
import ProximityPrize.SubmissionLower.AxisC90V57
import ProximityPrize.SubmissionLower.AxisC90S64
import ProximityPrize.SubmissionLower.AxisC90R70
import ProximityPrize.SubmissionLower.AxisC90Q43
import ProximityPrize.SubmissionLower.AxisC90Q64
import ProximityPrize.SubmissionLower.AxisC90Q70
import ProximityPrize.SubmissionLower.AxisC90Q75
import ProximityPrize.SubmissionLower.AxisC90Q80
import ProximityPrize.SubmissionLower.AxisC90Q84
import ProximityPrize.SubmissionLower.AxisC90R39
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
  (g=5 ∧ 48≤t ∧ 43≤n ∧ 900≤e) ∨
  (g=5 ∧ 48≤t ∧ 80≤n ∧ 580≤e) ∨
  (g=5 ∧ 48≤t ∧ 99≤n ∧ 0≤e) ∨
  (g=5 ∧ 50≤t ∧ 70≤n ∧ 840≤e) ∨
  (g=5 ∧ 50≤t ∧ 75≤n ∧ 519≤e) ∨
  (g=5 ∧ 57≤t ∧ 57≤n ∧ 760≤e) ∨
  (g=5 ∧ 57≤t ∧ 64≤n ∧ 520≤e) ∨
  (g=5 ∧ 57≤t ∧ 70≤n ∧ 334≤e) ∨
  (g=4 ∧ 55≤t ∧ 43≤n ∧ 790≤e) ∨
  (g=4 ∧ 55≤t ∧ 64≤n ∧ 465≤e) ∨
  (g=4 ∧ 55≤t ∧ 70≤n ∧ 325≤e) ∨
  (g=4 ∧ 55≤t ∧ 75≤n ∧ 240≤e) ∨
  (g=4 ∧ 55≤t ∧ 80≤n ∧ 125≤e) ∨
  (g=4 ∧ 55≤t ∧ 84≤n ∧ 0≤e) ∨
  (g=6 ∧ 45≤t ∧ 39≤n ∧ 750≤e)

private theorem pay90 {h:ℕ} (lo:2402≤h) (hi:h≤2619) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179536 envelope q)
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

theorem seedAny90 {h:ℕ} (lo:2402≤h) (hi:h≤2619) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179536 envelope q)
    {H:Equation} {G:Pade.Row SeedField} (gp:G.primitive) (N:Native G)
    (wh:NativeWitnessBank.witnessed N parents H)
    (z:Fin 2) (t:ℕ) (route:Region90 G.graphDegree t H.natDegree (axisDegree H z)) :
    seedDegree N.poly < t := by
  rcases route with ⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤43) (by decide) hn he req cover43
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤80) (by decide) hn he req cover80
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤99) (by decide) hn he req coverQ99
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤70) (by decide) hn he req coverS70
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤75) (by decide) hn he req coverR75
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤57) (by decide) hn he req coverV57
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤64) (by decide) hn he req coverS64
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤70) (by decide) hn he req coverR70
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤43) (by decide) hn he req coverQ43
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤64) (by decide) hn he req coverQ64
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤70) (by decide) hn he req coverQ70
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤75) (by decide) hn he req coverQ75
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤80) (by decide) hn he req coverQ80
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤84) (by decide) hn he req coverQ84
  · exact pay90 lo hi Crt word geo pass gp N wh z t gd (by decide)
      (by decide : 34≤39) (by decide) hn he req coverR39

end Research6966.AxisWitness89
end

