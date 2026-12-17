import ProximityPrize.SubmissionLower.AxisRayZ5N109E828T44
import ProximityPrize.SubmissionLower.AxisRayZ5N57E1439T46
import ProximityPrize.SubmissionLower.AxisRayZ2N34E403T84
import ProximityPrize.SubmissionLower.AxisRayZ3N42E1042T61
import ProximityPrize.SubmissionLower.AxisRayZ6N45E1067T42
import ProximityPrize.SubmissionLower.AxisRayZ3N28E1888T57
import ProximityPrize.SubmissionLower.AxisRayZ4N45E1325T52
import ProximityPrize.SubmissionLower.AxisRayZ5N44E1264T51
import ProximityPrize.SubmissionLower.AxisRayZ4N28E1953T50
import ProximityPrize.SubmissionLower.AxisRayZ6N53E1023T38
import ProximityPrize.SubmissionLower.AxisRayZ4N55E426T65
import ProximityPrize.SubmissionLower.AxisRayZ5N26E2247T42
import ProximityPrize.SubmissionLower.AxisRayZ4N91E444T51
import ProximityPrize.SubmissionLower.AxisRayZ5N51E1807T43
import ProximityPrize.SubmissionLower.AxisRayZ5N59E684T56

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
  (g=5 ∧ 44≤t ∧ 109≤n ∧ 828≤e) ∨
  (g=5 ∧ 46≤t ∧ 57≤n ∧ 1439≤e) ∨
  (g=2 ∧ 84≤t ∧ 34≤n ∧ 403≤e) ∨
  (g=3 ∧ 61≤t ∧ 42≤n ∧ 1042≤e) ∨
  (g=6 ∧ 42≤t ∧ 45≤n ∧ 1067≤e) ∨
  (g=3 ∧ 57≤t ∧ 28≤n ∧ 1888≤e) ∨
  (g=4 ∧ 52≤t ∧ 45≤n ∧ 1325≤e) ∨
  (g=5 ∧ 51≤t ∧ 44≤n ∧ 1264≤e) ∨
  (g=4 ∧ 50≤t ∧ 28≤n ∧ 1953≤e) ∨
  (g=6 ∧ 38≤t ∧ 53≤n ∧ 1023≤e) ∨
  (g=4 ∧ 65≤t ∧ 55≤n ∧ 426≤e) ∨
  (g=4 ∧ 51≤t ∧ 91≤n ∧ 444≤e) ∨
  (g=5 ∧ 43≤t ∧ 51≤n ∧ 1807≤e) ∨
  (g=5 ∧ 56≤t ∧ 59≤n ∧ 684≤e)

theorem seedAny90 {h:ℕ} (lo:2415≤h) (hi:h≤2659) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179516 envelope q)
    {H:Equation} {G:Pade.Row SeedField} (gp:G.primitive) (N:Native G)
    (wh:NativeWitnessBank.witnessed N parents H)
    (t:ℕ) (route:Region90 G.graphDegree t H.natDegree (K1_14_4.seedDegree H)) :
    seedDegree N.poly < t := by
  rcases route with ⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤109)
      (by decide) hn he req solveRayZ5N109E828T44 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤57)
      (by decide) hn he req solveRayZ5N57E1439T46 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤34)
      (by decide) hn he req solveRayZ2N34E403T84 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤42)
      (by decide) hn he req solveRayZ3N42E1042T61 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤45)
      (by decide) hn he req solveRayZ6N45E1067T42 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤28)
      (by decide) hn he req solveRayZ3N28E1888T57 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤45)
      (by decide) hn he req solveRayZ4N45E1325T52 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤44)
      (by decide) hn he req solveRayZ5N44E1264T51 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤28)
      (by decide) hn he req solveRayZ4N28E1953T50 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤53)
      (by decide) hn he req solveRayZ6N53E1023T38 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤55)
      (by decide) hn he req solveRayZ4N55E426T65 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤91)
      (by decide) hn he req solveRayZ4N91E444T51 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤51)
      (by decide) hn he req solveRayZ5N51E1807T43 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤59)
      (by decide) hn he req solveRayZ5N59E684T56 (.inl rfl)

theorem seedAny91 {h:ℕ} (lo:2415≤h) (hi:h≤2659) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179516 envelope q)
    {H:Equation} {G:Pade.Row SeedField} (gp:G.primitive) (N:Native G)
    (wh:NativeWitnessBank.witnessed N parents H)
    (t:ℕ)
    (gd:G.graphDegree=5) (de:26≤H.natDegree) (az:2247≤K1_14_4.seedDegree H)
    (lt:42≤t) (sm:seedDegree N.poly≤80) : seedDegree N.poly < t := by
  exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤26)
      (by decide) de az lt solveRayZ5N26E2247T42 (.inr sm)

end Research6966.AxisWitness89
end
