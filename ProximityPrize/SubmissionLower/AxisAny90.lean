import ProximityPrize.SubmissionLower.Axis94Limits00
import ProximityPrize.SubmissionLower.Axis94Limits01
import ProximityPrize.SubmissionLower.Axis94Limits02
import ProximityPrize.SubmissionLower.Axis94Limits03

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
  (g=6 ∧ 50≤t ∧ 60≤n ∧ 1220≤e) ∨
  (g=5 ∧ 70≤t ∧ 58≤n ∧ 700≤e) ∨
  (g=3 ∧ 75≤t ∧ 51≤n ∧ 442≤e) ∨
  (g=4 ∧ 71≤t ∧ 57≤n ∧ 589≤e) ∨
  (g=6 ∧ 67≤t ∧ 68≤n ∧ 552≤e) ∨
  (g=5 ∧ 76≤t ∧ 60≤n ∧ 451≤e) ∨
  (g=5 ∧ 62≤t ∧ 58≤n ∧ 1063≤e) ∨
  (g=6 ∧ 55≤t ∧ 68≤n ∧ 956≤e) ∨
  (g=5 ∧ 56≤t ∧ 95≤n ∧ 727≤e) ∨
  (g=2 ∧ 67≤t ∧ 38≤n ∧ 1206≤e) ∨
  (g=5 ∧ 64≤t ∧ 72≤n ∧ 599≤e) ∨
  (g=6 ∧ 60≤t ∧ 68≤n ∧ 791≤e) ∨
  (g=6 ∧ 77≤t ∧ 63≤n ∧ 429≤e) ∨
  (g=5 ∧ 58≤t ∧ 58≤n ∧ 1302≤e) ∨
  (g=5 ∧ 57≤t ∧ 72≤n ∧ 1171≤e) ∨
  (g=6 ∧ 85≤t ∧ 63≤n ∧ 245≤e) ∨
  (g=4 ∧ 64≤t ∧ 69≤n ∧ 666≤e) ∨
  (g=5 ∧ 65≤t ∧ 59≤n ∧ 907≤e) ∨
  (g=6 ∧ 52≤t ∧ 79≤n ∧ 894≤e) ∨
  (g=5 ∧ 89≤t ∧ 58≤n ∧ 174≤e) ∨
  (g=5 ∧ 59≤t ∧ 77≤n ∧ 867≤e) ∨
  (g=6 ∧ 64≤t ∧ 63≤n ∧ 769≤e) ∨
  (g=6 ∧ 54≤t ∧ 62≤n ∧ 1077≤e) ∨
  (g=6 ∧ 73≤t ∧ 63≤n ∧ 509≤e) ∨
  (g=5 ∧ 56≤t ∧ 65≤n ∧ 1406≤e) ∨
  (g=4 ∧ 64≤t ∧ 54≤n ∧ 1131≤e) ∨
  (g=6 ∧ 59≤t ∧ 62≤n ∧ 932≤e) ∨
  (g=5 ∧ 60≤t ∧ 58≤n ∧ 1218≤e) ∨
  (g=5 ∧ 57≤t ∧ 55≤n ∧ 1440≤e) ∨
  (g=6 ∧ 59≤t ∧ 79≤n ∧ 626≤e) ∨
  (g=6 ∧ 68≤t ∧ 61≤n ∧ 701≤e) ∨
  (g=5 ∧ 56≤t ∧ 85≤n ∧ 1022≤e) ∨
  (g=5 ∧ 56≤t ∧ 57≤n ∧ 1523≤e) ∨
  (g=5 ∧ 55≤t ∧ 138≤n ∧ 0≤e) ∨
  (g=5 ∧ 75≤t ∧ 76≤n ∧ 0≤e) ∨
  (g=6 ∧ 95≤t ∧ 63≤n ∧ 0≤e) ∨
  (g=6 ∧ 83≤t ∧ 68≤n ∧ 93≤e) ∨
  (g=5 ∧ 56≤t ∧ 70≤n ∧ 1328≤e) ∨
  (g=5 ∧ 56≤t ∧ 67≤n ∧ 1375≤e) ∨
  (g=5 ∧ 56≤t ∧ 60≤n ∧ 1482≤e) ∨
  (g=6 ∧ 50≤t ∧ 79≤n ∧ 968≤e)

theorem seedAny90 {h:ℕ} (lo:2401≤h) (hi:h≤2703) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179497 envelope q)
    {H:Equation} {G:Pade.Row SeedField} (gp:G.primitive) (N:Native G)
    (wh:NativeWitnessBank.witnessed N parents H)
    (t:ℕ) (route:Region90 G.graphDegree t H.natDegree (K1_14_4.seedDegree H)) :
    seedDegree N.poly < t := by
  rcases route with ⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩|⟨gd,req,hn,he⟩
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤60)
      (by decide) hn he req solveRayZ6N60E1220T50 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤58)
      (by decide) hn he req solveRayZ5N58E700T70 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤51)
      (by decide) hn he req solveRayZ3N51E442T75 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤57)
      (by decide) hn he req solveRayZ4N57E589T71 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤68)
      (by decide) hn he req solveRayZ6N68E552T67 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤60)
      (by decide) hn he req solveRayZ5N60E451T76 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤58)
      (by decide) hn he req solveRayZ5N58E1063T62 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤68)
      (by decide) hn he req solveRayZ6N68E956T55 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤95)
      (by decide) hn he req solveRayZ5N95E727T56 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤38)
      (by decide) hn he req solveRayZ2N38E1206T67 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤72)
      (by decide) hn he req solveRayZ5N72E599T64 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤68)
      (by decide) hn he req solveRayZ6N68E791T60 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤63)
      (by decide) hn he req solveRayZ6N63E429T77 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤58)
      (by decide) hn he req solveRayZ5N58E1302T58 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤72)
      (by decide) hn he req solveRayZ5N72E1171T57 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤63)
      (by decide) hn he req solveRayZ6N63E245T85 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤69)
      (by decide) hn he req solveRayZ4N69E666T64 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤59)
      (by decide) hn he req solveRayZ5N59E907T65 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤79)
      (by decide) hn he req solveRayZ6N79E894T52 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤58)
      (by decide) hn he req solveRayZ5N58E174T89 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤77)
      (by decide) hn he req solveRayZ5N77E867T59 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤63)
      (by decide) hn he req solveRayZ6N63E769T64 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤62)
      (by decide) hn he req solveRayZ6N62E1077T54 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤63)
      (by decide) hn he req solveRayZ6N63E509T73 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤65)
      (by decide) hn he req solveRayZ5N65E1406T56 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤54)
      (by decide) hn he req solveRayZ4N54E1131T64 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤62)
      (by decide) hn he req solveRayZ6N62E932T59 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤58)
      (by decide) hn he req solveRayZ5N58E1218T60 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤55)
      (by decide) hn he req solveRayZ5N55E1440T57 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤79)
      (by decide) hn he req solveRayZ6N79E626T59 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤61)
      (by decide) hn he req solveRayZ6N61E701T68 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤85)
      (by decide) hn he req solveRayZ5N85E1022T56 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤57)
      (by decide) hn he req solveRayZ5N57E1523T56 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤138)
      (by decide) hn he req solveRayZ5N138E0T55 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤76)
      (by decide) hn he req solveRayZ5N76E0T75 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤63)
      (by decide) hn he req solveRayZ6N63E0T95 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤68)
      (by decide) hn he req solveRayZ6N68E93T83 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤70)
      (by decide) hn he req solveRayZ5N70E1328T56 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤67)
      (by decide) hn he req solveRayZ5N67E1375T56 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤60)
      (by decide) hn he req solveRayZ5N60E1482T56 (.inl rfl)
  · exact pay92 lo hi Crt word geo pass gp N wh t gd (by decide) (by decide : 26≤79)
      (by decide) hn he req solveRayZ6N79E968T50 (.inl rfl)
end Research6966.AxisWitness89
end
