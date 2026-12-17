import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row3
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4864MidK3
import ProximityPrize.SubmissionBinaryLower.G4964MidK4
import ProximityPrize.SubmissionBinaryLower.Net4964MidK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet4964Mid {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
    (hk:2*K=degK)
    (hc:4*c≤4*zDen+degY)
    (hl:Λ ≤ -H)
    (hi:low≤nLow)
    (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
    (hx:4*xT≤8*zDen+degY)
    (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt))
    (minY:4*zDen+2*H≤ degY)
    (hh:H=64) (b1:degY≤8576) (cm:3*joint≤8448+degY) (newcm:6*joint+zDen≤3*degY+11880):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 64 ⟨10541,14190,7127,7063,17266,912,662,0,0,0,49400,50428,32357,24314,493⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4564Mid.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 64 ⟨108515,138516,69676,72641,172322,9018,6644,0,0,0,297174,551762,252416,241147,5121⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4864MidK3.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 64 ⟨10537,14172,7123,7078,17265,912,662,0,0,0,29760,18028,-7696,24309,493⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4964MidK4.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 64 ⟨10486,14217,6791,7491,17965,909,693,0,0,0,29724,54243,23424,25391,525⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet4964MidK0
  simp only [Weight.score] at paid3
  have paid4:=all 64 ⟨104607,142396,67796,75069,180130,9085,6940,0,0,0,297154,489762,264192,254729,5257⟩ 1237 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG5064MidU0
  simp only [Weight.score] at paid4
  have paid5:=all 64 ⟨1059,1442,676,737,1806,91,70,0,0,0,2972,4528,2076,2556,53⟩ 14 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG5064MidU1
  simp only [Weight.score] at paid5
  have paidS:=guard 64 ⟨302648490,429768625,191278992,233284613,732416911,23628138,22981039,1597035,0,47593980,958761190,1000000512,217479787,958761192,15174387⟩ 4008238 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row3
  simp only [Weight.score] at paidS
  have level:64≤ H:=by clear * - hh;omega
  have b0:4*zDen+128≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:88454650368+35100*zDen+76141*degY+592800*nThree+388284*nOne≤63246*(degK-4*db-2*dt)+170280*(degU-db-dt)+85524*(degR-db)+605136*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:887237406720+309096*zDen+753599*degY+3566088*nThree+3028992*nOne≤651090*(degK-4*db-2*dt)+1662192*(degU-db-dt)+836112*(degR-db)+6621144*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:29508008448+11744*zDen+25383*degY+119040*nThree-30784*nOne≤21074*(degK-4*db-2*dt)+56688*(degU-db-dt)+28492*(degR-db)+72112*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:44498547072+14088*zDen+39107*degY+178344*nThree+140544*nOne≤31458*(degK-4*db-2*dt)+85302*(degU-db-dt)+40746*(degR-db)+325458*nLow+702*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:445113194496+140298*zDen+392099*degY+1782924*nThree+1585152*nOne≤313821*(degK-4*db-2*dt)+854376*(degU-db-dt)+406776*(degR-db)+2938572*nLow+7422*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have q5:1467251456+418*zDen+1306*degY+5944*nThree+4152*nOne≤1059*(degK-4*db-2*dt)+2884*(degU-db-dt)+1352*(degR-db)+9056*nLow+28*back:=by
      linarith only [hk,hc,hl,hi,paid5,hs41,level,cm]
    have qs:220696726964576+191278822*zDen+167064490*degY+1226344597*db+700351211*dt+222456681*δ+958761190*nThree+217479787*nOne≤151324245*degK+429768625*degU+191278992*degR+1000000512*nLow+4008238*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,newcm]
    exact .c3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast q5) (by exact_mod_cast qs)
  · rw [max_eq_right cut] at hs41
    have q0:88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne≤98742*(degK-4*db-2*dt)+99288*(degU-db-dt)+14532*(degR-db)+605136*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:887237406720-1165752*zDen+753599*degY+3566088*nThree+3028992*nOne≤1019802*(degK-4*db-2*dt)+924768*(degU-db-dt)+98688*(degR-db)+6621144*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:29508008448-35584*zDen+25383*degY+119040*nThree-30784*nOne≤32906*(degK-4*db-2*dt)+33024*(degU-db-dt)+4828*(degR-db)+72112*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:44498547072-61512*zDen+39107*degY+178344*nThree+140544*nOne≤50358*(degK-4*db-2*dt)+47502*(degU-db-dt)+2946*(degR-db)+325458*nLow+702*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:445113194496-616710*zDen+392099*degY+1782924*nThree+1585152*nOne≤503073*(degK-4*db-2*dt)+475872*(degU-db-dt)+28272*(degR-db)+2938572*nLow+7422*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have q5:1467251456-2126*zDen+1306*degY+5944*nThree+4152*nOne≤1695*(degK-4*db-2*dt)+1612*(degU-db-dt)+80*(degR-db)+9056*nLow+28*back:=by
      linarith only [hk,hc,hl,hi,paid5,hs41,level,cm]
    have qs:220696726964576-172906466*zDen+167064490*degY+1226344597*db+700351211*dt+222456681*δ+958761190*nThree+217479787*nOne≤242370567*degK+247675981*degU+9186348*degR+1000000512*nLow+4008238*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,newcm]
    exact .c3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast q5) (by exact_mod_cast qs)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
