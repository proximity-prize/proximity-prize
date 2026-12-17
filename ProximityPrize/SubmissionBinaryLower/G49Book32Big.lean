import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.G4832BigK2
import ProximityPrize.SubmissionBinaryLower.G4832BigK4
import ProximityPrize.SubmissionBinaryLower.G4832BigK6
import ProximityPrize.SubmissionBinaryLower.Net4932BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet4932Big {db dt back H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
    (hk:2*K=degK)
    (hc:4*c≤4*zDen+degY)
    (hl:Λ ≤ -H)
    (hi:low≤nLow)
    (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
    (minY:4*zDen+2*H≤ degY)
    (hh:H=32) (b1:15808≤ degY):
    GrowsMove49 db dt back degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 32 ⟨108701,138308,61447,74645,247000,227,7719,0,0,0,295165,493723,323570,0,4864⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832BigK2.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 32 ⟨10869,13862,6152,7440,24700,24,772,0,0,0,49070,64744,32357,0,486⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832BigK4.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 32 ⟨31932,42199,19824,21104,74100,544,1810,0,0,0,89210,84144,0,0,1543⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832BigK6.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 32 ⟨31136,42969,19598,21445,74100,659,1828,0,0,0,89173,162772,70331,0,1571⟩ 350 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet4932BigK0
  simp only [Weight.score] at paid3
  have paid4:=all 32 ⟨1036796,1433221,651879,716417,2470000,21853,61309,0,0,0,2972346,4492809,1418918,0,52355⟩ 12299 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG5032BigU0
  simp only [Weight.score] at paid4
  have level:32≤ H:=by clear * - hh;omega
  have b0:4*zDen+64≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:285406598016+134884*zDen+885629*degY+1180660*nThree+1294280*nOne≤217402*(degK-4*db-2*dt)+553232*(degU-db-dt)+245788*(degR-db)+1974892*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:14252294400+6724*zDen+44285*degY+98140*nThree+64714*nOne≤10869*(degK-4*db-2*dt)+27724*(degU-db-dt)+12304*(degR-db)+129488*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:85832468736+31924*zDen+263453*degY+356840*nThree≤63864*(degK-4*db-2*dt)+168796*(degU-db-dt)+79296*(degR-db)+336576*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:43036821760+14786*zDen+131375*degY+178346*nThree+140662*nOne≤31136*(degK-4*db-2*dt)+85938*(degU-db-dt)+39196*(degR-db)+325544*nLow+700*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have q4:717383135136+246988*zDen+2189673*degY+2972346*nThree+1418918*nOne≤518398*(degK-4*db-2*dt)+1433221*(degU-db-dt)+651879*(degR-db)+4492809*nLow+12299*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level]
    exact .c2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4)
  · rw [max_eq_right cut] at hs41
    have q0:285406598016-332060*zDen+885629*degY+1180660*nThree+1294280*nOne≤334138*(degK-4*db-2*dt)+319760*(degU-db-dt)+12316*(degR-db)+1974892*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:14252294400-16604*zDen+44285*degY+98140*nThree+64714*nOne≤16701*(degK-4*db-2*dt)+16060*(degU-db-dt)+640*(degR-db)+129488*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:85832468736-116204*zDen+263453*degY+356840*nThree≤100896*(degK-4*db-2*dt)+94732*(degU-db-dt)+5232*(degR-db)+336576*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:43036821760-60622*zDen+131375*degY+178346*nThree+140662*nOne≤49988*(degK-4*db-2*dt)+48234*(degU-db-dt)+1492*(degR-db)+325544*nLow+700*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have q4:717383135136-1009532*zDen+2189673*degY+2972346*nThree+1418918*nOne≤832528*(degK-4*db-2*dt)+804961*(degU-db-dt)+23619*(degR-db)+4492809*nLow+12299*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level]
    exact .c2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
