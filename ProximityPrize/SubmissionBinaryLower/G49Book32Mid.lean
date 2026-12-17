import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row1
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4832MidK1
import ProximityPrize.SubmissionBinaryLower.G4832MidK3
import ProximityPrize.SubmissionBinaryLower.G4832MidK4
import ProximityPrize.SubmissionBinaryLower.Net4932MidK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet4932Mid {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
    (hh:H=32) (b1:degY≤15744) (cm:3*joint≤17408+degY):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 32 ⟨54350,69211,33744,39658,123500,6658,5220,0,0,0,147582,323630,161785,245980,2091⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4532Mid.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 32 ⟨10894,13867,6748,7907,24700,1332,1044,0,0,0,29516,50030,32357,49196,419⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832MidK1.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 32 ⟨10894,13867,6748,7907,24700,1332,1044,0,0,0,49400,64774,32357,49196,419⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832MidK3.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 32 ⟨10894,13867,6748,7907,24700,1332,1044,0,0,0,29743,17673,-9746,49196,419⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4832MidK4.fee49
  simp only [Weight.score] at paid3
  have paid4:=all 32 ⟨10662,14047,6599,8103,24700,1301,1067,0,0,0,29724,54286,23470,48671,427⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet4932MidK0
  simp only [Weight.score] at paid4
  have paid5:=all 32 ⟨31964,42197,19769,24326,74100,3897,3205,0,0,0,89143,148778,85833,145913,1283⟩ 373 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG5032MidU0
  simp only [Weight.score] at paid5
  have paidS:=guard 32 ⟨340618895,488305001,203443023,292089505,828923691,38256099,39783251,791563,0,0,999999998,1000000512,0,1609452539,14509105⟩ 6332479 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row1
  simp only [Weight.score] at paidS
  have level:32≤ H:=by clear * - hh;omega
  have b0:4*zDen+64≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:444679378432+273996*zDen+346373*degY+1770984*nThree+1941420*nOne≤326100*(degK-4*db-2*dt)+830532*(degU-db-dt)+404928*(degR-db)+3883560*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:88776072704+54288*zDen+69223*degY+354192*nThree+388284*nOne≤65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+600360*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:88776072704+54288*zDen+69223*degY+592800*nThree+388284*nOne≤65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+777288*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:88776072704+54288*zDen+69223*degY+356916*nThree-116952*nOne≤65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+212076*nLow:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:22277084192+13302*zDen+17728*degY+89172*nThree+70410*nOne≤15993*(degK-4*db-2*dt)+42141*(degU-db-dt)+19797*(degR-db)+162858*nLow+351*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have q5:66815692256+39765*zDen+53257*degY+267429*nThree+257499*nOne≤47946*(degK-4*db-2*dt)+126591*(degU-db-dt)+59307*(degR-db)+446334*nLow+1119*back:=by
      linarith only [hk,hc,hl,hi,paid5,hs41,level,cm]
    have qs:3005566974053504+1812025176*zDen+2478057535*degY+16475829768*db+9339168768*dt+3114384744*δ+11999999976*nThree≤2043713370*degK+5859660012*degU+2441316276*degR+12000006144*nLow+75989748*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast q5) (by exact_mod_cast qs)
  · rw [max_eq_right cut] at hs41
    have q0:444679378432-328212*zDen+346373*degY+1770984*nThree+1941420*nOne≤476652*(degK-4*db-2*dt)+529428*(degU-db-dt)+103824*(degR-db)+3883560*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:88776072704-66384*zDen+69223*degY+354192*nThree+388284*nOne≤95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+600360*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:88776072704-66384*zDen+69223*degY+592800*nThree+388284*nOne≤95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+777288*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:88776072704-66384*zDen+69223*degY+356916*nThree-116952*nOne≤95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+212076*nLow:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:22277084192-17442*zDen+17728*degY+89172*nThree+70410*nOne≤23679*(degK-4*db-2*dt)+26769*(degU-db-dt)+4425*(degR-db)+162858*nLow+351*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have q5:66815692256-52611*zDen+53257*degY+267429*nThree+257499*nOne≤71040*(degK-4*db-2*dt)+80403*(degU-db-dt)+13119*(degR-db)+446334*nLow+1119*back:=by
      linarith only [hk,hc,hl,hi,paid5,hs41,level,cm]
    have qs:3005566974053504+2478057535*degY+16475829768*db+9339168768*dt+3114384744*δ+11999999976*nThree≤2366597064*zDen+3088368930*degK+3770348892*degU+352005156*degR+12000006144*nLow+75989748*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast q5) (by exact_mod_cast qs)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
