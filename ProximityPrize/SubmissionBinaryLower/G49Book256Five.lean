import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row11
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48256FiveK4
import ProximityPrize.SubmissionBinaryLower.G48256FiveK5
import ProximityPrize.SubmissionBinaryLower.Net49256FiveK0
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet49256Five {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
    (hh:H=256) (b1:degY=2560) (b2:zDen=512) (cm:joint≤1600):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Five.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 256 ⟨108216,138793,67019,73433,247000,4646,7182,0,0,0,297175,552016,252774,97384,4968⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FiveK4.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 256 ⟨32533,41628,20194,22007,74100,1587,2146,0,0,0,89210,84174,0,64087,1496⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FiveK5.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 256 ⟨10339,14362,6505,7611,24700,500,747,0,0,0,29724,54255,23442,13078,514⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256FiveK0
  simp only [Weight.score] at paid3
  have paid4:=all 256 ⟨10312,14389,6494,7626,24700,502,748,0,0,0,29723,44885,14146,13332,515⟩ 124 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256FiveU0
  simp only [Weight.score] at paid4
  have paidS:=guard 256 ⟨339751480,491732476,208759167,268159257,831483752,17840543,27674715,2685599,0,0,999999998,1000000512,150239231,813206743,16600414⟩ 4569257 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row11
  simp only [Weight.score] at paidS
  have level:256≤ H:=by clear * - hh;omega
  have b0:4*zDen+512≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:7328129088+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:146966644736+62956*zDen+439513*degY+594350*nThree+505548*nOne≤108216*(degK-4*db-2*dt)+277586*(degU-db-dt)+134038*(degR-db)+1104032*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:88093952256+36792*zDen+263397*degY+356840*nThree≤65066*(degK-4*db-2*dt)+166512*(degU-db-dt)+80776*(degR-db)+336696*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:14760231680+5644*zDen+43753*degY+59448*nThree+46884*nOne≤10339*(degK-4*db-2*dt)+28724*(degU-db-dt)+13010*(degR-db)+108510*nLow+234*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:29527227392+11212*zDen+87483*degY+118892*nThree+56584*nOne≤20624*(degK-4*db-2*dt)+57556*(degU-db-dt)+25976*(degR-db)+179540*nLow+496*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have qs:994994242481408+420391956*zDen+2956800172*degY+5519978412*db+3179719600*dt+1058785124*δ+3999999992*nThree+600956924*nOne≤679502960*degK+1966929904*degU+835036668*degR+4000002048*nLow+18277028*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
  · rw [max_eq_right cut] at hs41
    have q0:7328129088-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:146966644736-175508*zDen+439513*degY+594350*nThree+505548*nOne≤167832*(degK-4*db-2*dt)+158354*(degU-db-dt)+14806*(degR-db)+1104032*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:88093952256-106824*zDen+263397*degY+356840*nThree≤100970*(degK-4*db-2*dt)+94704*(degU-db-dt)+8968*(degR-db)+336696*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:14760231680-19028*zDen+43753*degY+59448*nThree+46884*nOne≤16507*(degK-4*db-2*dt)+16388*(degU-db-dt)+674*(degR-db)+108510*nLow+234*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:29527227392-38228*zDen+87483*degY+118892*nThree+56584*nOne≤32984*(degK-4*db-2*dt)+32836*(degU-db-dt)+1256*(degR-db)+179540*nLow+496*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have qs:994994242481408+2956800172*degY+5519978412*db+3179719600*dt+1058785124*δ+3999999992*nThree+600956924*nOne≤1173247788*zDen+1077912896*degK+1170110032*degU+38216796*degR+4000002048*nLow+18277028*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
