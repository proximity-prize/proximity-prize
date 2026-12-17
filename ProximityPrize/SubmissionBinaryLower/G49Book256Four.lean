import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row9
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48256FourK2
import ProximityPrize.SubmissionBinaryLower.G48256FourK3
import ProximityPrize.SubmissionBinaryLower.Net49256FourK0
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet49256Four {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
    (hh:H=256) (b1:degY=2048) (cm:joint≤640):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Four.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 256 ⟨32504,41627,20178,22032,74100,1567,2157,0,0,0,89152,165627,75825,58429,1492⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FourK2.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,29743,17618,-9757,31799,503⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FourK3.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 256 ⟨10359,14372,6519,7599,24700,533,747,0,0,0,29724,54284,23441,18588,515⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256FourK0
  simp only [Weight.score] at paid3
  have paid4:=all 256 ⟨30953,43156,19524,22883,74100,1600,2245,0,0,0,89170,134707,42484,55987,1546⟩ 370 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256FourU0
  simp only [Weight.score] at paid4
  have paidS:=guard 256 ⟨338981115,489424511,208927762,266507529,828405422,18067407,26981807,2575637,0,0,999999998,943827473,167892437,1090337013,16761502⟩ 4641274 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row9
  simp only [Weight.score] at paidS
  have level:256≤ H:=by clear * - hh;omega
  have b0:4*zDen+512≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:7351024368+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:88317324608+37244*zDen+263501*degY+356608*nThree+303300*nOne≤65008*(degK-4*db-2*dt)+166508*(degU-db-dt)+80712*(degR-db)+662508*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:7351024368+2942*zDen+21917*degY+29743*nThree-9757*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:14771463552+5540*zDen+43726*degY+59448*nThree+46882*nOne≤10359*(degK-4*db-2*dt)+28744*(degU-db-dt)+13038*(degR-db)+108568*nLow+234*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:44369574752+16682*zDen+131167*degY+178340*nThree+84968*nOne≤30953*(degK-4*db-2*dt)+86312*(degU-db-dt)+39048*(degR-db)+269414*nLow+740*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have qs:497148219004160+200450136*zDen+1470493551*degY+2752629006*db+1582550868*dt+523863306*δ+1999999996*nThree+335784874*nOne≤338981115*degK+978849022*degU+417855524*degR+1887654946*nLow+9282548*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
  · rw [max_eq_right cut] at hs41
    have q0:7351024368-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:88317324608-105988*zDen+263501*degY+356608*nThree+303300*nOne≤100816*(degK-4*db-2*dt)+94892*(degU-db-dt)+9096*(degR-db)+662508*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:7351024368-9130*zDen+21917*degY+29743*nThree-9757*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:14771463552-19180*zDen+43726*degY+59448*nThree+46882*nOne≤16539*(degK-4*db-2*dt)+16384*(degU-db-dt)+678*(degR-db)+108568*nLow+234*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:44369574752-57526*zDen+131167*degY+178340*nThree+84968*nOne≤49505*(degK-4*db-2*dt)+49208*(degU-db-dt)+1944*(degR-db)+269414*nLow+740*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have qs:497148219004160-604101960*zDen+1470493551*degY+2752629006*db+1582550868*dt+523863306*δ+1999999996*nThree+335784874*nOne≤540119139*degK+576572974*degU+15579476*degR+1887654946*nLow+9282548*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
