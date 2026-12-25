import ProximityPrize.SubmissionBinaryLower.G48256FiveK4
import ProximityPrize.SubmissionBinaryLower.G48256FiveK5
import ProximityPrize.SubmissionBinaryLower.Net49256FiveK0
import ProximityPrize.SubmissionBinaryLower.G48256FourK2
import ProximityPrize.SubmissionBinaryLower.G48256FourK3
import ProximityPrize.SubmissionBinaryLower.Net49512TwoK0
import ProximityPrize.SubmissionBinaryLower.G451024One
import ProximityPrize.SubmissionBinaryLower.G481024OneK2
import ProximityPrize.SubmissionBinaryLower.G45512One
import ProximityPrize.SubmissionBinaryLower.G48512OneK2
import ProximityPrize.SubmissionBinaryLower.G48256TwoK2
import ProximityPrize.SubmissionBinaryLower.G48512TwoK1
import ProximityPrize.SubmissionBinaryLower.G4816BigK0
import ProximityPrize.SubmissionBinaryLower.JMass52
import ProximityPrize.SubmissionBinaryLower.G49Book32Mid
import ProximityPrize.SubmissionBinaryLower.G49Book32Big
import ProximityPrize.SubmissionBinaryLower.G49Book64Mid
import ProximityPrize.SubmissionBinaryLower.G49Book64Big
import ProximityPrize.SubmissionBinaryLower.G49Book128Mid
import ProximityPrize.SubmissionBinaryLower.G49Book128Big
import ProximityPrize.SubmissionBinaryLower.G49Book256One
import ProximityPrize.SubmissionBinaryLower.G49Book256Three
import ProximityPrize.SubmissionBinaryLower.G49Book256Big
import ProximityPrize.SubmissionBinaryLower.G49Book512Big
set_option linter.all false






























set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
section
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
  (hh:H=256) (b1:degY=2560) (b2:zDen=512) (cm:joint≤810):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Five.fee49
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨108216,138793,67019,73433,247000,4646,7182,0,0,0,297175,552016,252774,97384,4968⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FiveK4.fee49
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨32533,41628,20194,22007,74100,1587,2146,0,0,0,89210,84174,0,64087,1496⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FiveK5.fee49
 simp only[Weight.score] at paid2
 have paid3:=all 256 ⟨10339,14362,6505,7611,24700,500,747,0,0,0,29724,54255,23442,13078,514⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256FiveK0
 simp only[Weight.score] at paid3
 have paid4:=all 256 ⟨10312,14389,6494,7626,24700,502,748,0,0,0,29723,44885,14146,13332,515⟩ 124 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256FiveU0
 simp only[Weight.score] at paid4
 have paidS:=guard 256 ⟨339751480,491732476,208759167,268159257,831483752,17840543,27674715,2685599,0,0,999999998,1000000512,150239231,813206743,16600414⟩ 4569257 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row11
 simp only[Weight.score] at paidS
 have level:256≤ H:=by clear * - hh;omega
 have b0:4*zDen+512≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:7328129088+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:146966644736+62956*zDen+439513*degY+594350*nThree+505548*nOne≤108216*(degK-4*db-2*dt)+277586*(degU-db-dt)+134038*(degR-db)+1104032*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:88093952256+36792*zDen+263397*degY+356840*nThree≤65066*(degK-4*db-2*dt)+166512*(degU-db-dt)+80776*(degR-db)+336696*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:14760231680+5644*zDen+43753*degY+59448*nThree+46884*nOne≤10339*(degK-4*db-2*dt)+28724*(degU-db-dt)+13010*(degR-db)+108510*nLow+234*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:29527227392+11212*zDen+87483*degY+118892*nThree+56584*nOne≤20624*(degK-4*db-2*dt)+57556*(degU-db-dt)+25976*(degR-db)+179540*nLow+496*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:249390993947322+105097989*zDen+739200043*degY+1379994603*db+794929900*dt+264696281*δ+999999998*nThree+150239231*nOne≤169875740*degK+491732476*degU+208759167*degR+1000000512*nLow+4569257*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:7328129088-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:146966644736-175508*zDen+439513*degY+594350*nThree+505548*nOne≤167832*(degK-4*db-2*dt)+158354*(degU-db-dt)+14806*(degR-db)+1104032*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:88093952256-106824*zDen+263397*degY+356840*nThree≤100970*(degK-4*db-2*dt)+94704*(degU-db-dt)+8968*(degR-db)+336696*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:14760231680-19028*zDen+43753*degY+59448*nThree+46884*nOne≤16507*(degK-4*db-2*dt)+16388*(degU-db-dt)+674*(degR-db)+108510*nLow+234*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:29527227392-38228*zDen+87483*degY+118892*nThree+56584*nOne≤32984*(degK-4*db-2*dt)+32836*(degU-db-dt)+1256*(degR-db)+179540*nLow+496*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:249390993947322-293311947*zDen+739200043*degY+1379994603*db+794929900*dt+264696281*δ+999999998*nThree+150239231*nOne≤269478224*degK+292527508*degU+9554199*degR+1000000512*nLow+4569257*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
end
section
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
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨32504,41627,20178,22032,74100,1567,2157,0,0,0,89152,165627,75825,58429,1492⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FourK2.fee49
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,29743,17618,-9757,31799,503⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FourK3.fee49
 simp only[Weight.score] at paid2
 have paid3:=all 256 ⟨10359,14372,6519,7599,24700,533,747,0,0,0,29724,54284,23441,18588,515⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256FourK0
 simp only[Weight.score] at paid3
 have paid4:=all 256 ⟨30953,43156,19524,22883,74100,1600,2245,0,0,0,89170,134707,42484,55987,1546⟩ 370 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256FourU0
 simp only[Weight.score] at paid4
 have paidS:=guard 256 ⟨338981115,489424511,208927762,266507529,828405422,18067407,26981807,2575637,0,0,999999998,943827473,167892437,1090337013,16761502⟩ 4641274 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row9
 simp only[Weight.score] at paidS
 have level:256≤ H:=by clear * - hh;omega
 have b0:4*zDen+512≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:7351024368+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:88317324608+37244*zDen+263501*degY+356608*nThree+303300*nOne≤65008*(degK-4*db-2*dt)+166508*(degU-db-dt)+80712*(degR-db)+662508*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:7351024368+2942*zDen+21917*degY+29743*nThree-9757*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:14771463552+5540*zDen+43726*degY+59448*nThree+46882*nOne≤10359*(degK-4*db-2*dt)+28744*(degU-db-dt)+13038*(degR-db)+108568*nLow+234*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:44369574752+16682*zDen+131167*degY+178340*nThree+84968*nOne≤30953*(degK-4*db-2*dt)+86312*(degU-db-dt)+39048*(degR-db)+269414*nLow+740*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:497148219004160+200450136*zDen+1470493551*degY+2752629006*db+1582550868*dt+523863306*δ+1999999996*nThree+335784874*nOne≤338981115*degK+978849022*degU+417855524*degR+1887654946*nLow+9282548*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:7351024368-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:88317324608-105988*zDen+263501*degY+356608*nThree+303300*nOne≤100816*(degK-4*db-2*dt)+94892*(degU-db-dt)+9096*(degR-db)+662508*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:7351024368-9130*zDen+21917*degY+29743*nThree-9757*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:14771463552-19180*zDen+43726*degY+59448*nThree+46882*nOne≤16539*(degK-4*db-2*dt)+16384*(degU-db-dt)+678*(degR-db)+108568*nLow+234*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:44369574752-57526*zDen+131167*degY+178340*nThree+84968*nOne≤49505*(degK-4*db-2*dt)+49208*(degU-db-dt)+1944*(degR-db)+269414*nLow+740*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:497148219004160-604101960*zDen+1470493551*degY+2752629006*db+1582550868*dt+523863306*δ+1999999996*nThree+335784874*nOne≤540119139*degK+576572974*degU+15579476*degR+1887654946*nLow+9282548*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
end
section
theorem branchNet491024One {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
  (hh:H=1024) (b1:degY=2048) (b2:zDen=0) (cm:joint≤1):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 1024 ⟨10872,13837,6706,7337,24700,482,702,0,0,0,49400,50406,32357,49400,504⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG451024One.fee49
 simp only[Weight.score] at paid0
 have paid1:=all 1024 ⟨10872,13837,6706,7337,24700,482,702,0,0,0,29760,38535,12811,35149,504⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG481024OneK2.fee49
 simp only[Weight.score] at paid1
 have paid2:=all 1024 ⟨10369,14362,6496,7599,24700,498,729,0,0,0,29724,54288,23445,33701,523⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet491024OneK0
 simp only[Weight.score] at paid2
 have paid3:=all 1024 ⟨10327,14390,6481,7625,24700,499,731,0,0,0,29716,48816,26642,33600,524⟩ 125 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG501024OneU0
 simp only[Weight.score] at paid3
 have paidS:=guard 1024 ⟨392929066,588005189,238694888,323505352,980934051,19719223,33854726,4289055,0,0,999999998,1000000512,81239716,1540785554,19468824⟩ 6748883 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row15
 simp only[Weight.score] at paidS
 have level:1024≤ H:=by clear * - hh;omega
 have b0:4*zDen+2048≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:14726491664+5954*zDen+43867*degY+98800*nThree+64714*nOne≤10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+100812*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14726520166+5954*zDen+43867*degY+59520*nThree+25622*nOne≤10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+77070*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:29562208620+10456*zDen+87319*degY+118896*nThree+93780*nOne≤20738*(degK-4*db-2*dt)+57448*(degU-db-dt)+25984*(degR-db)+217152*nLow+468*back:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:29585285888+10412*zDen+87297*degY+118864*nThree+106568*nOne≤20654*(degK-4*db-2*dt)+57560*(degU-db-dt)+25924*(degR-db)+195264*nLow+500*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have qs:589575931765980+250115206*zDen+1745441311*degY+3225116418*db+1853886382*dt+644629538*δ+1999999996*nThree+162479432*nOne≤392929066*degK+1176010378*degU+477389776*degR+2000001024*nLow+13497766*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:14726491664-18238*zDen+43867*degY+98800*nThree+64714*nOne≤16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+100812*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14726520166-18238*zDen+43867*degY+59520*nThree+25622*nOne≤16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+77070*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:29562208620-39752*zDen+87319*degY+118896*nThree+93780*nOne≤33290*(degK-4*db-2*dt)+32344*(degU-db-dt)+880*(degR-db)+217152*nLow+468*back:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:29585285888-39892*zDen+87297*degY+118864*nThree+106568*nOne≤33230*(degK-4*db-2*dt)+32408*(degU-db-dt)+772*(degR-db)+195264*nLow+500*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have qs:589575931765980-684388346*zDen+1745441311*degY+3225116418*db+1853886382*dt+644629538*δ+1999999996*nThree+162479432*nOne≤626554954*degK+708758602*degU+10138000*degR+2000001024*nLow+13497766*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)
end
section
theorem branchNet49512One {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
  (hh:H=512) (b1:degY=1024) (b2:zDen=0) (cm:joint≤1):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,49400,50414,32357,49400,498⟩ 0 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG45512One.fee49
 simp only[Weight.score] at paid0
 have paid1:=all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,29744,17576,-9796,49400,498⟩ 0 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG48512OneK2.fee49
 simp only[Weight.score] at paid1
 have paid2:=all (-512) ⟨3114,4305,1945,2291,7410,157,226,0,0,0,8917,16286,7034,14820,155⟩ 35 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validNet49512OneK0
 simp only[Weight.score] at paid2
 have paid3:=all (-512) ⟨31001,43130,19409,23001,74100,1573,2264,0,0,0,89149,146404,79904,148200,1552⟩ 374 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG50512OneU0
 simp only[Weight.score] at paid3
 have paidS:=guard 512 ⟨339553084,491899669,206795996,270112816,831452550,16991132,28262948,2869089,0,0,999999998,861539965,75929784,1662905107,16494876⟩ 4677097 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row13
 simp only[Weight.score] at paidS
 have level:512≤ H:=by clear * - hh;omega
 have b0:4*zDen+1024≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:14750963216+6202*zDen+43917*degY+98800*nThree+64714*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+100828*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14750963216+6202*zDen+43917*degY+59488*nThree-19592*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+35152*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:2220984860+824*zDen+6557*degY+8917*nThree+7034*nOne≤1557*(degK-4*db-2*dt)+4305*(degU-db-dt)+1945*(degR-db)+16286*nLow+35*back:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:88944260192+32980*zDen+262235*degY+356596*nThree+319616*nOne≤62002*(degK-4*db-2*dt)+172520*(degU-db-dt)+77636*(degR-db)+585616*nLow+1496*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have qs:1000201499800500+431148424*zDen+2959557583*degY+5511207332*db+3176143908*dt+1065581140*δ+3999999992*nThree+303719136*nOne≤679106168*degK+1967598676*degU+827183984*degR+3446159860*nLow+18708388*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:14750963216-17702*zDen+43917*degY+98800*nThree+64714*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+100828*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14750963216-17702*zDen+43917*degY+59488*nThree-19592*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+35152*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:2220984860-2896*zDen+6557*degY+8917*nThree+7034*nOne≤2487*(degK-4*db-2*dt)+2445*(degU-db-dt)+85*(degR-db)+16286*nLow+35*back:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:88944260192-116012*zDen+262235*degY+356596*nThree+319616*nOne≤99250*(degK-4*db-2*dt)+98024*(degU-db-dt)+3140*(degR-db)+585616*nLow+1496*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have qs:1000201499800500-1152359672*zDen+2959557583*degY+5511207332*db+3176143908*dt+1065581140*δ+3999999992*nThree+303719136*nOne≤1074983192*degK+1175844628*degU+35429936*degR+3446159860*nLow+18708388*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)
end
section
theorem branchNet49256Two {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
  (hh:H=256) (b1:degY=1024) (b2:zDen=0) (cm:joint≤128):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Two.fee49
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,29743,17618,-9757,31799,503⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256TwoK2.fee49
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨3119,4300,1966,2273,7410,175,217,0,0,0,8917,16285,7032,9951,157⟩ 35 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256TwoK0
 simp only[Weight.score] at paid2
 have paid3:=all 256 ⟨10350,14351,6540,7610,24700,583,724,0,0,0,29716,48835,26595,33145,524⟩ 125 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256TwoU0
 simp only[Weight.score] at paid3
 have paidS:=guard 256 ⟨342155905,489294509,208654102,268721426,831450210,18680093,27103528,2581464,0,0,999999998,1000000512,228499739,1491256827,16951450⟩ 4685183 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row7
 simp only[Weight.score] at paidS
 have level:256≤ H:=by clear * - hh;omega
 have b0:4*zDen+512≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:7374937216+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:7374937216+2942*zDen+21917*degY+29743*nThree-9757*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:4442477312+1534*zDen+13084*degY+17834*nThree+14064*nOne≤3119*(degK-4*db-2*dt)+8600*(degU-db-dt)+3932*(degR-db)+32570*nLow+70*back:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:29658471936+10252*zDen+87213*degY+118864*nThree+106380*nOne≤20700*(degK-4*db-2*dt)+57404*(degU-db-dt)+26160*(degR-db)+195340*nLow+500*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have qs:1000393273813504+390208228*zDen+2948558833*degY+5529041684*db+3175875800*dt+1047598700*δ+3999999992*nThree+913998956*nOne≤684311810*degK+1957178036*degU+834616408*degR+4000002048*nLow+18740732*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:7374937216-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:7374937216-9130*zDen+21917*degY+29743*nThree-9757*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:4442477312-6002*zDen+13084*degY+17834*nThree+14064*nOne≤5003*(degK-4*db-2*dt)+4832*(degU-db-dt)+164*(degR-db)+32570*nLow+70*back:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:29658471936-40052*zDen+87213*degY+118864*nThree+106380*nOne≤33276*(degK-4*db-2*dt)+32252*(degU-db-dt)+1008*(degR-db)+195340*nLow+500*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have qs:1000393273813504-1237130972*zDen+2948558833*degY+5529041684*db+3175875800*dt+1047598700*δ+3999999992*nThree+913998956*nOne≤1091146610*degK+1143508436*degU+20946808*degR+4000002048*nLow+18740732*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)
end
section
theorem branchNet49512Two {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
  (hh:H=512) (b1:degY=2048) (b2:zDen=0) (cm:joint≤256):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,49400,50414,32357,49400,498⟩ 0 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG45512Two.fee49
 simp only[Weight.score] at paid0
 have paid1:=all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,29760,38543,12811,49400,498⟩ 0 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG48512TwoK1.fee49
 simp only[Weight.score] at paid1
 have paid2:=all (-512) ⟨3114,4305,1945,2291,7410,157,226,0,0,0,8917,16286,7034,14820,155⟩ 35 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validNet49512TwoK0
 simp only[Weight.score] at paid2
 have paid3:=all (-512) ⟨10344,14387,6469,7657,24700,525,755,0,0,0,29716,48822,26634,49400,518⟩ 125 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG50512TwoU0
 simp only[Weight.score] at paid3
 have paidS:=guard 512 ⟨339553084,491899669,206795996,270112816,831452550,16991132,28262948,2869089,0,0,999999998,861539965,75929784,1662905107,16494876⟩ 4677097 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row13
 simp only[Weight.score] at paidS
 have level:512≤ H:=by clear * - hh;omega
 have b0:4*zDen+1024≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:14725769216+6202*zDen+43917*degY+98800*nThree+64714*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+100828*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14725769216+6202*zDen+43917*degY+59520*nThree+25622*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+77086*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:2217205760+824*zDen+6557*degY+8917*nThree+7034*nOne≤1557*(degK-4*db-2*dt)+4305*(degU-db-dt)+1945*(degR-db)+16286*nLow+35*back:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:29575329792+10892*zDen+87397*degY+118864*nThree+106536*nOne≤20688*(degK-4*db-2*dt)+57548*(degU-db-dt)+25876*(degR-db)+195288*nLow+500*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have qs:998505336591360+431148424*zDen+2959557583*degY+5511207332*db+3176143908*dt+1065581140*δ+3999999992*nThree+303719136*nOne≤679106168*degK+1967598676*degU+827183984*degR+3446159860*nLow+18708388*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:14725769216-17702*zDen+43917*degY+98800*nThree+64714*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+100828*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14725769216-17702*zDen+43917*degY+59520*nThree+25622*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+77086*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:2217205760-2896*zDen+6557*degY+8917*nThree+7034*nOne≤2487*(degK-4*db-2*dt)+2445*(degU-db-dt)+85*(degR-db)+16286*nLow+35*back:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:29575329792-38836*zDen+87397*degY+118864*nThree+106536*nOne≤33120*(degK-4*db-2*dt)+32684*(degU-db-dt)+1012*(degR-db)+195288*nLow+500*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have qs:998505336591360-1152359672*zDen+2959557583*degY+5511207332*db+3176143908*dt+1065581140*δ+3999999992*nThree+303719136*nOne≤1074983192*degK+1175844628*degU+35429936*degR+3446159860*nLow+18708388*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,cm]
  exact .c14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)
end
section
theorem branchNet4916Big {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
  (hh:H=16):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 16 ⟨10208,14523,7114,7473,8330,1342,1003,0,0,0,29516,64480,32357,0,387⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4816BigK0.fee49
 simp only[Weight.score] at paid0
 have level:16≤ H:=by clear * - hh;omega
 have b0:4*zDen+32≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:30591220416+20472*zDen+23851*degY+118064*nThree+129428*nOne≤20416*(degK-4*db-2*dt)+58092*(degU-db-dt)+28456*(degR-db)+257920*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  exact .c0m0 (by exact_mod_cast b0) (by exact_mod_cast cut) (by exact_mod_cast q0)
 ·rw[max_eq_right cut] at hs41
  have q0:30591220416-16680*zDen+23851*degY+118064*nThree+129428*nOne≤29704*(degK-4*db-2*dt)+39516*(degU-db-dt)+9880*(degR-db)+257920*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  exact .c0m1 (by exact_mod_cast b0) (by exact_mod_cast cut) (by exact_mod_cast q0)
end
section
theorem rowMove49_of_scores (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
  (db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold:ℤ)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hv:V≤FifthJet.Price d zDen degY)
  (hi:low≤nLow)
  (hzz:0≤zDen)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (h:Retained43 t d k→0≤(table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
   nThree low nOne joint Sold)
  (skip41:t≠.h16→d≠.z→k=.skip→572*524288-32*zDen+300*degY+1164*nThree+0*nOne≤194*degK+600*degU+444*degR+1312*nLow+0*256)
  (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
  (minY:4*zDen+2*H≤ degY)
  (caps:B6444Jet.Caps52 H zDen degY joint)
  (zscore:d=.z→0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt)):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have sizes:H=16∨H=32∨H=64∨H=128∨H=256∨H=512∨1024≤ H:=by
  clear * - range hrange
  cases t<;>simp[Window.bound] at range hrange<;>omega
 have high44:(H=512∨1024≤ H) →
   (H=512∧degY=1024∧zDen=0∧joint≤1) ∨
   (H=512∧degY=2048∧zDen=0∧joint≤256) ∨
   (H=1024∧degY=2048∧zDen=0∧joint≤1)∨3072≤ degY:=by
  clear * - caps minY hzz
  rintro (hh|hh)
  ·have:=caps.level512 hh
   omega
  by_cases h:H=1024
  ·have:=caps.level1024 h
   omega
  have:=caps.pow (by omega)
  omega
 rcases sizes with hh|hh|hh|hh|hh|hg
 ·exact branchNet4916Big hk hc hl hi hs41 all hx guard minY hh
 ·rcases caps.level32_50 hh with ⟨dy,cm⟩|dy
  ·exact branchNet4932Mid hk hc hl hi hs41 all hx guard minY hh dy cm
  ·exact branchNet4932Big hk hc hl hi hs41 all hx guard minY hh dy (caps.level32_52 hh dy)
 ·rcases caps.level64_50 hh with ⟨dy,cm⟩|dy
  ·exact branchNet4964Mid hk hc hl hi hs41 all hx guard minY hh dy cm ((caps.level64_52 hh).1 dy cm)
  ·exact branchNet4964Big hk hc hl hi hs41 all hx guard minY hh dy ((caps.level64_52 hh).2 dy)
 ·rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
  ·exact branchNet49128Mid hk hc hl hi hs41 all hx guard minY hh dy cm ((caps.level128_52 hh).1 dy)
  ·exact branchNet49128Big hk hc hl hi hs41 all hx guard minY hh dy ((caps.level128_52 hh).2 dy)
 ·obtain ⟨p3,p4,p5,p6⟩:=caps.level256_52 hh
  rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
  ·exact branchNet49256One hk hc hl hi hs41 all hx guard minY hh dy zz cm
  ·exact branchNet49256Two hk hc hl hi hs41 all hx guard minY hh dy zz cm
  ·exact branchNet49256Three hk hc hl hi hs41 all hx guard minY hh dy zz (p3 dy)
  ·exact branchNet49256Four hk hc hl hi hs41 all hx guard minY hh dy (p4 dy)
  ·exact branchNet49256Five hk hc hl hi hs41 all hx guard minY hh dy zz (p5 dy)
  ·exact branchNet49256Big hk hc hl hi hs41 all hx guard minY hh dy (p6 dy)
 ·rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
  ·exact branchNet49512One hk hc hl hi hs41 all hx guard minY hh dy zz cm
  ·exact branchNet49512Two hk hc hl hi hs41 all hx guard minY hh dy zz cm
  ·exact branchNet491024One hk hc hl hi hs41 all hx guard minY hh dy zz cm
  ·apply branchNet49512Big hk hc hl hi hs41 all hx guard minY hg dy
   clear * - caps minY hzz hg dy
   rcases hg with hh|hh
   ·exact (caps.level512_52 hh dy).imp_right (fun x=>⟨hh,x⟩)
   left
   by_cases h:H=1024
   ·have:=caps.level1024 h
    omega
   have:=caps.pow (by omega)
   omega
