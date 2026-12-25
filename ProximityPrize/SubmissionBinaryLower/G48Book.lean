import ProximityPrize.SubmissionBinaryLower.G48128BigK2
import ProximityPrize.SubmissionBinaryLower.G48128BigK4
import ProximityPrize.SubmissionBinaryLower.G49128BigK4
import ProximityPrize.SubmissionBinaryLower.G48256OneK3
import ProximityPrize.SubmissionBinaryLower.G49256OneK3
import ProximityPrize.SubmissionBinaryLower.G48256FiveK4
import ProximityPrize.SubmissionBinaryLower.G48256FiveK5
import ProximityPrize.SubmissionBinaryLower.G48256TwoK1
import ProximityPrize.SubmissionBinaryLower.G48256TwoK2
import ProximityPrize.SubmissionBinaryLower.G4864MidK3
import ProximityPrize.SubmissionBinaryLower.G4964MidK4
import ProximityPrize.SubmissionBinaryLower.G45512Big
import ProximityPrize.SubmissionBinaryLower.G48512BigK4
import ProximityPrize.SubmissionBinaryLower.G48512BigK5
import ProximityPrize.SubmissionBinaryLower.G45256Big
import ProximityPrize.SubmissionBinaryLower.GZ47256Big
import ProximityPrize.SubmissionBinaryLower.G49256BigK4
import ProximityPrize.SubmissionBinaryLower.G48256FourK2
import ProximityPrize.SubmissionBinaryLower.G48256FourK3
import ProximityPrize.SubmissionBinaryLower.G451024One
import ProximityPrize.SubmissionBinaryLower.G481024OneK2
import ProximityPrize.SubmissionBinaryLower.G48512TwoK1
import ProximityPrize.SubmissionBinaryLower.G4816BigK0
import ProximityPrize.SubmissionBinaryLower.G48Book32Mid
import ProximityPrize.SubmissionBinaryLower.G48Book32Big
import ProximityPrize.SubmissionBinaryLower.G48Book64Big
import ProximityPrize.SubmissionBinaryLower.G48Book128Mid
import ProximityPrize.SubmissionBinaryLower.G48Book256Three
import ProximityPrize.SubmissionBinaryLower.G48Book512One
set_option linter.all false






























set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
section
theorem branch128Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=128) (b1:4608≤ degY):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 128 ⟨32969,41148,20139,21518,74100,1132,2221,0,0,0,88549,114738,61630,0,1436⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48128BigK2
 simp only[Weight.score] at paid0
 have paid1:=all 128 ⟨108341,138668,66072,72457,247000,2774,6585,0,0,0,494000,647148,323570,0,5125⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48128BigK4
 simp only[Weight.score] at paid1
 have paid2:=all 128 ⟨108132,138873,66621,72952,247000,4030,6933,0,0,0,296604,372150,87692,0,5025⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49128BigK4
 simp only[Weight.score] at paid2
 have level:128≤ H:=by clear * - hh;omega
 have b0:4*zDen+256≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:43681099008+20738*zDen+132556*degY+177098*nThree+123260*nOne≤32969*(degK-4*db-2*dt)+82296*(degU-db-dt)+40278*(degR-db)+229476*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:290519740928+112520*zDen+877601*degY+1976000*nThree+1294280*nOne≤216682*(degK-4*db-2*dt)+554672*(degU-db-dt)+264288*(degR-db)+2588592*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:292709345792+120072*zDen+878445*degY+1186416*nThree+350768*nOne≤216264*(degK-4*db-2*dt)+555492*(degU-db-dt)+266484*(degR-db)+1488600*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  exact .c6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
 ·rw[max_eq_right cut] at hs41
  have q0:43681099008-48190*zDen+132556*degY+177098*nThree+123260*nOne≤50201*(degK-4*db-2*dt)+47832*(degU-db-dt)+5814*(degR-db)+229476*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:290519740928-379480*zDen+877601*degY+1976000*nThree+1294280*nOne≤339682*(degK-4*db-2*dt)+308672*(degU-db-dt)+18288*(degR-db)+2588592*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:292709345792-362328*zDen+878445*degY+1186416*nThree+350768*nOne≤336864*(degK-4*db-2*dt)+314292*(degU-db-dt)+25284*(degR-db)+1488600*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  exact .c6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
end
section
theorem branch256One {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=256) (b1:degY=512) (b2:zDen=0) (cm:joint≤1):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10884,13847,6756,7316,24700,568,696,0,0,0,49400,50428,32357,49400,506⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256One
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨108700,138331,67562,73295,247000,5672,6958,0,0,0,297175,552030,252764,335124,5054⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256OneK3
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨10884,13847,6756,7316,24700,568,696,0,0,0,29760,18050,-7696,49006,506⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49256OneK3
 simp only[Weight.score] at paid2
 have level:256≤ H:=by clear * - hh;omega
 have b0:4*zDen+512≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:14755819024+5756*zDen+43803*degY+98800*nThree+64714*nOne≤10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+100856*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:147702161880+58102*zDen+438097*degY+594350*nThree+505528*nOne≤108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1104060*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:14755819812+5756*zDen+43803*degY+59520*nThree-15392*nOne≤10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+36100*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  exact .c7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
 ·rw[max_eq_right cut] at hs41
  have q0:14755819024-18532*zDen+43803*degY+98800*nThree+64714*nOne≤16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+100856*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:147702161880-184490*zDen+438097*degY+594350*nThree+505528*nOne≤169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1104060*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:14755819812-18532*zDen+43803*degY+59520*nThree-15392*nOne≤16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+36100*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  exact .c7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
end
section
theorem branch256Five {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=256) (b1:degY=2560) (b2:zDen=512) (cm:joint≤1600):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Five
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨108216,138793,67019,73433,247000,4646,7182,0,0,0,297175,552016,252774,97384,4968⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FiveK4
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨32533,41628,20194,22007,74100,1587,2146,0,0,0,89210,84174,0,64087,1496⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FiveK5
 simp only[Weight.score] at paid2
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
  exact .c11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
 ·rw[max_eq_right cut] at hs41
  have q0:7328129088-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:146966644736-175508*zDen+439513*degY+594350*nThree+505548*nOne≤167832*(degK-4*db-2*dt)+158354*(degU-db-dt)+14806*(degR-db)+1104032*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:88093952256-106824*zDen+263397*degY+356840*nThree≤100970*(degK-4*db-2*dt)+94704*(degU-db-dt)+8968*(degR-db)+336696*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  exact .c11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
end
section
theorem branch256Two {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=256) (b1:degY=1024) (b2:zDen=0) (cm:joint≤128):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Two
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨108700,138331,67562,73295,247000,5672,6958,0,0,0,274251,595702,297861,335124,5054⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256TwoK1
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,29743,17618,-9757,31799,503⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256TwoK2
 simp only[Weight.score] at paid2
 have level:256≤ H:=by clear * - hh;omega
 have b0:4*zDen+512≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:7374937216+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:147617040384+58102*zDen+438097*degY+548502*nThree+595722*nOne≤108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1191404*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:7374937216+2942*zDen+21917*degY+29743*nThree-9757*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  exact .c8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
 ·rw[max_eq_right cut] at hs41
  have q0:7374937216-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:147617040384-184490*zDen+438097*degY+548502*nThree+595722*nOne≤169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1191404*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:7374937216-9130*zDen+21917*degY+29743*nThree-9757*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  exact .c8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
end
section
theorem branch64Mid {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=64) (b1:degY≤8320) (cm:3*joint≤8448+degY):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 64 ⟨10541,14190,7127,7063,17266,912,662,0,0,0,49400,50428,32357,24314,493⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4564Mid
 simp only[Weight.score] at paid0
 have paid1:=all 64 ⟨108515,138516,69676,72641,172322,9018,6644,0,0,0,297174,551762,252416,241147,5121⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4864MidK3
 simp only[Weight.score] at paid1
 have paid2:=all 64 ⟨10537,14172,7123,7078,17265,912,662,0,0,0,29760,18028,-7696,24309,493⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4964MidK4
 simp only[Weight.score] at paid2
 have level:64≤ H:=by clear * - hh;omega
 have b0:4*zDen+128≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:88454650368+35100*zDen+76141*degY+592800*nThree+388284*nOne≤63246*(degK-4*db-2*dt)+170280*(degU-db-dt)+85524*(degR-db)+605136*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:887237406720+309096*zDen+753599*degY+3566088*nThree+3028992*nOne≤651090*(degK-4*db-2*dt)+1662192*(degU-db-dt)+836112*(degR-db)+6621144*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:29508008448+11744*zDen+25383*degY+119040*nThree-30784*nOne≤21074*(degK-4*db-2*dt)+56688*(degU-db-dt)+28492*(degR-db)+72112*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  exact .c3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
 ·rw[max_eq_right cut] at hs41
  have q0:88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne≤98742*(degK-4*db-2*dt)+99288*(degU-db-dt)+14532*(degR-db)+605136*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:887237406720-1165752*zDen+753599*degY+3566088*nThree+3028992*nOne≤1019802*(degK-4*db-2*dt)+924768*(degU-db-dt)+98688*(degR-db)+6621144*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:29508008448-35584*zDen+25383*degY+119040*nThree-30784*nOne≤32906*(degK-4*db-2*dt)+33024*(degU-db-dt)+4828*(degR-db)+72112*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  exact .c3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
end
section
theorem branch512Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=512∨1024≤ H) (b1:3072≤ degY):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 0 ⟨10857,13874,6677,7296,24700,420,694,0,0,0,49400,50428,32357,0,505⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45512Big
 simp only[Weight.score] at paid0
 have paid1:=all 0 ⟨32561,41556,20061,21963,74100,1309,2092,0,0,0,89152,165634,75852,0,1512⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48512BigK4
 simp only[Weight.score] at paid1
 have paid2:=all 0 ⟨10857,13874,6677,7296,24700,420,694,0,0,0,29744,17549,-9834,0,505⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48512BigK5
 simp only[Weight.score] at paid2
 have level:512≤ H:=by clear * - hh;omega
 have b0:4*zDen+1024≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:29304926208+11792*zDen+87775*degY+197600*nThree+129428*nOne≤21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+201712*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:88135000064+35852*zDen+263339*degY+356608*nThree+303408*nOne≤65122*(degK-4*db-2*dt)+166224*(degU-db-dt)+80244*(degR-db)+662536*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:29304926208+11792*zDen+87775*degY+118976*nThree-39336*nOne≤21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+70196*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  exact .c16m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
 ·rw[max_eq_right cut] at hs41
  have q0:29304926208-36688*zDen+87775*degY+197600*nThree+129428*nOne≤33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+201712*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:88135000064-109300*zDen+263339*degY+356608*nThree+303408*nOne≤101410*(degK-4*db-2*dt)+93648*(degU-db-dt)+7668*(degR-db)+662536*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:29304926208-36688*zDen+87775*degY+118976*nThree-39336*nOne≤33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+70196*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  exact .c16m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
end
section
theorem branch256Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=256) (b1:3072≤ degY):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10811,13906,6694,7288,24700,444,698,0,0,0,47456,51814,32357,0,501⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Big
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨21628,27775,13355,14674,49400,891,1435,0,0,0,54850,119137,59572,0,993⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validGZ47256Big
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨10813,13918,6698,7274,24700,443,695,0,0,0,29760,18050,-7696,0,502⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49256BigK4
 simp only[Weight.score] at paid2
 have level:256≤ H:=by clear * - hh;omega
 have b0:4*zDen+512≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne≤21622*(degK-4*db-2*dt)+55624*(degU-db-dt)+26776*(degR-db)+207256*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:14695635712+6285*zDen+43964*degY+54850*nThree+59572*nOne≤10814*(degK-4*db-2*dt)+27775*(degU-db-dt)+13355*(degR-db)+119137*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:29302119424+11948*zDen+87815*degY+119040*nThree-30784*nOne≤21626*(degK-4*db-2*dt)+55672*(degU-db-dt)+26792*(degR-db)+72200*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  exact .c12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
 ·rw[max_eq_right cut] at hs41
  have q0:29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne≤33646*(degK-4*db-2*dt)+31576*(degU-db-dt)+2728*(degR-db)+207256*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:14695635712-17547*zDen+43964*degY+54850*nThree+59572*nOne≤16772*(degK-4*db-2*dt)+15859*(degU-db-dt)+1439*(degR-db)+119137*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:29302119424-36244*zDen+87815*degY+119040*nThree-30784*nOne≤33674*(degK-4*db-2*dt)+31576*(degU-db-dt)+2696*(degR-db)+72200*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  exact .c12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
end
section
theorem branch256Four {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=256) (b1:degY=2048) (cm:joint≤880):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Four
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨32504,41627,20178,22032,74100,1567,2157,0,0,0,89152,165627,75825,58429,1492⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FourK2
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,29743,17618,-9757,31799,503⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256FourK3
 simp only[Weight.score] at paid2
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
  exact .c10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
 ·rw[max_eq_right cut] at hs41
  have q0:7351024368-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:88317324608-105988*zDen+263501*degY+356608*nThree+303300*nOne≤100816*(degK-4*db-2*dt)+94892*(degU-db-dt)+9096*(degR-db)+662508*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:7351024368-9130*zDen+21917*degY+29743*nThree-9757*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  exact .c10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
end
section
theorem branch1024One {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=1024) (b1:degY=2048) (b2:zDen=0) (cm:joint≤1):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 1024 ⟨10872,13837,6706,7337,24700,482,702,0,0,0,49400,50406,32357,49400,504⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG451024One
 simp only[Weight.score] at paid0
 have paid1:=all 1024 ⟨10872,13837,6706,7337,24700,482,702,0,0,0,29760,38535,12811,35149,504⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG481024OneK2
 simp only[Weight.score] at paid1
 have level:1024≤ H:=by clear * - hh;omega
 have b0:4*zDen+2048≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:14726491664+5954*zDen+43867*degY+98800*nThree+64714*nOne≤10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+100812*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14726520166+5954*zDen+43867*degY+59520*nThree+25622*nOne≤10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+77070*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  exact .c15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1)
 ·rw[max_eq_right cut] at hs41
  have q0:14726491664-18238*zDen+43867*degY+98800*nThree+64714*nOne≤16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+100812*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14726520166-18238*zDen+43867*degY+59520*nThree+25622*nOne≤16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+77070*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  exact .c15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1)
end
section
theorem branch512Two {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=512) (b1:degY=2048) (b2:zDen=0) (cm:joint≤256):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,49400,50414,32357,49400,498⟩ (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG45512Two
 simp only[Weight.score] at paid0
 have paid1:=all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,29760,38543,12811,49400,498⟩ (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG48512TwoK1
 simp only[Weight.score] at paid1
 have level:512≤ H:=by clear * - hh;omega
 have b0:4*zDen+1024≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:14725769216+6202*zDen+43917*degY+98800*nThree+64714*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+100828*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14725769216+6202*zDen+43917*degY+59520*nThree+25622*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+77086*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  exact .c14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1)
 ·rw[max_eq_right cut] at hs41
  have q0:14725769216-17702*zDen+43917*degY+98800*nThree+64714*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+100828*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:14725769216-17702*zDen+43917*degY+59520*nThree+25622*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+77086*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  exact .c14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1)
end
section
theorem branch16Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
  (minY:4*zDen+2*H≤ degY)
  (hh:H=16):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 16 ⟨10208,14523,7114,7473,8330,1342,1003,0,0,0,29516,64480,32357,0,387⟩ (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4816BigK0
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
theorem rowMove48_of_scores (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
  (db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold:ℤ)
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
  (caps:B6444Jet.Caps46 H zDen degY joint)
  (zscore:d=.z→0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C≤ P.B →
   Valid45 t' gSpec45 P→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S):
  GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree:=by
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
 ·exact branch16Big hk hc hl hi hs41 all minY hh
 ·by_cases dy:degY≤15104
  ·have cm:=caps.level32 hh dy
   exact branch32Mid hk hc hl hi hs41 all minY hh dy cm
  have dy:15104≤ degY:=le_of_not_ge dy
  exact branch32Big hk hc hl hi hs41 all minY hh dy
 ·rcases caps.level64_46 hh with ⟨dy,cm⟩|dy
  ·exact branch64Mid hk hc hl hi hs41 all minY hh dy cm
  ·exact branch64Big hk hc hl hi hs41 all minY hh dy
 ·rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
  ·exact branch128Mid hk hc hl hi hs41 all minY hh dy cm
  ·exact branch128Big hk hc hl hi hs41 all minY hh dy
 ·rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
  ·exact branch256One hk hc hl hi hs41 all minY hh dy zz cm
  ·exact branch256Two hk hc hl hi hs41 all minY hh dy zz cm
  ·exact branch256Three hk hc hl hi hs41 all minY hh dy zz cm
  ·exact branch256Four hk hc hl hi hs41 all minY hh dy cm
  ·exact branch256Five hk hc hl hi hs41 all minY hh dy zz cm
  ·exact branch256Big hk hc hl hi hs41 all minY hh dy
 ·rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
  ·exact branch512One hk hc hl hi hs41 all minY hh dy zz cm
  ·exact branch512Two hk hc hl hi hs41 all minY hh dy zz cm
  ·exact branch1024One hk hc hl hi hs41 all minY hh dy zz cm
  ·exact branch512Big hk hc hl hi hs41 all minY hg dy
theorem row48_of_scores (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
  (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold:ℤ)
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
  (caps:B6444Jet.Caps46 H zDen degY joint)
  (zscore:d=.z→0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
  (all: ∀ (t':ℤ) (P:Weight),Range43 t' H→(t'= -512→zDen=0)→P.V=0 →
   Valid45 t' gSpec45 P→0≤ P.score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S):
  Grows48 degR zDen degK degU degY nLow nOne nThree:=by
 refine rowMove48_of_scores t d k 0 0 H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold
  hk hc hl hx hv hi hzz hs41 h skip41 range hrange minY caps zscore ?_
 intro t' P rg zr nv _ val
 simpa only [mul_zero,sub_zero,add_zero] using all t' P rg zr nv val
