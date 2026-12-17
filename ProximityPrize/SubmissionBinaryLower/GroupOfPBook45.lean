import ProximityPrize.SubmissionBinaryLower.PE52WeightP
import ProximityPrize.SubmissionBinaryLower.PE51P
import ProximityPrize.SubmissionBinaryLower.PE51PSmall
import ProximityPrize.SubmissionBinaryLower.BlockQ50P128Mid
import ProximityPrize.SubmissionBinaryLower.BlockQ50P128Mid
import ProximityPrize.SubmissionBinaryLower.BlockQ50P128Mid
import ProximityPrize.SubmissionBinaryLower.BlockQ50P128Mid
import ProximityPrize.SubmissionBinaryLower.BlockQ50P128Mid
import ProximityPrize.SubmissionBinaryLower.BlockQ50P256Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50P256Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50P256Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50P256Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50P256Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50P512Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50P512Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50P512Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50P512Big
import ProximityPrize.SubmissionBinaryLower.PE49P16BigR0
import ProximityPrize.SubmissionBinaryLower.PEEnvelope49
import ProximityPrize.SubmissionBinaryLower.BlockPE50P256FourR0
import ProximityPrize.SubmissionBinaryLower.PE49P32BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P32BigR1
import ProximityPrize.SubmissionBinaryLower.PE48P32BigR2
import ProximityPrize.SubmissionBinaryLower.PE49P32BigR3
import ProximityPrize.SubmissionBinaryLower.BlockPE50P256FourR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50P256FourR0
import ProximityPrize.SubmissionBinaryLower.PE49P128MidR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50P256FourR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50P256FourR0
import ProximityPrize.SubmissionBinaryLower.PE49P128BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P128BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P128BigR1
import ProximityPrize.SubmissionBinaryLower.PE49P256OneR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50P256FourR0
import ProximityPrize.SubmissionBinaryLower.PE49P256ThreeR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50P256FourR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50P512BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P256BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P512OneR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50P512BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P1024OneR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50P512BigR0
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

theorem rowP45_of_scores (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
    (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold:ℤ)
    (db dt back:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
    (hk:2*K=degK)
    (hc:4*c≤4*zDen+degY)
    (hl:Λ ≤ -H)
    (hx:4*xT≤8*zDen+degY)
    (hv:V≤FifthJet.Price d zDen degY)
    (hi:low≤nLow)
    (hzz:0≤zDen)
    (hs41:4*S≤24*(8*zDen+(degY-4*zDen))+8*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (h:Retained43 t d k→0≤(table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint Sold)
    (skip41:t≠.h16→d≠.z→k=.skip→572*524288-32*zDen+300*degY+1164*nThree+0*nOne≤194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
    (minY:4*zDen+2*H≤ degY)
    (caps:B6444Jet.Caps46 H zDen degY joint)
    (zscore:d=.z→0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1184*nThree+2591*low-1296*nOne)
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0 →
      ValidP50 t' pSpec45 P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back):
    Prows45 degR zDen degK degU degY nLow nOne nThree ∨
    PERows49 db dt back degR zDen degK degU degY nLow nOne nThree:=by
  have hH:16≤ H:=by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta:4*zDen+32≤degY:=by linarith only [hH,minY]
  by_cases hh:H=16
  · have paid:=all 16 ⟨10603,14130,5188,9480,7667,3272,1012,0,0,0,29516,64746,32357,0,182⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P16BigR0.fee50 (by decide)
    simp only [Weight.score] at paid
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have am:30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne≤21206*degK+56520*degU+20752*degR+258984*nLow:=by linarith only [hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.p16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
    · rw [max_eq_right cut] at hs41
      have am:30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne≤24118*degK+50696*degU+14928*degR+258984*nLow:=by linarith only [hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.p16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
  have h32:32≤ H:=by
    clear * - range hh
    cases t <;> simp only [Window.bound] at range <;> omega
  have sizes:H=32∨H=64∨H=128∨H=256∨H=512∨1024≤ H:=by
    clear * - range h32 hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44:(H=512∨1024≤ H) →
      (H=512∧degY=1024∧zDen=0∧joint≤1) ∨
      (H=512∧degY=2048∧zDen=0∧joint≤256) ∨
      (H=1024∧degY=2048∧zDen=0∧joint≤1)∨3072≤ degY:=by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have:=caps.level512 hh
      omega
    by_cases h:H=1024
    · have:=caps.level1024 h
      omega
    have:=caps.pow (by omega)
    omega
  rcases sizes with hh|hh|hh|hh|hg
  · rcases caps.level32_50 hh with ⟨dy,cm⟩|dy
    · have paid0:=all 32 ⟨11285,13476,4681,10029,23816,3586,1021,0,0,0,39484,43982,19221,48517,200⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE50P32MidR0.fee50 (by decide)
      have paid52:=all 32 ⟨45,60,16,46,68,18,4,0,0,0,90,142,0,111,1⟩ 1 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePay52p_32_32C (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all 32 ⟨45,60,16,46,72,18,4,0,0,0,14,142,-57,115,1⟩ 2 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePricep32 (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 32 ⟨3185,9276,0,7482,12350,2164,984,0,0,0,0,62049,0,18759,121⟩ 1368 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P32Mid (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+64≤degY:=by linarith only [minY,hh]
      have b1:degY≤15744:=by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:89169374080+75888*zDen+66566*degY+473808*nThree+230652*nOne≤67710*(degK-4*db-2*dt)+161712*(degU-db-dt)+56172*(degR-db)+527784*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:45766824960+28968*zDen+57960*degY+0*nThree+0*nOne≤19110*(degK-4*db-2*dt)+111312*(degU-db-dt)+0*(degR-db)+744588*nLow+16416*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:191032064+996*db+630*dt+120*zDen+139*degY+84*nThree≤12*back+96*degR+135*degK+360*degU+852*nLow+342*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:63723776+332*db+210*dt+40*zDen+41*degY+180*nThree≤2*back+32*degR+45*degK+120*degU+284*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep0m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:89169374080+37488*zDen+66566*degY+473808*nThree+230652*nOne≤77310*(degK-4*db-2*dt)+142512*(degU-db-dt)+36972*(degR-db)+527784*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:45766824960+5736*zDen+57960*degY+0*nThree+0*nOne≤24918*(degK-4*db-2*dt)+99696*(degU-db-dt)-11616*(degR-db)+744588*nLow+16416*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:191032064+996*db+630*dt+24*zDen+139*degY+84*nThree≤12*back+48*degR+159*degK+312*degU+852*nLow+342*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:63723776+332*db+210*dt+8*zDen+41*degY+180*nThree≤2*back+16*degR+53*degK+104*degU+284*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep0m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    have paid0:=all 32 ⟨31785,42376,13518,27485,74100,12716,1581,0,0,0,89176,163514,71158,0,707⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P32BigR0.fee50 (by decide)
    have paid52:=all 32 ⟨40,62,15,42,100,18,3,0,0,0,121,147,0,0,1⟩ 1 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePay52p_32_32L (by decide)
    simp only [Weight.score] at paid52
    have paidQ:=all 32 ⟨10174,14541,4232,9499,24700,4371,556,0,0,0,29175,34638,0,0,243⟩ 213 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P32Big (by decide)
    have paid1:=all 32 ⟨10650,14083,4431,9221,24700,4188,565,0,0,0,29749,34749,6383,0,233⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P32BigR1.fee50 (by decide)
    have paid2:=all 32 ⟨107202,139858,43121,93418,247000,41171,6208,0,0,0,295165,570576,323515,0,2288⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE48P32BigR2.fee50 (by decide)
    have paid3:=all 32 ⟨100867,146194,46312,89146,247000,34981,7719,0,0,0,494000,644768,322378,0,1944⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P32BigR3.fee50 (by decide)
    simp only [Weight.score] at paid0 paid1 paid2 paid3 paidQ
    have b0:4*zDen+64≤degY:=by linarith only [minY,hh]
    have b1:15808≤degY:=by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount0:85989725824+45276*zDen+266716*degY+356704*nThree+284632*nOne≤63570*(degK-4*db-2*dt)+169504*(degU-db-dt)+54072*(degR-db)+654056*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      have amount1:28630391424+15488*zDen+89020*degY+118996*nThree+25532*nOne≤21300*(degK-4*db-2*dt)+56332*(degU-db-dt)+17724*(degR-db)+138996*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
      have amount2:286343831552+161824*zDen+891917*degY+1180660*nThree+1294060*nOne≤214404*(degK-4*db-2*dt)+559432*(degU-db-dt)+172484*(degR-db)+2282304*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
      have amount3:284077003648+215284*zDen+906363*degY+1976000*nThree+1289512*nOne≤201734*(degK-4*db-2*dt)+584776*(degU-db-dt)+185248*(degR-db)+2579072*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid3,dbn,dtn,hs41,hh]
      have amountQ:28796065280+14112*zDen+88597*degY+116700*nThree+0*nOne≤20348*(degK-4*db-2*dt)+58164*(degU-db-dt)+16928*(degR-db)+138552*nLow+852*back:=by
        linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
      have amount52:59769024+314*db+204*dt+30*zDen+179*degY+242*nThree≤2*back+30*degR+40*degK+124*degU+294*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
      exact .inr (.pep1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2) (by exact_mod_cast amount3) (by exact_mod_cast amountQ) (by exact_mod_cast amount52))
    · rw [max_eq_right cut] at hs41
      have amount0:85989725824+28*zDen+266716*degY+356704*nThree+284632*nOne≤74882*(degK-4*db-2*dt)+146880*(degU-db-dt)+31448*(degR-db)+654056*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      have amount1:28630391424+576*zDen+89020*degY+118996*nThree+25532*nOne≤25028*(degK-4*db-2*dt)+48876*(degU-db-dt)+10268*(degR-db)+138996*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
      have amount2:286343831552+15392*zDen+891917*degY+1180660*nThree+1294060*nOne≤251012*(degK-4*db-2*dt)+486216*(degU-db-dt)+99268*(degR-db)+2282304*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
      have amount3:284077003648+90868*zDen+906363*degY+1976000*nThree+1289512*nOne≤232838*(degK-4*db-2*dt)+522568*(degU-db-dt)+123040*(degR-db)+2579072*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid3,dbn,dtn,hs41,hh]
      have amountQ:28796065280-1440*zDen+88597*degY+116700*nThree+0*nOne≤24236*(degK-4*db-2*dt)+50388*(degU-db-dt)+9152*(degR-db)+138552*nLow+852*back:=by
        linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
      have amount52:59769024+314*db+204*dt+179*degY+242*nThree≤2*back+14*degR+2*zDen+48*degK+108*degU+294*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
      exact .inr (.pep1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2) (by exact_mod_cast amount3) (by exact_mod_cast amountQ) (by exact_mod_cast amount52))
  · by_cases dy:degY≤8320∧3*joint≤8448+degY
    · obtain ⟨dy,cm⟩:=dy
      have paid0:=all 64 ⟨111819,135214,45437,97363,168442,43269,6317,0,0,0,385997,439246,192213,258203,2404⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE50P64MidR0.fee50 (by decide)
      have paid52:=all 64 ⟨30,60,7,46,42,18,4,0,0,0,0,175,-2,55,1⟩ 2 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePay52p_64_64C (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all 64 ⟨23,56,5,42,0,18,3,0,0,0,0,183,-28,1,1⟩ 5 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePricep64C (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 64 ⟨3168,9293,0,7359,12350,2344,877,0,0,0,0,40427,0,21588,131⟩ 866 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P64Mid (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+128≤degY:=by linarith only [minY,hh]
      have b1:degY≤8320:=by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:889699572480+502020*zDen+685597*degY+4631964*nThree+2306556*nOne≤670914*(degK-4*db-2*dt)+1622568*(degU-db-dt)+545244*(degR-db)+5270952*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:45569996544+22452*zDen+45384*degY+0*nThree+0*nOne≤19008*(degK-4*db-2*dt)+111516*(degU-db-dt)+0*(degR-db)+485124*nLow+10392*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:147833472+642*db+474*dt+30*zDen≤30*back+30*degR+69*degK+336*degU+65*degY+1098*nLow+168*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:165795840+762*db+540*dt+66*zDen+79*degY≤12*back+42*degR+90*degK+360*degU+1050*nLow+12*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:889699572480+40452*zDen+685597*degY+4631964*nThree+2306556*nOne≤786306*(degK-4*db-2*dt)+1391784*(degU-db-dt)+314460*(degR-db)+5270952*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:45569996544-2700*zDen+45384*degY+0*nThree+0*nOne≤25296*(degK-4*db-2*dt)+98940*(degU-db-dt)-12576*(degR-db)+485124*nLow+10392*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:147833472+642*db+474*dt+18*degR≤30*back+66*zDen+93*degK+288*degU+65*degY+1098*nLow+168*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:165795840+762*db+540*dt+6*degR+79*degY≤12*back+30*zDen+114*degK+312*degU+1050*nLow+12*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    have dy:65536+zDen≤8*degY:=(caps.level64_46 hh).resolve_left dy
    have paid0:=all 64 ⟨110460,136557,42453,96200,247000,42729,6249,0,0,0,392063,445722,198705,0,2374⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE50P64BigR0.fee50 (by decide)
    have paid52:=all 64 ⟨358,573,99,432,920,180,33,0,0,0,577,1545,142,0,10⟩ 12 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePay52p_64_64L (by decide)
    simp only [Weight.score] at paid52
    have paid51:=all 64 ⟨180,284,56,209,459,90,14,1,0,0,0,789,75,0,5⟩ 11 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePricep64L (by decide)
    simp only [Weight.score] at paid51
    have paidQ:=all 64 ⟨9138,15593,2036,12024,24700,4549,1115,0,0,0,0,43640,0,0,253⟩ 755 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P64Big (by decide)
    simp only [Weight.score] at paid0 paidQ
    have b0:4*zDen+128≤degY:=by linarith only [minY,hh]
    have b1:65536+zDen≤8*degY:=by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount0:290778016000+155792*zDen+888295*degY+1568252*nThree+794820*nOne≤220920*(degK-4*db-2*dt)+546228*(degU-db-dt)+169812*(degR-db)+1782888*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      have amountQ:29486242560+13756*zDen+88179*degY+0*nThree+0*nOne≤18276*(degK-4*db-2*dt)+62372*(degU-db-dt)+8144*(degR-db)+174560*nLow+3020*back:=by
        linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
      have amount51:555748864+2800*db+1856*dt+212*zDen+1625*degY+300*nOne≤44*back+224*degR+360*degK+1136*degU+3156*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh]
      have amount52:556798080+2776*db+1862*dt+222*zDen+1630*degY+284*nOne+1154*nThree≤24*back+198*degR+358*degK+1146*degU+3090*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
      exact .inr (.pep3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · rw [max_eq_right cut] at hs41
      have amount0:290778016000+3856*zDen+888295*degY+1568252*nThree+794820*nOne≤258904*(degK-4*db-2*dt)+470260*(degU-db-dt)+93844*(degR-db)+1782888*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      have amountQ:29486242560-2436*zDen+88179*degY+0*nThree+0*nOne≤22324*(degK-4*db-2*dt)+54276*(degU-db-dt)+48*(degR-db)+174560*nLow+3020*back:=by
        linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
      have amount51:555748864+2800*db+1856*dt+1625*degY+300*nOne≤44*back+64*degR+108*zDen+440*degK+976*degU+3156*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh]
      have amount52:556798080+2776*db+1862*dt+1630*degY+284*nOne+1154*nThree≤24*back+38*degR+98*zDen+438*degK+986*degU+3090*nLow:=by
        linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
      exact .inr (.pep3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
  · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
    · have paid0:=all 128 ⟨1137461,1332556,420955,991123,2470000,438964,64882,0,0,0,3849875,3847121,1377104,2787499,24387⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P128MidR0.fee50 (by decide)
      have paid52:=all 128 ⟨29,60,6,46,43,18,4,0,0,0,98,131,0,0,1⟩ 2 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePay52p_128_128 (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all 128 ⟨13,57,0,42,50,18,3,0,0,0,94,55,9,0,1⟩ 7 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePricep128 (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 128 ⟨17163,32348,3521,25237,19927,9001,2573,0,0,0,29472,90067,0,0,501⟩ 1613 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P128Mid (by decide)
      have paid1:=all 128 ⟨34172,40029,12627,29679,74100,13177,1943,0,0,0,148200,274655,162179,115285,733⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE50P128MidR1.fee50 (by decide)
      have paid2:=all 128 ⟨113609245,133390856,42377375,99239731,247000000,43108240,6848180,0,0,0,295165000,570570100,323569999,280366002,2394903⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE50P128MidR2.fee50 (by decide)
      simp only [Weight.score] at paid0 paid1 paid2 paidQ
      have b0:4*zDen+256≤degY:=by linarith only [minY,hh]
      have b1:degY≤4352:=by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:295658092316000+155130400*zDen+227725036*degY+1539950000*nThree+550841600*nOne≤227492200*(degK-4*db-2*dt)+533022400*(degU-db-dt)+168382000*(degR-db)+1538848400*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amount1:8852481712800+4614800*zDen-644160*degY+59280000*nThree+64871600*nOne≤6834400*(degK-4*db-2*dt)+16011600*(degU-db-dt)+5050800*(degR-db)+109862000*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh,cm]
        have amount2:29651387382683200+16412477600*zDen+22575032328*degY+118066000000*nThree+129427999600*nOne≤22721849000*(degK-4*db-2*dt)+53356342400*(degU-db-dt)+16950950000*(degR-db)+228228040000*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh,cm]
        have amountQ:6031121459200+3093200*zDen+5868300*degY+11788800*nThree+0*nOne≤3432600*(degK-4*db-2*dt)+12939200*(degU-db-dt)+1408400*(degR-db)+36026800*nLow+645200*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44040960+166*db+140*dt+79*degY+18*nOne+188*nThree≤14*back+13*degK+114*degU+110*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:54526976+248*db+178*dt+20*zDen+65*degY+196*nThree≤4*back+12*degR+29*degK+120*degU+262*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:295658092316000-946400*zDen+227725036*degY+1539950000*nThree+550841600*nOne≤266511400*(degK-4*db-2*dt)+454984000*(degU-db-dt)+90343600*(degR-db)+1538848400*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amount1:8852481712800-76400*zDen-644160*degY+59280000*nThree+64871600*nOne≤8007200*(degK-4*db-2*dt)+13666000*(degU-db-dt)+2705200*(degR-db)+109862000*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh,cm]
        have amount2:29651387382683200+1085098400*zDen+22575032328*degY+118066000000*nThree+129427999600*nOne≤26553693800*(degK-4*db-2*dt)+45692652800*(degU-db-dt)+9287260400*(degR-db)+228228040000*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh,cm]
        have amountQ:6031121459200-113200*zDen+5868300*degY+11788800*nThree+0*nOne≤4234200*(degK-4*db-2*dt)+11336000*(degU-db-dt)-194800*(degR-db)+36026800*nLow+645200*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44040960+166*db+140*dt+16*degR+79*degY+18*nOne+188*nThree≤14*back+32*zDen+21*degK+98*degU+110*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:54526976+248*db+178*dt+4*degR+65*degY+196*nThree≤4*back+12*zDen+37*degK+104*degU+262*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · have paid0:=all 128 ⟨33743,40418,12573,29372,74100,12932,1963,0,0,0,88979,105568,20783,0,719⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P128BigR0.fee50 (by decide)
      have paid52:=all 128 ⟨29,60,6,46,43,18,4,0,0,0,98,131,0,0,1⟩ 2 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePay52p_128_128 (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all 128 ⟨13,57,0,42,50,18,3,0,0,0,94,55,9,0,1⟩ 7 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl pePricep128 (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 128 ⟨3355,9026,0,7177,12350,2338,825,0,0,0,15495,32079,0,0,130⟩ 668 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P128Big (by decide)
      have paid1:=all 128 ⟨110460,136557,42453,96200,247000,42729,6249,0,0,0,494000,645616,322815,0,2374⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE48P128BigR0.fee50 (by decide)
      have paid2:=all 128 ⟨112594,134439,41624,98253,247000,42923,6683,0,0,0,295165,561522,314489,0,2385⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE48P128BigR1.fee50 (by decide)
      simp only [Weight.score] at paid0 paid1 paid2 paidQ
      have b0:4*zDen+256≤degY:=by linarith only [minY,hh]
      have b1:4608≤degY:=by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:87966045696+47028*zDen+266212*degY+355916*nThree+83132*nOne≤67486*(degK-4*db-2*dt)+161672*(degU-db-dt)+50292*(degR-db)+422272*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amount1:290779615744+155792*zDen+888295*degY+1976000*nThree+1291260*nOne≤220920*(degK-4*db-2*dt)+546228*(degU-db-dt)+169812*(degR-db)+2582464*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
        have amount2:293346752000+158856*zDen+887837*degY+1180660*nThree+1257956*nOne≤225188*(degK-4*db-2*dt)+537756*(degU-db-dt)+166496*(degR-db)+2246088*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
        have amountQ:15051682304+6876*zDen+43942*degY+61980*nThree+0*nOne≤6710*(degK-4*db-2*dt)+36104*(degU-db-dt)+0*(degR-db)+128316*nLow+2672*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
        have amount51:44040960+166*db+140*dt+79*degY+18*nOne+188*nThree≤14*back+13*degK+114*degU+110*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh]
        have amount52:54526976+248*db+178*dt+20*zDen+65*degY+196*nThree≤4*back+12*degR+29*degK+120*degU+262*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
        exact .inr (.pep5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:87966045696+1012*zDen+266212*degY+355916*nThree+83132*nOne≤78990*(degK-4*db-2*dt)+138664*(degU-db-dt)+27284*(degR-db)+422272*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amount1:290779615744+3856*zDen+888295*degY+1976000*nThree+1291260*nOne≤258904*(degK-4*db-2*dt)+470260*(degU-db-dt)+93844*(degR-db)+2582464*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
        have amount2:293346752000+6216*zDen+887837*degY+1180660*nThree+1257956*nOne≤263348*(degK-4*db-2*dt)+461436*(degU-db-dt)+90176*(degR-db)+2246088*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
        have amountQ:15051682304-1444*zDen+43942*degY+61980*nThree+0*nOne≤8790*(degK-4*db-2*dt)+31944*(degU-db-dt)-4160*(degR-db)+128316*nLow+2672*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
        have amount51:44040960+166*db+140*dt+16*degR+79*degY+18*nOne+188*nThree≤14*back+32*zDen+21*degK+98*degU+110*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh]
        have amount52:54526976+248*db+178*dt+4*degR+65*degY+196*nThree≤4*back+12*zDen+37*degK+104*degU+262*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
        exact .inr (.pep5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
  · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
    · have paid0:=all 256 ⟨113820,133241,42117,99194,247000,43696,6600,0,0,0,377985,432708,174266,478235,2428⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P256OneR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      simp only [Weight.score] at paid0
      have b0:4*zDen+512≤degY:=by linarith only [minY,hh]
      have b1:degY=512:=by exact dy
      have b2:zDen=0:=by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:296355491732+157372*zDen+886032*degY+1511940*nThree+697064*nOne≤227640*(degK-4*db-2*dt)+532964*(degU-db-dt)+168468*(degR-db)+1730832*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:296355491732+1980*zDen+886032*degY+1511940*nThree+697064*nOne≤266488*(degK-4*db-2*dt)+455268*(degU-db-dt)+90772*(degR-db)+1730832*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · have paid0:=all 256 ⟨11395,13338,4211,9906,24700,4370,660,0,0,0,39484,44333,19600,47824,243⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE50P256TwoR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 256 ⟨3291,9124,0,7248,12350,2329,850,0,0,0,0,30943,0,21442,130⟩ 643 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P256Two (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+512≤degY:=by linarith only [minY,hh]
      have b1:degY=1024:=by exact dy
      have b2:zDen=0:=by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:29581684736+15660*zDen+88598*degY+157936*nThree+78400*nOne≤22790*(degK-4*db-2*dt)+53352*(degU-db-dt)+16844*(degR-db)+177332*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15190049792+7196*zDen+43951*degY+0*nThree+0*nOne≤6582*(degK-4*db-2*dt)+36496*(degU-db-dt)+0*(degR-db)+123772*nLow+2572*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:29581684736+108*zDen+88598*degY+157936*nThree+78400*nOne≤26678*(degK-4*db-2*dt)+45576*(degU-db-dt)+9068*(degR-db)+177332*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15190049792-1124*zDen+43951*degY+0*nThree+0*nOne≤8662*(degK-4*db-2*dt)+32336*(degU-db-dt)-4160*(degR-db)+123772*nLow+2572*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · have paid0:=all 256 ⟨113042,133975,42683,98584,247000,43324,6597,0,0,0,371317,436039,177520,338283,2407⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P256ThreeR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      simp only [Weight.score] at paid0
      have b0:4*zDen+512≤degY:=by linarith only [minY,hh]
      have b1:degY=1536:=by exact dy
      have b2:zDen=256:=by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:295615623552+160700*zDen+886908*degY+1485268*nThree+710080*nOne≤226084*(degK-4*db-2*dt)+535900*(degU-db-dt)+170732*(degR-db)+1744156*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:295615623552+6652*zDen+886908*degY+1485268*nThree+710080*nOne≤264596*(degK-4*db-2*dt)+458876*(degU-db-dt)+93708*(degR-db)+1744156*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · have paid0:=all 256 ⟨11281,13428,4270,9844,24700,4284,678,0,0,0,39443,43930,19221,24700,238⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE50P256FourR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 256 ⟨3358,9057,0,7232,12350,2263,874,0,0,0,0,30408,0,3326,126⟩ 629 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P256Four (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+512≤degY:=by linarith only [minY,hh]
      have b1:degY=2048:=by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:29512953600+16472*zDen+88804*degY+157772*nThree+76884*nOne≤22562*(degK-4*db-2*dt)+53712*(degU-db-dt)+17080*(degR-db)+175720*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15155790720+7780*zDen+44113*degY+0*nThree+0*nOne≤6716*(degK-4*db-2*dt)+36228*(degU-db-dt)+0*(degR-db)+121632*nLow+2516*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep9m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:29512953600+1240*zDen+88804*degY+157772*nThree+76884*nOne≤26370*(degK-4*db-2*dt)+46096*(degU-db-dt)+9464*(degR-db)+175720*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15155790720-284*zDen+44113*degY+0*nThree+0*nOne≤8732*(degK-4*db-2*dt)+32196*(degU-db-dt)-4032*(degR-db)+121632*nLow+2516*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep9m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · have paid0:=all 256 ⟨11281,13428,4270,9844,24700,4284,678,0,0,0,39484,44016,19307,24700,238⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE50P256FiveR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 256 ⟨3369,9046,0,7221,12350,2263,871,0,0,0,0,30291,0,0,126⟩ 626 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P256Five (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+512≤degY:=by linarith only [minY,hh]
      have b1:degY=2560:=by exact dy
      have b2:zDen=512:=by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:29441817600+16472*zDen+88804*degY+157936*nThree+77228*nOne≤22562*(degK-4*db-2*dt)+53712*(degU-db-dt)+17080*(degR-db)+176064*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15144426496+7736*zDen+44113*degY+0*nThree+0*nOne≤6738*(degK-4*db-2*dt)+36184*(degU-db-dt)+0*(degR-db)+121164*nLow+2504*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:29441817600+1240*zDen+88804*degY+157936*nThree+77228*nOne≤26370*(degK-4*db-2*dt)+46096*(degU-db-dt)+9464*(degR-db)+176064*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15144426496-328*zDen+44113*degY+0*nThree+0*nOne≤8754*(degK-4*db-2*dt)+32152*(degU-db-dt)-4032*(degR-db)+121164*nLow+2504*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · have paid0:=all 256 ⟨112535,134526,42186,98252,247000,42667,6794,0,0,0,384103,439475,174826,0,2371⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P256BigR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 256 ⟨3369,9046,0,7221,12350,2263,871,0,0,0,0,30291,0,0,126⟩ 626 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P256Big (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+512≤degY:=by linarith only [minY,hh]
      have b1:3072≤degY:=by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:294526789632+163468*zDen+888429*degY+1536412*nThree+699304*nOne≤225070*(degK-4*db-2*dt)+538104*(degU-db-dt)+168744*(degR-db)+1757900*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amountQ:15144426496+7736*zDen+44113*degY+0*nThree+0*nOne≤6738*(degK-4*db-2*dt)+36184*(degU-db-dt)+0*(degR-db)+121164*nLow+2504*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
        have amount51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh]
        have amount52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
        exact .inr (.pep11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:294526789632+11724*zDen+888429*degY+1536412*nThree+699304*nOne≤263006*(degK-4*db-2*dt)+462232*(degU-db-dt)+92872*(degR-db)+1757900*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amountQ:15144426496-328*zDen+44113*degY+0*nThree+0*nOne≤8754*(degK-4*db-2*dt)+32152*(degU-db-dt)-4032*(degR-db)+121164*nLow+2504*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
        have amount51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh]
        have amount52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
        exact .inr (.pep11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
  · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
    · have paid0:=all (-512) ⟨33915,40246,12724,29591,74100,12790,2077,0,0,0,115726,133537,59273,148200,711⟩ 0 (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl validPE49P512OneR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all (-512) ⟨3354,9107,0,7215,12350,2290,864,0,0,0,0,29735,0,24700,128⟩ 613 (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl validQ50P512One (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+1024≤degY:=by linarith only [minY,hh]
      have b1:degY=1024:=by exact dy
      have b2:zDen=0:=by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:88744647776+49844*zDen+266546*degY+462904*nThree+237092*nOne≤67830*(degK-4*db-2*dt)+160984*(degU-db-dt)+50896*(degR-db)+534148*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15132622352+7412*zDen+44038*degY+0*nThree+0*nOne≤6708*(degK-4*db-2*dt)+36428*(degU-db-dt)+0*(degR-db)+118940*nLow+2452*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44043264+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100672512+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:88744647776+4340*zDen+266546*degY+462904*nThree+237092*nOne≤79206*(degK-4*db-2*dt)+138232*(degU-db-dt)+28144*(degR-db)+534148*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15132622352-780*zDen+44038*degY+0*nThree+0*nOne≤8756*(degK-4*db-2*dt)+32332*(degU-db-dt)-4096*(degR-db)+118940*nLow+2452*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44043264+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100672512+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · have paid0:=all (-512) ⟨11311,13422,4241,9857,24700,4264,693,0,0,0,41407,43954,19221,49400,237⟩ 0 (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl validPE50P512TwoR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all (-512) ⟨6630,18135,0,14509,24700,4579,1728,0,0,0,0,59314,0,49400,255⟩ 1225 (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl validQ50P512Two (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+1024≤degY:=by linarith only [minY,hh]
      have b1:degY=2048:=by exact dy
      have b2:zDen=0:=by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:29516482560+16584*zDen+88848*degY+165628*nThree+76884*nOne≤22622*(degK-4*db-2*dt)+53688*(degU-db-dt)+16964*(degR-db)+175816*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:30380531712+15240*zDen+88101*degY+0*nThree+0*nOne≤13260*(degK-4*db-2*dt)+72540*(degU-db-dt)+0*(degR-db)+237256*nLow+4900*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44043264+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100672512+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:29516482560+1416*zDen+88848*degY+165628*nThree+76884*nOne≤26414*(degK-4*db-2*dt)+46104*(degU-db-dt)+9380*(degR-db)+175816*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:30380531712-1080*zDen+88101*degY+0*nThree+0*nOne≤17340*(degK-4*db-2*dt)+64380*(degU-db-dt)-8160*(degR-db)+237256*nLow+4900*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44043264+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100672512+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · have paid0:=all 1024 ⟨33904,40229,12685,29559,74100,12938,2004,0,0,0,109318,129917,52343,109319,719⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P1024OneR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 1024 ⟨3352,9109,0,7200,12350,2312,851,0,0,0,0,29259,0,21404,129⟩ 602 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validQ50P1024One (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+2048≤degY:=by linarith only [minY,hh]
      have b1:degY=2048:=by exact dy
      have b2:zDen=0:=by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:88599860196+48200*zDen+266206*degY+437272*nThree+209372*nOne≤67808*(degK-4*db-2*dt)+160916*(degU-db-dt)+50740*(degR-db)+519668*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15102894480+7168*zDen+43992*degY+0*nThree+0*nOne≤6704*(degK-4*db-2*dt)+36436*(degU-db-dt)+0*(degR-db)+117036*nLow+2408*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44046336+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100681728+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:88599860196+2184*zDen+266206*degY+437272*nThree+209372*nOne≤79312*(degK-4*db-2*dt)+137908*(degU-db-dt)+27732*(degR-db)+519668*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amountQ:15102894480-1088*zDen+43992*degY+0*nThree+0*nOne≤8768*(degK-4*db-2*dt)+32308*(degU-db-dt)-4128*(degR-db)+117036*nLow+2408*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh,cm]
        have amount51:44046336+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh,cm]
        have amount52:100681728+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
    · have hh:512≤ H:=by clear * - hg;omega
      have paid0:=all 0 ⟨11284,13433,4203,9829,24700,4317,661,0,0,0,38599,43938,19221,0,240⟩ 0 (by decide) (by simpa [Range43] using hg) (fun h=> by omega) rfl validPE50P512BigR0.fee50 (by decide)
      have paid52:=all H ⟨37,125,0,96,159,36,9,0,0,0,0,138,34,0,2⟩ 6 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePay52p_256_4096 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid52
      have paid51:=all H ⟨13,57,0,42,49,20,3,0,0,0,0,78,-3,0,1⟩ 5 (by decide) (by clear * - hH; unfold Range43; split_ifs <;> omega) (fun h=> by omega) rfl (pePricep256 H (by clear * - hh; omega)) (by decide)
      simp only [Weight.score] at paid51
      have paidQ:=all 0 ⟨3353,9062,0,7199,12350,2313,845,0,0,0,0,29413,0,0,129⟩ 606 (by decide) (by simpa [Range43] using hg) (fun h=> by omega) rfl validQ50P512Big (by decide)
      simp only [Weight.score] at paid0 paidQ
      have b0:4*zDen+1024≤degY:=by linarith only [minY,hh]
      have b1:3072≤degY:=by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0:29428590592+15820*zDen+88723*degY+154396*nThree+76884*nOne≤22568*(degK-4*db-2*dt)+53732*(degU-db-dt)+16812*(degR-db)+175752*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amountQ:15099127808+7160*zDen+43991*degY+0*nThree+0*nOne≤6706*(degK-4*db-2*dt)+36248*(degU-db-dt)+0*(degR-db)+117652*nLow+2424*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
        have amount51:44043264+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh]
        have amount52:100672512+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
        exact .inr (.pep15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))
      · rw [max_eq_right cut] at hs41
        have amount0:29428590592+460*zDen+88723*degY+154396*nThree+76884*nOne≤26408*(degK-4*db-2*dt)+46052*(degU-db-dt)+9132*(degR-db)+175752*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amountQ:15099127808-1096*zDen+43991*degY+0*nThree+0*nOne≤8770*(degK-4*db-2*dt)+32120*(degU-db-dt)-4128*(degR-db)+117652*nLow+2424*back:=by
          linarith only [hk,hc,hl,hx,hi,paidQ,dbn,dtn,hs41,hh]
        have amount51:44043264+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne:=by
          linarith only [hk,hc,hl,hx,hi,paid51,dbn,dtn,hs41,hh]
        have amount52:100672512+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow:=by
          linarith only [hk,hc,hl,hx,hi,paid52,dbn,dtn,hs41,hh]
        exact .inr (.pep15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amountQ) (by exact_mod_cast amount51) (by exact_mod_cast amount52))

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
