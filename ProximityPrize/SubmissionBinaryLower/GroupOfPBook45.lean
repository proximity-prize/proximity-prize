import ProximityPrize.SubmissionBinaryLower.PE49P16BigR0
import ProximityPrize.SubmissionBinaryLower.PEEnvelope49
import ProximityPrize.SubmissionBinaryLower.PE49P32MidR0
import ProximityPrize.SubmissionBinaryLower.PE49P32BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P32BigR1
import ProximityPrize.SubmissionBinaryLower.PE48P32BigR2
import ProximityPrize.SubmissionBinaryLower.PE49P32BigR3
import ProximityPrize.SubmissionBinaryLower.PE48P64MidR0
import ProximityPrize.SubmissionBinaryLower.PE49P64BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P128MidR0
import ProximityPrize.SubmissionBinaryLower.PE49P128MidR1
import ProximityPrize.SubmissionBinaryLower.PE49P128BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P128BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P128BigR1
import ProximityPrize.SubmissionBinaryLower.PE49P256OneR0
import ProximityPrize.SubmissionBinaryLower.PE48P256TwoR0
import ProximityPrize.SubmissionBinaryLower.PE49P256ThreeR0
import ProximityPrize.SubmissionBinaryLower.PE48P256FourR0
import ProximityPrize.SubmissionBinaryLower.PE49P256FiveR0
import ProximityPrize.SubmissionBinaryLower.PE49P256BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P512OneR0
import ProximityPrize.SubmissionBinaryLower.PE49P512TwoR0
import ProximityPrize.SubmissionBinaryLower.PE49P1024OneR0
import ProximityPrize.SubmissionBinaryLower.PE48P512BigR0
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

theorem rowP45_of_scores (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold : ℤ)
    (db dt:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hx : 4*xT ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hzz : 0 ≤ zDen)
    (hs41 : 4*S ≤ 24*(8*zDen+(degY-4*zDen))+8*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (h : Retained43 t d k → 0 ≤ (table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint Sold)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range : t.bound H) (hrange : t=.h512 → H=512 ∨ 1024≤ H)
    (minY : 4*zDen+2*H≤ degY)
    (caps : B6444Jet.Caps46 H zDen degY joint)
    (zscore : d=.z → 0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1184*nThree+2591*low-1296*nOne)
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 →
      ValidP45 t' pSpec45 P → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S) :
    Prows45 degR zDen degK degU degY nLow nOne nThree ∨
    PERows49 db dt degR zDen degK degU degY nLow nOne nThree := by
  have hH : 16≤ H := by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta : 4*zDen+32 ≤ degY := by linarith only [hH,minY]
  by_cases hh:H=16
  · have paid := all 16 ⟨10603,14130,5188,9480,7667,3272,1012,0,0,0,29516,64746,32357,0,182⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P16BigR0 (by decide)
    simp only [Weight.score] at paid
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have am : 30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne ≤ 21206*degK+56520*degU+20752*degR+258984*nLow := by linarith only [hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.p16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
    · rw [max_eq_right cut] at hs41
      have am : 30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne ≤ 24118*degK+50696*degU+14928*degR+258984*nLow := by linarith only [hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.p16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
  have h32:32≤ H:=by
    clear * - range hh
    cases t <;> simp only [Window.bound] at range <;> omega
  have sizes : H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512 ∨ 1024≤ H := by
    clear * - range h32 hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44 : (H=512 ∨ 1024≤ H) →
      (H=512 ∧ degY=1024 ∧ zDen=0 ∧ joint≤1) ∨
      (H=512 ∧ degY=2048 ∧ zDen=0 ∧ joint≤256) ∨
      (H=1024 ∧ degY=2048 ∧ zDen=0 ∧ joint≤1) ∨ 3072≤ degY := by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have := caps.level512 hh
      omega
    by_cases h : H=1024
    · have := caps.level1024 h
      omega
    have := caps.pow (by omega)
    omega
  rcases sizes with hh|hh|hh|hh|hg
  · by_cases dy : degY≤15104
    · have cm := caps.level32 hh dy
      have paid0 := all 32 ⟨33780,40353,14043,30161,71448,10757,3063,0,0,0,88549,194174,97071,145549,598⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P32MidR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 15104 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 267973829248+229140*zDen+199853*degY+1062588*nThree+1164852*nOne ≤ 202680*degK+484236*degU+168516*degR+2330088*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.p0m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 267973829248+114324*zDen+199853*degY+1062588*nThree+1164852*nOne ≤ 231384*degK+426828*degU+111108*degR+2330088*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.p0m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    have dy : 15104≤ degY := le_of_not_ge dy
    have paid0 := all 32 ⟨31785,42376,13518,27485,74100,12716,1581,0,0,0,89176,163514,71158,0,707⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P32BigR0 (by decide)
    have paid1 := all 32 ⟨10650,14083,4431,9221,24700,4188,565,0,0,0,29749,34749,6383,0,233⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P32BigR1 (by decide)
    have paid2 := all 32 ⟨107202,139858,43121,93418,247000,41171,6208,0,0,0,295165,570576,323515,0,2288⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P32BigR2 (by decide)
    have paid3 := all 32 ⟨100867,146194,46312,89146,247000,34981,7719,0,0,0,494000,644768,322378,0,1944⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P32BigR3 (by decide)
    simp only [Weight.score] at paid0 paid1 paid2 paid3
    have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
    have b1 : 15104 ≤ degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount0 : 85989725824+45276*zDen+266716*degY+356704*nThree+284632*nOne ≤ 63570*(degK-4*db-2*dt)+169504*(degU-db-dt)+54072*(degR-db)+654056*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      have amount1 : 28630391424+15488*zDen+89020*degY+118996*nThree+25532*nOne ≤ 21300*(degK-4*db-2*dt)+56332*(degU-db-dt)+17724*(degR-db)+138996*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
      have amount2 : 286343831552+161824*zDen+891917*degY+1180660*nThree+1294060*nOne ≤ 214404*(degK-4*db-2*dt)+559432*(degU-db-dt)+172484*(degR-db)+2282304*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
      have amount3 : 284077003648+215284*zDen+906363*degY+1976000*nThree+1289512*nOne ≤ 201734*(degK-4*db-2*dt)+584776*(degU-db-dt)+185248*(degR-db)+2579072*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid3,dbn,dtn,hs41,hh]
      exact .inr (.pep1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2) (by exact_mod_cast amount3))
    · rw [max_eq_right cut] at hs41
      have amount0 : 85989725824+28*zDen+266716*degY+356704*nThree+284632*nOne ≤ 74882*(degK-4*db-2*dt)+146880*(degU-db-dt)+31448*(degR-db)+654056*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      have amount1 : 28630391424+576*zDen+89020*degY+118996*nThree+25532*nOne ≤ 25028*(degK-4*db-2*dt)+48876*(degU-db-dt)+10268*(degR-db)+138996*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
      have amount2 : 286343831552+15392*zDen+891917*degY+1180660*nThree+1294060*nOne ≤ 251012*(degK-4*db-2*dt)+486216*(degU-db-dt)+99268*(degR-db)+2282304*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
      have amount3 : 284077003648+90868*zDen+906363*degY+1976000*nThree+1289512*nOne ≤ 232838*(degK-4*db-2*dt)+522568*(degU-db-dt)+123040*(degR-db)+2579072*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid3,dbn,dtn,hs41,hh]
      exact .inr (.pep1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2) (by exact_mod_cast amount3))
  · by_cases dy : degY≤8320 ∧ 3*joint≤8448+degY
    · obtain ⟨dy,cm⟩ := dy
      have paid0 := all 64 ⟨33694,40467,13538,29286,50527,13042,1896,0,0,0,110109,132925,70089,77425,725⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P64MidR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 8320 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 266810422272+148584*zDen+205298*degY+1321308*nThree+841068*nOne ≤ 202164*(degK-4*db-2*dt)+485604*(degU-db-dt)+162456*(degR-db)+1595100*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 266810422272+9384*zDen+205298*degY+1321308*nThree+841068*nOne ≤ 236964*(degK-4*db-2*dt)+416004*(degU-db-dt)+92856*(degR-db)+1595100*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    have dy : 65536+zDen≤8*degY := (caps.level64_46 hh).resolve_left dy
    have paid0 := all 64 ⟨110824,136179,42175,96517,247000,42912,6250,0,0,0,371134,445516,180772,0,2384⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P64BigR0 (by decide)
    simp only [Weight.score] at paid0
    have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
    have b1 : 65536+zDen ≤ 8*degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount0 : 290859805184+154256*zDen+887872*degY+1484536*nThree+723088*nOne ≤ 221648*(degK-4*db-2*dt)+544716*(degU-db-dt)+168700*(degR-db)+1782064*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      exact .inr (.pep3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · rw [max_eq_right cut] at hs41
      have amount0 : 290859805184+1680*zDen+887872*degY+1484536*nThree+723088*nOne ≤ 259792*(degK-4*db-2*dt)+468428*(degU-db-dt)+92412*(degR-db)+1782064*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      exact .inr (.pep3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
  · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
    · have paid0 := all 128 ⟨1137461,1332556,420955,991123,2470000,438964,64882,0,0,0,3849875,3847121,1377104,2787499,24387⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P128MidR0 (by decide)
      have paid1 := all 128 ⟨34094,40023,12709,29764,74100,12939,2052,0,0,0,89178,163792,73653,84099,719⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P128MidR1 (by decide)
      simp only [Weight.score] at paid0 paid1
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 4352 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 295658092316000+155130400*zDen+227725036*degY+1539950000*nThree+550841600*nOne ≤ 227492200*(degK-4*db-2*dt)+533022400*(degU-db-dt)+168382000*(degR-db)+1538848400*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amount1 : 8892873724000+4911200*zDen+6773136*degY+35671200*nThree+29461200*nOne ≤ 6818800*(degK-4*db-2*dt)+16009200*(degU-db-dt)+5083600*(degR-db)+65516800*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1))
      · rw [max_eq_right cut] at hs41
        have amount0 : 295658092316000-946400*zDen+227725036*degY+1539950000*nThree+550841600*nOne ≤ 266511400*(degK-4*db-2*dt)+454984000*(degU-db-dt)+90343600*(degR-db)+1538848400*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        have amount1 : 8892873724000+309600*zDen+6773136*degY+35671200*nThree+29461200*nOne ≤ 7969200*(degK-4*db-2*dt)+13708400*(degU-db-dt)+2782800*(degR-db)+65516800*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1))
    · have paid0 := all 128 ⟨33743,40418,12573,29372,74100,12932,1963,0,0,0,88979,105568,20783,0,719⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P128BigR0 (by decide)
      have paid1 := all 128 ⟨110460,136557,42453,96200,247000,42729,6249,0,0,0,494000,645616,322815,0,2374⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P128BigR0 (by decide)
      have paid2 := all 128 ⟨112594,134439,41624,98253,247000,42923,6683,0,0,0,295165,561522,314489,0,2385⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P128BigR1 (by decide)
      simp only [Weight.score] at paid0 paid1 paid2
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : 4608 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 87966045696+47028*zDen+266212*degY+355916*nThree+83132*nOne ≤ 67486*(degK-4*db-2*dt)+161672*(degU-db-dt)+50292*(degR-db)+422272*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amount1 : 290779615744+155792*zDen+888295*degY+1976000*nThree+1291260*nOne ≤ 220920*(degK-4*db-2*dt)+546228*(degU-db-dt)+169812*(degR-db)+2582464*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
        have amount2 : 293346752000+158856*zDen+887837*degY+1180660*nThree+1257956*nOne ≤ 225188*(degK-4*db-2*dt)+537756*(degU-db-dt)+166496*(degR-db)+2246088*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
        exact .inr (.pep5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2))
      · rw [max_eq_right cut] at hs41
        have amount0 : 87966045696+1012*zDen+266212*degY+355916*nThree+83132*nOne ≤ 78990*(degK-4*db-2*dt)+138664*(degU-db-dt)+27284*(degR-db)+422272*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amount1 : 290779615744+3856*zDen+888295*degY+1976000*nThree+1291260*nOne ≤ 258904*(degK-4*db-2*dt)+470260*(degU-db-dt)+93844*(degR-db)+2582464*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
        have amount2 : 293346752000+6216*zDen+887837*degY+1180660*nThree+1257956*nOne ≤ 263348*(degK-4*db-2*dt)+461436*(degU-db-dt)+90176*(degR-db)+2246088*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
        exact .inr (.pep5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2))
  · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
    · have paid0 := all 256 ⟨113820,133241,42117,99194,247000,43696,6600,0,0,0,377985,432708,174266,478235,2428⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P256OneR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=512 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 296355491732+157372*zDen+886032*degY+1511940*nThree+697064*nOne ≤ 227640*(degK-4*db-2*dt)+532964*(degU-db-dt)+168468*(degR-db)+1730832*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 296355491732+1980*zDen+886032*degY+1511940*nThree+697064*nOne ≤ 266488*(degK-4*db-2*dt)+455268*(degU-db-dt)+90772*(degR-db)+1730832*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all 256 ⟨11395,13338,4211,9906,24700,4370,660,0,0,0,37206,44004,23067,47824,243⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P256TwoR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1024 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 29581684736+15660*zDen+88598*degY+148824*nThree+92268*nOne ≤ 22790*(degK-4*db-2*dt)+53352*(degU-db-dt)+16844*(degR-db)+176016*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 29581684736+108*zDen+88598*degY+148824*nThree+92268*nOne ≤ 26678*(degK-4*db-2*dt)+45576*(degU-db-dt)+9068*(degR-db)+176016*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all 256 ⟨113042,133975,42683,98584,247000,43324,6597,0,0,0,371317,436039,177520,338283,2407⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P256ThreeR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1536 := by exact dy
      have b2 : zDen=256 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 295615623552+160700*zDen+886908*degY+1485268*nThree+710080*nOne ≤ 226084*(degK-4*db-2*dt)+535900*(degU-db-dt)+170732*(degR-db)+1744156*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 295615623552+6652*zDen+886908*degY+1485268*nThree+710080*nOne ≤ 264596*(degK-4*db-2*dt)+458876*(degU-db-dt)+93708*(degR-db)+1744156*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all 256 ⟨11294,13423,4269,9843,24700,4301,672,0,0,0,37206,44999,23405,27824,239⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P256FourR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 29497756672+16300*zDen+88763*degY+148824*nThree+93620*nOne ≤ 22588*(degK-4*db-2*dt)+53692*(degU-db-dt)+17076*(degR-db)+179996*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep9m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 29497756672+1004*zDen+88763*degY+148824*nThree+93620*nOne ≤ 26412*(degK-4*db-2*dt)+46044*(degU-db-dt)+9428*(degR-db)+179996*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep9m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all 256 ⟨112724,134309,42712,98443,247000,42745,6805,0,0,0,371279,436165,171515,229383,2375⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P256FiveR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2560 := by exact dy
      have b2 : zDen=512 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 294562407680+165640*zDen+888255*degY+1485116*nThree+686060*nOne ≤ 225448*(degK-4*db-2*dt)+537236*(degU-db-dt)+170848*(degR-db)+1744660*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 294562407680+13640*zDen+888255*degY+1485116*nThree+686060*nOne ≤ 263448*(degK-4*db-2*dt)+461236*(degU-db-dt)+94848*(degR-db)+1744660*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all 256 ⟨112535,134526,42186,98252,247000,42667,6794,0,0,0,384103,439475,174826,0,2371⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P256BigR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : 3072 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 294526789632+163468*zDen+888429*degY+1536412*nThree+699304*nOne ≤ 225070*(degK-4*db-2*dt)+538104*(degU-db-dt)+168744*(degR-db)+1757900*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        exact .inr (.pep11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 294526789632+11724*zDen+888429*degY+1536412*nThree+699304*nOne ≤ 263006*(degK-4*db-2*dt)+462232*(degU-db-dt)+92872*(degR-db)+1757900*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        exact .inr (.pep11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
  · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
    · have paid0 := all (-512) ⟨33915,40246,12724,29591,74100,12790,2077,0,0,0,115726,133537,59273,148200,711⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl validPE49P512OneR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1024 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 88744647776+49844*zDen+266546*degY+462904*nThree+237092*nOne ≤ 67830*(degK-4*db-2*dt)+160984*(degU-db-dt)+50896*(degR-db)+534148*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 88744647776+4340*zDen+266546*degY+462904*nThree+237092*nOne ≤ 79206*(degK-4*db-2*dt)+138232*(degU-db-dt)+28144*(degR-db)+534148*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all (-512) ⟨11311,13422,4241,9857,24700,4264,693,0,0,0,38645,43332,17734,49400,237⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl validPE49P512TwoR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 29516482560+16584*zDen+88848*degY+154580*nThree+70936*nOne ≤ 22622*(degK-4*db-2*dt)+53688*(degU-db-dt)+16964*(degR-db)+173328*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 29516482560+1416*zDen+88848*degY+154580*nThree+70936*nOne ≤ 26414*(degK-4*db-2*dt)+46104*(degU-db-dt)+9380*(degR-db)+173328*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all 1024 ⟨33904,40229,12685,29559,74100,12938,2004,0,0,0,109318,129917,52343,109319,719⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE49P1024OneR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 88599860196+48200*zDen+266206*degY+437272*nThree+209372*nOne ≤ 67808*(degK-4*db-2*dt)+160916*(degU-db-dt)+50740*(degR-db)+519668*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 88599860196+2184*zDen+266206*degY+437272*nThree+209372*nOne ≤ 79312*(degK-4*db-2*dt)+137908*(degU-db-dt)+27732*(degR-db)+519668*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have hh : 512≤ H := by clear * - hg;omega
      have paid0 := all 0 ⟨33896,40265,12583,29531,74100,12913,2011,0,0,0,111618,135046,70254,0,718⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl validPE48P512BigR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : 3072 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 88323577856+47876*zDen+266255*degY+446472*nThree+281016*nOne ≤ 67792*(degK-4*db-2*dt)+161060*(degU-db-dt)+50332*(degR-db)+540184*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        exact .inr (.pep15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 88323577856+1924*zDen+266255*degY+446472*nThree+281016*nOne ≤ 79280*(degK-4*db-2*dt)+138084*(degU-db-dt)+27356*(degR-db)+540184*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        exact .inr (.pep15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
