import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.PE48P32MidR0
import ProximityPrize.SubmissionBinaryLower.PE48P32BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P32BigR1
import ProximityPrize.SubmissionBinaryLower.PE48P32BigR2
import ProximityPrize.SubmissionBinaryLower.PE48P64MidR0
import ProximityPrize.SubmissionBinaryLower.PE48P64BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P128MidR0
import ProximityPrize.SubmissionBinaryLower.PE48P128BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P128BigR1
import ProximityPrize.SubmissionBinaryLower.PE48P256OneR0
import ProximityPrize.SubmissionBinaryLower.PE48P256TwoR0
import ProximityPrize.SubmissionBinaryLower.PE48P256ThreeR0
import ProximityPrize.SubmissionBinaryLower.PE48P256FourR0
import ProximityPrize.SubmissionBinaryLower.PE48P256FiveR0
import ProximityPrize.SubmissionBinaryLower.PE48P256BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P512OneR0
import ProximityPrize.SubmissionBinaryLower.PE48P512TwoR0
import ProximityPrize.SubmissionBinaryLower.PE48P1024OneR0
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
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have hH : 16≤ H := by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta : 4*zDen+32 ≤ degY := by linarith only [hH,minY]
  by_cases z : d=.z
  · have amount : 1189089024+1424*zDen+1006*degY+4736*nThree+5184*nOne ≤ 822*degK+2312*degU+580*degR+10364*nLow := by
      linarith only [hk,hc,hl,hx,hi,hH,zscore z]
    exact .inl (.P4316ZOpenm0 (by exact_mod_cast hzeta) (by exact_mod_cast amount))
  by_cases t16 : t=.h16
  · specialize h ⟨z,t16⟩
    subst t
    cases d
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .inl (.low0 (by exact_mod_cast hzeta) (by exact_mod_cast amount))
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .inl (.low1 (by exact_mod_cast hzeta) (by exact_mod_cast amount))
    · exact (z rfl).elim
  have h32 : 32≤ H := by
    clear * - range t16
    cases t <;> simp [Window.bound] at range t16 <;> omega
  by_cases ks : k=.skip
  · have amount : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow := by linarith only [skip41 t16 z ks]
    have b : 4*zDen+64 ≤ degY := by linarith only [minY,h32]
    exact .inl (.skip (by exact_mod_cast b) (by exact_mod_cast amount))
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
      have paid0 := all 32 ⟨33780,40353,14043,30161,69543,10757,3063,0,0,0,88549,194174,97071,143644,598⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P32MidR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 15104 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 268106478208+229140*zDen+184613*degY+1062588*nThree+1164852*nOne ≤ 202680*degK+484236*degU+168516*degR+2330088*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.p0m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 268106478208+114324*zDen+184613*degY+1062588*nThree+1164852*nOne ≤ 231384*degK+426828*degU+111108*degR+2330088*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.p0m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    have dy : 15104≤ degY := le_of_not_ge dy
    have paid0 := all 32 ⟨10560,14157,4478,9170,24700,4119,579,0,0,0,32144,43444,16026,0,229⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P32BigR0 (by decide)
    have paid1 := all 32 ⟨30301,43900,13893,26702,74100,10495,2316,0,0,0,148200,193403,96659,0,584⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P32BigR1 (by decide)
    have paid2 := all 32 ⟨107202,139858,43121,93418,247000,41171,6208,0,0,0,295165,570576,323515,0,2288⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P32BigR2 (by decide)
    simp only [Weight.score] at paid0 paid1 paid2
    have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
    have b1 : 15104 ≤ degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount0 : 28622004608+16132*zDen+89185*degY+128576*nThree+64104*nOne ≤ 21120*(degK-4*db-2*dt)+56628*(degU-db-dt)+17912*(degR-db)+173776*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      have amount1 : 85134181888+64336*zDen+271889*degY+592800*nThree+386636*nOne ≤ 60602*(degK-4*db-2*dt)+175600*(degU-db-dt)+55572*(degR-db)+773612*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
      have amount2 : 286343831552+161824*zDen+891917*degY+1180660*nThree+1294060*nOne ≤ 214404*(degK-4*db-2*dt)+559432*(degU-db-dt)+172484*(degR-db)+2282304*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
      exact .inr (.pep1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2))
    · rw [max_eq_right cut] at hs41
      have amount0 : 28622004608+1476*zDen+89185*degY+128576*nThree+64104*nOne ≤ 24784*(degK-4*db-2*dt)+49300*(degU-db-dt)+10584*(degR-db)+173776*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      have amount1 : 85134181888+26960*zDen+271889*degY+592800*nThree+386636*nOne ≤ 69946*(degK-4*db-2*dt)+156912*(degU-db-dt)+36884*(degR-db)+773612*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
      have amount2 : 286343831552+15392*zDen+891917*degY+1180660*nThree+1294060*nOne ≤ 251012*(degK-4*db-2*dt)+486216*(degU-db-dt)+99268*(degR-db)+2282304*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh]
      exact .inr (.pep1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2))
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
    have paid0 := all 64 ⟨32948,41169,12882,28690,74100,12723,1874,0,0,0,111618,135002,70254,0,707⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P64BigR0 (by decide)
    simp only [Weight.score] at paid0
    have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
    have b1 : 65536+zDen ≤ 8*degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount0 : 87183282688+47524*zDen+266709*degY+446472*nThree+281016*nOne ≤ 65896*(degK-4*db-2*dt)+164676*(degU-db-dt)+51528*(degR-db)+540008*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      exact .inr (.pep3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · rw [max_eq_right cut] at hs41
      have amount0 : 87183282688+2276*zDen+266709*degY+446472*nThree+281016*nOne ≤ 77208*(degK-4*db-2*dt)+142052*(degU-db-dt)+28904*(degR-db)+540008*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      exact .inr (.pep3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
  · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
    · have paid0 := all 128 ⟨113805,133256,42109,99155,247000,43767,6561,0,0,0,367032,441355,226362,279069,2432⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P128MidR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 4352 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 29577544068000+15651600*zDen+22726216*degY+146812800*nThree+90544800*nOne ≤ 22761000*(degK-4*db-2*dt)+53302400*(degU-db-dt)+16843600*(degR-db)+176542000*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 29577544068000+86800*zDen+22726216*degY+146812800*nThree+90544800*nOne ≤ 26652200*(degK-4*db-2*dt)+45520000*(degU-db-dt)+9061200*(degR-db)+176542000*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all 128 ⟨110460,136557,42453,96200,247000,42729,6249,0,0,0,494000,645616,322815,0,2374⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P128BigR0 (by decide)
      have paid1 := all 128 ⟨112594,134439,41624,98253,247000,42923,6683,0,0,0,295165,561522,314489,0,2385⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P128BigR1 (by decide)
      simp only [Weight.score] at paid0 paid1
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : 4608 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 290779615744+155792*zDen+888295*degY+1976000*nThree+1291260*nOne ≤ 220920*(degK-4*db-2*dt)+546228*(degU-db-dt)+169812*(degR-db)+2582464*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amount1 : 293346752000+158856*zDen+887837*degY+1180660*nThree+1257956*nOne ≤ 225188*(degK-4*db-2*dt)+537756*(degU-db-dt)+166496*(degR-db)+2246088*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
        exact .inr (.pep5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1))
      · rw [max_eq_right cut] at hs41
        have amount0 : 290779615744+3856*zDen+888295*degY+1976000*nThree+1291260*nOne ≤ 258904*(degK-4*db-2*dt)+470260*(degU-db-dt)+93844*(degR-db)+2582464*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        have amount1 : 293346752000+6216*zDen+887837*degY+1180660*nThree+1257956*nOne ≤ 263348*(degK-4*db-2*dt)+461436*(degU-db-dt)+90176*(degR-db)+2246088*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh]
        exact .inr (.pep5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1))
  · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
    · have paid0 := all 256 ⟨11395,13338,4211,9906,24700,4370,660,0,0,0,37120,44004,22887,47824,243⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P256OneR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=512 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 29605979328+15660*zDen+88598*degY+148480*nThree+91548*nOne ≤ 22790*(degK-4*db-2*dt)+53352*(degU-db-dt)+16844*(degR-db)+176016*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 29605979328+108*zDen+88598*degY+148480*nThree+91548*nOne ≤ 26678*(degK-4*db-2*dt)+45576*(degU-db-dt)+9068*(degR-db)+176016*nLow := by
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
    · have paid0 := all 256 ⟨11320,13413,4268,9843,24700,4333,660,0,0,0,37206,45016,23897,33829,241⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P256ThreeR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1536 := by exact dy
      have b2 : zDen=256 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 29528636032+15976*zDen+88683*degY+148824*nThree+95588*nOne ≤ 22640*(degK-4*db-2*dt)+53652*(degU-db-dt)+17072*(degR-db)+180064*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 29528636032+552*zDen+88683*degY+148824*nThree+95588*nOne ≤ 26496*(degK-4*db-2*dt)+45940*(degU-db-dt)+9360*(degR-db)+180064*nLow := by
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
    · have paid0 := all 256 ⟨11294,13423,4269,9843,24700,4301,672,0,0,0,37206,44999,23405,27824,239⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P256FiveR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2560 := by exact dy
      have b2 : zDen=512 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 29417623552+16300*zDen+88763*degY+148824*nThree+93620*nOne ≤ 22588*(degK-4*db-2*dt)+53692*(degU-db-dt)+17076*(degR-db)+179996*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 29417623552+1004*zDen+88763*degY+148824*nThree+93620*nOne ≤ 26412*(degK-4*db-2*dt)+46044*(degU-db-dt)+9428*(degR-db)+179996*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all 256 ⟨1123837,1346224,423375,982534,2470000,423727,69089,0,0,0,2951650,6471460,3235700,0,23541⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P256BigR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : 3072 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 2948475618304+1668792*zDen+8891289*degY+11806600*nThree+12942800*nOne ≤ 2247674*degK+5384896*degU+1693500*degR+25885840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        exact .inl (.p11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 2948475618304+162168*zDen+8891289*degY+11806600*nThree+12942800*nOne ≤ 2624330*degK+4631584*degU+940188*degR+25885840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        exact .inl (.p11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
  · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
    · have paid0 := all (-512) ⟨11311,13422,4241,9857,24700,4264,693,0,0,0,38771,44321,23021,49400,237⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl validPE48P512OneR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1024 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 29566870560+16584*zDen+88848*degY+155084*nThree+92084*nOne ≤ 22622*(degK-4*db-2*dt)+53688*(degU-db-dt)+16964*(degR-db)+177284*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 29566870560+1416*zDen+88848*degY+155084*nThree+92084*nOne ≤ 26414*(degK-4*db-2*dt)+46104*(degU-db-dt)+9380*(degR-db)+177284*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all (-512) ⟨1129509,1340552,424150,987342,2470000,426318,69211,0,0,0,2951650,6471460,3235700,4940000,23685⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl validPE48P512TwoR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 2955196454912+1666936*zDen+8885242*degY+11806600*nThree+12942800*nOne ≤ 2259018*degK+5362208*degU+1696600*degR+25885840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.p13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 2955196454912+151096*zDen+8885242*degY+11806600*nThree+12942800*nOne ≤ 2637978*degK+4604288*degU+938680*degR+25885840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.p13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · have paid0 := all 1024 ⟨11312,13421,4228,9842,24700,4313,668,0,0,0,36703,44321,22711,36704,240⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validPE48P1024OneR0 (by decide)
      simp only [Weight.score] at paid0
      have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount0 : 29509517952+15988*zDen+88727*degY+146812*nThree+90844*nOne ≤ 22624*(degK-4*db-2*dt)+53684*(degU-db-dt)+16912*(degR-db)+177284*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pep14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rw [max_eq_right cut] at hs41
        have amount0 : 29509517952+628*zDen+88727*degY+146812*nThree+90844*nOne ≤ 26464*(degK-4*db-2*dt)+46004*(degU-db-dt)+9232*(degR-db)+177284*nLow := by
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
