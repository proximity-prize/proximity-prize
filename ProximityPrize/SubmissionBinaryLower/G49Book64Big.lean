import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row4
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4864BigK5
import ProximityPrize.SubmissionBinaryLower.Net4964BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet4964Big {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
    (hh:H=64) (b1:548864+16*zDen≤67*degY) (cm:9216≤degY∨3*joint≤8900+degY):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 64 ⟨10445,14316,6811,6974,24700,412,656,0,0,0,49400,50458,32357,0,488⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4564Big.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 64 ⟨32248,41883,19952,21569,74100,955,1974,0,0,0,89200,100223,15031,0,1522⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4864BigK5.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 64 ⟨31120,42997,19434,22227,74100,999,2046,0,0,0,89173,162799,70348,0,1562⟩ 350 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet4964BigK0
  simp only [Weight.score] at paid2
  have paid3:=all 64 ⟨103454,143563,64661,74261,247000,4026,6837,0,0,0,297164,487891,266191,0,5214⟩ 1246 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG5064BigU0
  simp only [Weight.score] at paid3
  have paidS:=guard 64 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row4
  simp only [Weight.score] at paidS
  have level:64≤ H:=by clear * - hh;omega
  have b0:4*zDen+128≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:14454704128+6250*zDen+44070*degY+98800*nThree+64714*nOne≤10445*(degK-4*db-2*dt)+28632*(degU-db-dt)+13622*(degR-db)+100916*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:87076353536+34416*zDen+263483*degY+356800*nThree+60124*nOne≤64496*(degK-4*db-2*dt)+167532*(degU-db-dt)+79808*(degR-db)+400892*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:87369973248+31440*zDen+262599*degY+356692*nThree+281392*nOne≤62240*(degK-4*db-2*dt)+171988*(degU-db-dt)+77736*(degR-db)+651196*nLow+1400*back:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:72835575104+25402*zDen+218620*degY+297164*nThree+266191*nOne≤51727*(degK-4*db-2*dt)+143563*(degU-db-dt)+64661*(degR-db)+487891*nLow+1246*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have qs:406219801698944+152509744*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
    have sharp:9216≤degY ∨ 610285108281796+228541980*zDen+1423782020*degY+3415618980*db+1960719705*dt+640862802*δ+2466365367*nThree+824876061*nOne≤423192072*degK+1204363809*degU+518486883*degR+3000001536*nLow+11253531*back:=by
      rcases cm with far|cm
      · exact .inl far
      right
      have paid2S:=guard 64 ⟨282128048,401454603,172828961,217398495,683582447,13389712,21335711,1494612,0,0,822121789,1000000512,274958687,392551183,14174660⟩ 3751177 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row4a
      simp only [Weight.score] at paid2S
      linarith only [hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
    exact .c4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs) (by exact_mod_cast sharp)
  · rw [max_eq_right cut] at hs41
    have q0:14454704128-17174*zDen+44070*degY+98800*nThree+64714*nOne≤16301*(degK-4*db-2*dt)+16920*(degU-db-dt)+1910*(degR-db)+100916*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:87076353536-111696*zDen+263483*degY+356800*nThree+60124*nOne≤101024*(degK-4*db-2*dt)+94476*(degU-db-dt)+6752*(degR-db)+400892*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:87369973248-118512*zDen+262599*degY+356692*nThree+281392*nOne≤99728*(degK-4*db-2*dt)+97012*(degU-db-dt)+2760*(degR-db)+651196*nLow+1400*back:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:72835575104-99734*zDen+218620*degY+297164*nThree+266191*nOne≤83011*(degK-4*db-2*dt)+80995*(degU-db-dt)+2093*(degR-db)+487891*nLow+1246*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have qs:406219801698944-528291584*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
    have sharp:9216≤degY ∨ 610285108281796-792033540*zDen+1423782020*degY+3415618980*db+1960719705*dt+640862802*δ+2466365367*nThree+824876061*nOne≤678335952*degK+694076049*degU+8199123*degR+3000001536*nLow+11253531*back:=by
      rcases cm with far|cm
      · exact .inl far
      right
      have paid2S:=guard 64 ⟨282128048,401454603,172828961,217398495,683582447,13389712,21335711,1494612,0,0,822121789,1000000512,274958687,392551183,14174660⟩ 3751177 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row4a
      simp only [Weight.score] at paid2S
      linarith only [hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
    exact .c4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs) (by exact_mod_cast sharp)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
