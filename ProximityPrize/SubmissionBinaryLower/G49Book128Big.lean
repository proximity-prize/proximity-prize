import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row6
import ProximityPrize.SubmissionBinaryLower.G48128BigK2
import ProximityPrize.SubmissionBinaryLower.G48128BigK4
import ProximityPrize.SubmissionBinaryLower.G49128BigK4
import ProximityPrize.SubmissionBinaryLower.Net49128BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet49128Big {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
    (hh:H=128) (b1:4608≤ degY) (cm:5376≤degY∨2*joint≤520+degY):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 128 ⟨32969,41148,20139,21518,74100,1132,2221,0,0,0,88549,114738,61630,0,1436⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48128BigK2.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 128 ⟨108341,138668,66072,72457,247000,2774,6585,0,0,0,494000,647148,323570,0,5125⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48128BigK4.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 128 ⟨108132,138873,66621,72952,247000,4030,6933,0,0,0,296604,372150,87692,0,5025⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49128BigK4.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 128 ⟨31128,42977,19334,22687,74100,1240,2181,0,0,0,89173,162799,70362,0,1552⟩ 350 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49128BigK0
  simp only [Weight.score] at paid3
  have paid4:=all 128 ⟨103520,143489,64303,75802,247000,4129,7298,0,0,0,297238,448326,140960,0,5180⟩ 1233 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50128BigU0
  simp only [Weight.score] at paid4
  have paidS:=guard 128 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row6
  simp only [Weight.score] at paidS
  have level:128≤ H:=by clear * - hh;omega
  have b0:4*zDen+256≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:43681099008+20738*zDen+132556*degY+177098*nThree+123260*nOne≤32969*(degK-4*db-2*dt)+82296*(degU-db-dt)+40278*(degR-db)+229476*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:290519740928+112520*zDen+877601*degY+1976000*nThree+1294280*nOne≤216682*(degK-4*db-2*dt)+554672*(degU-db-dt)+264288*(degR-db)+2588592*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:292709345792+120072*zDen+878445*degY+1186416*nThree+350768*nOne≤216264*(degK-4*db-2*dt)+555492*(degU-db-dt)+266484*(degR-db)+1488600*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:22031385216+8189*zDen+65642*degY+89173*nThree+70362*nOne≤15564*(degK-4*db-2*dt)+42977*(degU-db-dt)+19334*(degR-db)+162799*nLow+350*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have q4:293825217536+108784*zDen+875091*degY+1188952*nThree+563840*nOne≤207040*(degK-4*db-2*dt)+573956*(degU-db-dt)+257212*(degR-db)+1793304*nLow+4932*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level]
    have qs:819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
    have sharp:5376≤degY ∨ 822773033240256+340376156*zDen+1517288961*degY+4555903212*db+2622300032*dt+869595316*δ+3298800128*nThree+1103979944*nOne≤567973920*degK+1606951168*degU+677056364*degR+4000002048*nLow+15074872*back:=by
      rcases cm with far|cm
      · exact .inl far
      right
      have paid2S:=guard 128 ⟨283986960,401737792,169264091,223287160,685724548,12885648,23188012,2002133,0,0,824700032,1000000512,275994986,460077076,13836538⟩ 3768718 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row6a
      simp only [Weight.score] at paid2S
      linarith only [hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
    exact .c6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs) (by exact_mod_cast sharp)
  · rw [max_eq_right cut] at hs41
    have q0:43681099008-48190*zDen+132556*degY+177098*nThree+123260*nOne≤50201*(degK-4*db-2*dt)+47832*(degU-db-dt)+5814*(degR-db)+229476*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:290519740928-379480*zDen+877601*degY+1976000*nThree+1294280*nOne≤339682*(degK-4*db-2*dt)+308672*(degU-db-dt)+18288*(degR-db)+2588592*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:292709345792-362328*zDen+878445*degY+1186416*nThree+350768*nOne≤336864*(degK-4*db-2*dt)+314292*(degU-db-dt)+25284*(degR-db)+1488600*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:22031385216-29059*zDen+65642*degY+89173*nThree+70362*nOne≤24876*(degK-4*db-2*dt)+24353*(degU-db-dt)+710*(degR-db)+162799*nLow+350*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have q4:293825217536-388496*zDen+875091*degY+1188952*nThree+563840*nOne≤331360*(degK-4*db-2*dt)+325316*(degU-db-dt)+8572*(degR-db)+1793304*nLow+4932*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level]
    have qs:819739617974784-987934508*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
    have sharp:5376≤degY ∨ 822773033240256-987931492*zDen+1517288961*degY+4555903212*db+2622300032*dt+869595316*δ+3298800128*nThree+1103979944*nOne≤900050832*degK+942797344*degU+12902540*degR+4000002048*nLow+15074872*back:=by
      rcases cm with far|cm
      · exact .inl far
      right
      have paid2S:=guard 128 ⟨283986960,401737792,169264091,223287160,685724548,12885648,23188012,2002133,0,0,824700032,1000000512,275994986,460077076,13836538⟩ 3768718 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row6a
      simp only [Weight.score] at paid2S
      linarith only [hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
    exact .c6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs) (by exact_mod_cast sharp)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
