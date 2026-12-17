import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row14
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48512TwoK1
import ProximityPrize.SubmissionBinaryLower.Net49512TwoK0
import ProximityPrize.SubmissionBinaryLower.BlockG50512BigU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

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
  simp only [Weight.score] at paid0
  have paid1:=all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,29760,38543,12811,49400,498⟩ 0 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG48512TwoK1.fee49
  simp only [Weight.score] at paid1
  have paid2:=all (-512) ⟨3114,4305,1945,2291,7410,157,226,0,0,0,8917,16286,7034,14820,155⟩ 35 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validNet49512TwoK0
  simp only [Weight.score] at paid2
  have paid3:=all (-512) ⟨10344,14387,6469,7657,24700,525,755,0,0,0,29716,48822,26634,49400,518⟩ 125 (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG50512TwoU0
  simp only [Weight.score] at paid3
  have paidS:=guard 512 ⟨372599650,1000001100,170221132,637600103,999999996,17826594,86367065,8881587,0,0,-2,1000005512,-1000000000,2372598550,29587461⟩ 41488998 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row14
  simp only [Weight.score] at paidS
  have level:512≤ H:=by clear * - hh;omega
  have b0:4*zDen+1024≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:14725769216+6202*zDen+43917*degY+98800*nThree+64714*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+100828*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:14725769216+6202*zDen+43917*degY+59520*nThree+25622*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+77086*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:2217205760+824*zDen+6557*degY+8917*nThree+7034*nOne≤1557*(degK-4*db-2*dt)+4305*(degU-db-dt)+1945*(degR-db)+16286*nLow+35*back:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:29575329792+10892*zDen+87397*degY+118864*nThree+106536*nOne≤20688*(degK-4*db-2*dt)+57548*(degU-db-dt)+25876*(degR-db)+195288*nLow+500*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have qs:1691871257456640+603579144*zDen+3351955122*degY+7661686128*db+4162755064*dt+2655295904*δ≤745199300*degK+4000004400*degU+680884528*degR+8*nThree+4000022048*nLow+4000000000*nOne+165955992*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)
  · rw [max_eq_right cut] at hs41
    have q0:14725769216-17702*zDen+43917*degY+98800*nThree+64714*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+100828*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:14725769216-17702*zDen+43917*degY+59520*nThree+25622*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+77086*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:2217205760-2896*zDen+6557*degY+8917*nThree+7034*nOne≤2487*(degK-4*db-2*dt)+2445*(degU-db-dt)+85*(degR-db)+16286*nLow+35*back:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:29575329792-38836*zDen+87397*degY+118864*nThree+106536*nOne≤33120*(degK-4*db-2*dt)+32684*(degU-db-dt)+1012*(degR-db)+195288*nLow+500*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have qs:1691871257456640+3351955122*degY+739313600*degR+7661686128*db+4162755064*dt+2655295904*δ≤2236817112*zDen+1455298364*degK+2579806272*degU+8*nThree+4000022048*nLow+4000000000*nOne+165955992*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
