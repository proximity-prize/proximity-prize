import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row13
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
  have paidS:=guard 512 ⟨339553084,491899669,206795996,270112816,831452550,16991132,28262948,2869089,0,0,999999998,861539965,75929784,1662905107,16494876⟩ 4677097 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row13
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
    have qs:998505336591360+431148424*zDen+2959557583*degY+5511207332*db+3176143908*dt+1065581140*δ+3999999992*nThree+303719136*nOne≤679106168*degK+1967598676*degU+827183984*degR+3446159860*nLow+18708388*back:=by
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
    have qs:998505336591360-1152359672*zDen+2959557583*degY+5511207332*db+3176143908*dt+1065581140*δ+3999999992*nThree+303719136*nOne≤1074983192*degK+1175844628*degU+35429936*degR+3446159860*nLow+18708388*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast qs)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
