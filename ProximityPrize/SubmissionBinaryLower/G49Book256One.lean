import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row7
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48256OneK3
import ProximityPrize.SubmissionBinaryLower.G49256OneK3
import ProximityPrize.SubmissionBinaryLower.Net49256OneK0
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet49256One {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
    (hh:H=256) (b1:degY=512) (b2:zDen=0) (cm:joint≤1):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 256 ⟨10884,13847,6756,7316,24700,568,696,0,0,0,49400,50428,32357,49400,506⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256One.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 256 ⟨108700,138331,67562,73295,247000,5672,6958,0,0,0,297175,552030,252764,335124,5054⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48256OneK3.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 256 ⟨10884,13847,6756,7316,24700,568,696,0,0,0,29760,18050,-7696,49006,506⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49256OneK3.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 256 ⟨3119,4300,1966,2273,7410,175,217,0,0,0,8917,16285,7032,9951,157⟩ 35 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256OneK0
  simp only [Weight.score] at paid3
  have paid4:=all 256 ⟨10350,14351,6540,7610,24700,583,724,0,0,0,29716,48835,26595,33145,524⟩ 125 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256OneU0
  simp only [Weight.score] at paid4
  have paidS:=guard 256 ⟨342155905,489294509,208654102,268721426,831450210,18680093,27103528,2581464,0,0,999999998,1000000512,228499739,1491256827,16951450⟩ 4685183 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row7
  simp only [Weight.score] at paidS
  have level:256≤ H:=by clear * - hh;omega
  have b0:4*zDen+512≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:14755819024+5756*zDen+43803*degY+98800*nThree+64714*nOne≤10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+100856*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:147702161880+58102*zDen+438097*degY+594350*nThree+505528*nOne≤108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1104060*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:14755819812+5756*zDen+43803*degY+59520*nThree-15392*nOne≤10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+36100*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:4445004866+1534*zDen+13084*degY+17834*nThree+14064*nOne≤3119*(degK-4*db-2*dt)+8600*(degU-db-dt)+3932*(degR-db)+32570*nLow+70*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:29675309596+10252*zDen+87213*degY+118864*nThree+106380*nOne≤20700*(degK-4*db-2*dt)+57404*(degU-db-dt)+26160*(degR-db)+195340*nLow+500*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have qs:1001150832281620+390208228*zDen+2948558833*degY+5529041684*db+3175875800*dt+1047598700*δ+3999999992*nThree+913998956*nOne≤684311810*degK+1957178036*degU+834616408*degR+4000002048*nLow+18740732*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
  · rw [max_eq_right cut] at hs41
    have q0:14755819024-18532*zDen+43803*degY+98800*nThree+64714*nOne≤16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+100856*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:147702161880-184490*zDen+438097*degY+594350*nThree+505528*nOne≤169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1104060*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:14755819812-18532*zDen+43803*degY+59520*nThree-15392*nOne≤16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+36100*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:4445004866-6002*zDen+13084*degY+17834*nThree+14064*nOne≤5003*(degK-4*db-2*dt)+4832*(degU-db-dt)+164*(degR-db)+32570*nLow+70*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:29675309596-40052*zDen+87213*degY+118864*nThree+106380*nOne≤33276*(degK-4*db-2*dt)+32252*(degU-db-dt)+1008*(degR-db)+195340*nLow+500*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have qs:1001150832281620-1237130972*zDen+2948558833*degY+5529041684*db+3175875800*dt+1047598700*δ+3999999992*nThree+913998956*nOne≤1091146610*degK+1143508436*degU+20946808*degR+4000002048*nLow+18740732*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
