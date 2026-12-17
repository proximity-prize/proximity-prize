import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row5
import ProximityPrize.SubmissionBinaryLower.G48128MidK2
import ProximityPrize.SubmissionBinaryLower.G48128MidK5
import ProximityPrize.SubmissionBinaryLower.G49128MidK5
import ProximityPrize.SubmissionBinaryLower.Net49128MidK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet49128Mid {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
    (hh:H=128) (b1:degY≤4352) (cm:100*joint≤43000+59*degY):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 128 ⟨11032,13699,6800,7274,24700,556,742,0,0,0,29516,38505,20673,29517,481⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48128MidK2.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 128 ⟨108893,138138,67659,72809,247000,5283,6618,0,0,0,494000,647170,323570,317463,5151⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48128MidK5.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 128 ⟨1089024,1380981,673286,738340,2470000,59232,71868,0,0,0,2965969,3736343,889691,2672516,50097⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49128MidK5.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 128 ⟨10445,14272,6542,7614,24700,596,742,0,0,0,29724,54278,23449,26066,518⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49128MidK0
  simp only [Weight.score] at paid3
  have paid4:=all 128 ⟨104101,142900,65314,76370,247000,5961,7429,0,0,0,297211,461251,179414,260272,5184⟩ 1234 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50128MidU0
  simp only [Weight.score] at paid4
  have paidS:=guard 128 ⟨283499765,401080688,170656455,222816180,684580250,13929985,23169683,1987761,0,0,823316606,1000000512,280186008,727258231,13797143⟩ 3741664 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row5
  simp only [Weight.score] at paidS
  have level:128≤ H:=by clear * - hh;omega
  have b0:4*zDen+256≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:184155799450+85425*zDen+115518*degY+737900*nThree+516825*nOne≤137900*(degK-4*db-2*dt)+342475*(degU-db-dt)+170000*(degR-db)+962625*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:7351002479800+2701400*zDen+3133333*degY+49400000*nThree+32357000*nOne≤5444650*(degK-4*db-2*dt)+13813800*(degU-db-dt)+6765900*(degR-db)+64717000*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:73895858951200+30035700*zDen+61539831*degY+296596900*nThree+88969100*nOne≤54451200*(degK-4*db-2*dt)+138098100*(degU-db-dt)+67328600*(degR-db)+373634300*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:370535376200+134100*zDen+322628*degY+1486200*nThree+1172450*nOne≤261125*(degK-4*db-2*dt)+713600*(degU-db-dt)+327100*(degR-db)+2713900*nLow+5850*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:7417225494400+2685900*zDen+6473327*degY+29721100*nThree+17941400*nOne≤5205050*(degK-4*db-2*dt)+14290000*(degU-db-dt)+6531400*(degR-db)+46125100*nLow+123400*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have qs:20598322553897400+8582712500*zDen+17908345646*degY+113873667300*db+65464714100*dt+21545757700*δ+82331660600*nThree+28018600800*nOne≤14174988250*degK+40108068800*degU+17065645500*degR+100000051200*nLow+374166400*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
  · rw [max_eq_right cut] at hs41
    have q0:184155799450-203175*zDen+115518*degY+737900*nThree+516825*nOne≤210050*(degK-4*db-2*dt)+198175*(degU-db-dt)+25700*(degR-db)+962625*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1:7351002479800-9661000*zDen+3133333*degY+49400000*nThree+32357000*nOne≤8535250*(degK-4*db-2*dt)+7632600*(degU-db-dt)+584700*(degR-db)+64717000*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2:73895858951200-90197100*zDen+61539831*degY+296596900*nThree+88969100*nOne≤84509400*(degK-4*db-2*dt)+77981700*(degU-db-dt)+7212200*(degR-db)+373634300*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3:370535376200-487500*zDen+322628*degY+1486200*nThree+1172450*nOne≤416525*(degK-4*db-2*dt)+402800*(degU-db-dt)+16300*(degR-db)+2713900*nLow+5850*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4:7417225494400-9755700*zDen+6473327*degY+29721100*nThree+17941400*nOne≤8315450*(degK-4*db-2*dt)+8069200*(degU-db-dt)+310600*(degR-db)+46125100*nLow+123400*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have qs:20598322553897400+17908345646*degY+113873667300*db+65464714100*dt+21545757700*δ+82331660600*nThree+28018600800*nOne≤24530430700*zDen+22453274050*degK+23551497200*degU+509073900*degR+100000051200*nLow+374166400*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level,cm]
    exact .c5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
