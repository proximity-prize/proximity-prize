import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row12
import ProximityPrize.SubmissionBinaryLower.Sphere51Row11
import ProximityPrize.SubmissionBinaryLower.G45256Big
import ProximityPrize.SubmissionBinaryLower.GZ47256Big
import ProximityPrize.SubmissionBinaryLower.G49256BigK4
import ProximityPrize.SubmissionBinaryLower.Net49256BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50512BigU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet49256Big {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
    (hh:H=256) (b1:3072≤ degY) (cm:3584≤degY∨joint≤1250):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 256 ⟨10811,13906,6694,7288,24700,444,698,0,0,0,47456,51814,32357,0,501⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Big.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 256 ⟨21628,27775,13355,14674,49400,891,1435,0,0,0,54850,119137,59572,0,993⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validGZ47256Big.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 256 ⟨10813,13918,6698,7274,24700,443,695,0,0,0,29760,18050,-7696,0,502⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49256BigK4.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 256 ⟨10336,14381,6473,7595,24700,474,746,0,0,0,29724,54273,23444,0,514⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256BigK0
  simp only [Weight.score] at paid3
  have paid4:=all 256 ⟨10308,14409,6461,7610,24700,476,748,0,0,0,29723,44862,14109,0,515⟩ 124 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256BigU0
  simp only [Weight.score] at paid4
  have paidS:=guard 256 ⟨338889714,492585748,206606500,267837190,831475257,16229035,27658623,2705174,0,0,999999998,1000000512,150130293,0,16565256⟩ 4598615 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row12
  simp only [Weight.score] at paidS
  have level:256≤ H:=by clear * - hh;omega
  have b0:4*zDen+512≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne≤21622*(degK-4*db-2*dt)+55624*(degU-db-dt)+26776*(degR-db)+207256*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:14695635712+6285*zDen+43964*degY+54850*nThree+59572*nOne≤10814*(degK-4*db-2*dt)+27775*(degU-db-dt)+13355*(degR-db)+119137*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:29302119424+11948*zDen+87815*degY+119040*nThree-30784*nOne≤21626*(degK-4*db-2*dt)+55672*(degU-db-dt)+26792*(degR-db)+72200*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:7375874560+2800*zDen+21883*degY+29724*nThree+23444*nOne≤5168*(degK-4*db-2*dt)+14381*(degU-db-dt)+6473*(degR-db)+54273*nLow+117*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have q4:29509791744+11120*zDen+87509*degY+118892*nThree+56436*nOne≤20616*(degK-4*db-2*dt)+57636*(degU-db-dt)+25844*(degR-db)+179448*nLow+496*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level]
    have qs:995008855800832+419735724*zDen+2959096443*degY+5507886704*db+3178746168*dt+1070339152*δ+3999999992*nThree+600521172*nOne≤677779428*degK+1970342992*degU+826426000*degR+4000002048*nLow+18394460*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
    have sharp:3584≤degY ∨ 249033182980402+105097989*zDen+739200043*degY+1379994603*db+794929900*dt+264696281*δ+999999998*nThree+150239231*nOne≤169875740*degK+491732476*degU+208759167*degR+1000000512*nLow+4569257*back:=by
      rcases cm with far|cm
      · exact .inl far
      right
      have paid2S:=guard 256 ⟨339751480,491732476,208759167,268159257,831483752,17840543,27674715,2685599,0,0,999999998,1000000512,150239231,813206743,16600414⟩ 4569257 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row11
      simp only [Weight.score] at paid2S
      linarith only [hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
    exact .c12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs) (by exact_mod_cast sharp)
  · rw [max_eq_right cut] at hs41
    have q0:29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne≤33646*(degK-4*db-2*dt)+31576*(degU-db-dt)+2728*(degR-db)+207256*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:14695635712-17547*zDen+43964*degY+54850*nThree+59572*nOne≤16772*(degK-4*db-2*dt)+15859*(degU-db-dt)+1439*(degR-db)+119137*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:29302119424-36244*zDen+87815*degY+119040*nThree-30784*nOne≤33674*(degK-4*db-2*dt)+31576*(degU-db-dt)+2696*(degR-db)+72200*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:7375874560-9536*zDen+21883*degY+29724*nThree+23444*nOne≤8252*(degK-4*db-2*dt)+8213*(degU-db-dt)+305*(degR-db)+54273*nLow+117*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have q4:29509791744-38320*zDen+87509*degY+118892*nThree+56436*nOne≤32976*(degK-4*db-2*dt)+32916*(degU-db-dt)+1124*(degR-db)+179448*nLow+496*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level]
    have qs:995008855800832-1170528852*zDen+2959096443*degY+5507886704*db+3178746168*dt+1070339152*δ+3999999992*nThree+600521172*nOne≤1075345572*degK+1175210704*degU+31293712*degR+4000002048*nLow+18394460*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
    have sharp:3584≤degY ∨ 249033182980402-293311947*zDen+739200043*degY+1379994603*db+794929900*dt+264696281*δ+999999998*nThree+150239231*nOne≤269478224*degK+292527508*degU+9554199*degR+1000000512*nLow+4569257*back:=by
      rcases cm with far|cm
      · exact .inl far
      right
      have paid2S:=guard 256 ⟨339751480,491732476,208759167,268159257,831483752,17840543,27674715,2685599,0,0,999999998,1000000512,150239231,813206743,16600414⟩ 4569257 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row11
      simp only [Weight.score] at paid2S
      linarith only [hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
    exact .c12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs) (by exact_mod_cast sharp)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
