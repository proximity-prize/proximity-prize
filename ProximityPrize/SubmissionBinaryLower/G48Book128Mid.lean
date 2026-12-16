import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48128MidK2
import ProximityPrize.SubmissionBinaryLower.G48128MidK5
import ProximityPrize.SubmissionBinaryLower.G48128MidK6
import ProximityPrize.SubmissionBinaryLower.G48128MidK7
import ProximityPrize.SubmissionBinaryLower.G48128MidK8

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch128Mid {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=128) (b1 : degY≤4352) (cm : 100*joint≤43000+59*degY) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 128 ⟨11032,13699,6800,7274,24700,556,742,0,0,0,29516,38505,20673,29517,481⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48128MidK2
  simp only [Weight.score] at paid0
  have paid1 := all 128 ⟨108893,138138,67659,72809,247000,5283,6618,0,0,0,494000,647170,323570,317463,5151⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48128MidK5
  simp only [Weight.score] at paid1
  have paid2 := all 128 ⟨326718,414313,201991,221473,741000,17762,21554,0,0,0,891525,1656185,758496,801728,15031⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48128MidK6
  simp only [Weight.score] at paid2
  have paid3 := all 128 ⟨108916,138115,67330,73813,247000,5921,7184,0,0,0,297307,372955,86516,267241,5011⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48128MidK7
  simp only [Weight.score] at paid3
  have paid4 := all 128 ⟨326718,414299,201980,221507,741000,17777,21567,0,0,0,888242,1935152,967664,801779,15028⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48128MidK8
  simp only [Weight.score] at paid4
  have level : 128≤ H := by clear * - hh;omega
  have b0 : 4*zDen+256≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 184155799450+85425*zDen+115518*degY+737900*nThree+516825*nOne ≤ 137900*(degK-4*db-2*dt)+342475*(degU-db-dt)+170000*(degR-db)+962625*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 7351002479800+2701400*zDen+3133333*degY+49400000*nThree+32357000*nOne ≤ 5444650*(degK-4*db-2*dt)+13813800*(degU-db-dt)+6765900*(degR-db)+64717000*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 22167510950400+9005100*zDen+18462723*degY+89152500*nThree+75849600*nOne ≤ 16335900*(degK-4*db-2*dt)+41431300*(degU-db-dt)+20199100*(degR-db)+165618500*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3 : 7388558710600+2999100*zDen+6153981*degY+29730700*nThree+8651600*nOne ≤ 5445800*(degK-4*db-2*dt)+13811500*(degU-db-dt)+6733000*(degR-db)+37295500*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4 : 11084357393100+4506100*zDen+9230457*degY+44412100*nThree+48383200*nOne ≤ 8167950*(degK-4*db-2*dt)+20714950*(degU-db-dt)+10099000*(degR-db)+96757600*nLow := by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    exact .c5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4)
  · rw [max_eq_right cut] at hs41
    have q0 : 184155799450-203175*zDen+115518*degY+737900*nThree+516825*nOne ≤ 210050*(degK-4*db-2*dt)+198175*(degU-db-dt)+25700*(degR-db)+962625*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 7351002479800-9661000*zDen+3133333*degY+49400000*nThree+32357000*nOne ≤ 8535250*(degK-4*db-2*dt)+7632600*(degU-db-dt)+584700*(degR-db)+64717000*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 22167510950400-27069300*zDen+18462723*degY+89152500*nThree+75849600*nOne ≤ 25354500*(degK-4*db-2*dt)+23394100*(degU-db-dt)+2161900*(degR-db)+165618500*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3 : 7388558710600-9027300*zDen+6153981*degY+29730700*nThree+8651600*nOne ≤ 8452400*(degK-4*db-2*dt)+7798300*(degU-db-dt)+719800*(degR-db)+37295500*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4 : 11084357393100-13527500*zDen+9230457*degY+44412100*nThree+48383200*nOne ≤ 12676350*(degK-4*db-2*dt)+11698150*(degU-db-dt)+1082200*(degR-db)+96757600*nLow := by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    exact .c5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
