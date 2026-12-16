import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G45256Big
import ProximityPrize.SubmissionBinaryLower.GZ47256Big
import ProximityPrize.SubmissionBinaryLower.G48256BigK2
import ProximityPrize.SubmissionBinaryLower.G48256BigK4

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch256Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=256) (b1 : 3072≤ degY) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 256 ⟨10811,13906,6694,7288,24700,444,698,0,0,0,47456,51814,32357,0,501⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256Big
  simp only [Weight.score] at paid0
  have paid1 := all 256 ⟨21628,27775,13355,14674,49400,891,1435,0,0,0,54850,119137,59572,0,993⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ47256Big
  simp only [Weight.score] at paid1
  have paid2 := all 256 ⟨33012,41105,20359,21364,74100,1236,1992,0,0,0,88549,97087,43716,0,1513⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256BigK2
  simp only [Weight.score] at paid2
  have paid3 := all 256 ⟨10824,13885,6678,7323,24700,445,710,0,0,0,29760,38535,12811,0,499⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256BigK4
  simp only [Weight.score] at paid3
  have level : 256≤ H := by clear * - hh;omega
  have b0 : 4*zDen+512≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne ≤ 21622*(degK-4*db-2*dt)+55624*(degU-db-dt)+26776*(degR-db)+207256*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 14695635712+6285*zDen+43964*degY+54850*nThree+59572*nOne ≤ 10814*(degK-4*db-2*dt)+27775*(degU-db-dt)+13355*(degR-db)+119137*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 87501512704+34856*zDen+263391*degY+354196*nThree+174864*nOne ≤ 66024*(degK-4*db-2*dt)+164420*(degU-db-dt)+81436*(degR-db)+388348*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 7340738048+3077*zDen+21969*degY+29760*nThree+12811*nOne ≤ 5412*(degK-4*db-2*dt)+13885*(degU-db-dt)+6678*(degR-db)+38535*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
  · rw [max_eq_right cut] at hs41
    have q0 : 29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne ≤ 33646*(degK-4*db-2*dt)+31576*(degU-db-dt)+2728*(degR-db)+207256*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 14695635712-17547*zDen+43964*degY+54850*nThree+59572*nOne ≤ 16772*(degK-4*db-2*dt)+15859*(degU-db-dt)+1439*(degR-db)+119137*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 87501512704-110392*zDen+263391*degY+354196*nThree+174864*nOne ≤ 102336*(degK-4*db-2*dt)+91796*(degU-db-dt)+8812*(degR-db)+388348*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 7340738048-8899*zDen+21969*degY+29760*nThree+12811*nOne ≤ 8406*(degK-4*db-2*dt)+7897*(degU-db-dt)+690*(degR-db)+38535*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
