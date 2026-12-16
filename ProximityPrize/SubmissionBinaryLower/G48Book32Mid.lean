import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4832MidK1
import ProximityPrize.SubmissionBinaryLower.G4832MidK3
import ProximityPrize.SubmissionBinaryLower.G4832MidK4

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch32Mid {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=32) (b1 : degY≤15104) (cm : 3*joint≤17408+degY) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 32 ⟨54350,69211,33744,39658,123500,6658,5220,0,0,0,147582,323630,161785,245980,2091⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4532Mid
  simp only [Weight.score] at paid0
  have paid1 := all 32 ⟨10894,13867,6748,7907,24700,1332,1044,0,0,0,29516,50030,32357,49196,419⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4832MidK1
  simp only [Weight.score] at paid1
  have paid2 := all 32 ⟨10894,13867,6748,7907,24700,1332,1044,0,0,0,49400,64774,32357,49196,419⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4832MidK3
  simp only [Weight.score] at paid2
  have paid3 := all 32 ⟨10894,13867,6748,7907,24700,1332,1044,0,0,0,29743,17673,-9746,49196,419⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4832MidK4
  simp only [Weight.score] at paid3
  have level : 32≤ H := by clear * - hh;omega
  have b0 : 4*zDen+64≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 444679378432+273996*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 326100*(degK-4*db-2*dt)+830532*(degU-db-dt)+404928*(degR-db)+3883560*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 88776072704+54288*zDen+69223*degY+354192*nThree+388284*nOne ≤ 65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+600360*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 88776072704+54288*zDen+69223*degY+592800*nThree+388284*nOne ≤ 65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+777288*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3 : 88776072704+54288*zDen+69223*degY+356916*nThree-116952*nOne ≤ 65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+212076*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    exact .c1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
  · rw [max_eq_right cut] at hs41
    have q0 : 444679378432-328212*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 476652*(degK-4*db-2*dt)+529428*(degU-db-dt)+103824*(degR-db)+3883560*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 88776072704-66384*zDen+69223*degY+354192*nThree+388284*nOne ≤ 95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+600360*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 88776072704-66384*zDen+69223*degY+592800*nThree+388284*nOne ≤ 95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+777288*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3 : 88776072704-66384*zDen+69223*degY+356916*nThree-116952*nOne ≤ 95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+212076*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    exact .c1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
