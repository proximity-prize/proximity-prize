import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G451024One
import ProximityPrize.SubmissionBinaryLower.G481024OneK2

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch1024One {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=1024) (b1 : degY=2048) (b2 : zDen=0) (cm : joint≤1) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 1024 ⟨10872,13837,6706,7337,24700,482,702,0,0,0,49400,50406,32357,49400,504⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG451024One
  simp only [Weight.score] at paid0
  have paid1 := all 1024 ⟨10872,13837,6706,7337,24700,482,702,0,0,0,29760,38535,12811,35149,504⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG481024OneK2
  simp only [Weight.score] at paid1
  have level : 1024≤ H := by clear * - hh;omega
  have b0 : 4*zDen+2048≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 14726491664+5954*zDen+43867*degY+98800*nThree+64714*nOne ≤ 10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+100812*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 14726520166+5954*zDen+43867*degY+59520*nThree+25622*nOne ≤ 10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+77070*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    exact .c15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1)
  · rw [max_eq_right cut] at hs41
    have q0 : 14726491664-18238*zDen+43867*degY+98800*nThree+64714*nOne ≤ 16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+100812*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 14726520166-18238*zDen+43867*degY+59520*nThree+25622*nOne ≤ 16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+77070*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    exact .c15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
