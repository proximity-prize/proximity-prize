import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48512TwoK1

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch512Two {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=512) (b1 : degY=2048) (b2 : zDen=0) (cm : joint≤256) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,49400,50414,32357,49400,498⟩ (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG45512Two
  simp only [Weight.score] at paid0
  have paid1 := all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,29760,38543,12811,49400,498⟩ (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG48512TwoK1
  simp only [Weight.score] at paid1
  have level : 512≤ H := by clear * - hh;omega
  have b0 : 4*zDen+1024≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 14725769216+6202*zDen+43917*degY+98800*nThree+64714*nOne ≤ 10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+100828*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 14725769216+6202*zDen+43917*degY+59520*nThree+25622*nOne ≤ 10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+77086*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    exact .c14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1)
  · rw [max_eq_right cut] at hs41
    have q0 : 14725769216-17702*zDen+43917*degY+98800*nThree+64714*nOne ≤ 16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+100828*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 14725769216-17702*zDen+43917*degY+59520*nThree+25622*nOne ≤ 16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+77086*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    exact .c14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
