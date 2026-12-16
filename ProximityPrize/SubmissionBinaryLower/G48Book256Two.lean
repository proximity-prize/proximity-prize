import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48256TwoK1
import ProximityPrize.SubmissionBinaryLower.G48256TwoK2

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch256Two {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=256) (b1 : degY=1024) (b2 : zDen=0) (cm : joint≤128) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256Two
  simp only [Weight.score] at paid0
  have paid1 := all 256 ⟨108700,138331,67562,73295,247000,5672,6958,0,0,0,274251,595702,297861,335124,5054⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256TwoK1
  simp only [Weight.score] at paid1
  have paid2 := all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,29743,17618,-9757,31799,503⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256TwoK2
  simp only [Weight.score] at paid2
  have level : 256≤ H := by clear * - hh;omega
  have b0 : 4*zDen+512≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 7374937216+2942*zDen+21917*degY+49400*nThree+32357*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 147617040384+58102*zDen+438097*degY+548502*nThree+595722*nOne ≤ 108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1191404*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 7374937216+2942*zDen+21917*degY+29743*nThree-9757*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    exact .c8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
  · rw [max_eq_right cut] at hs41
    have q0 : 7374937216-9130*zDen+21917*degY+49400*nThree+32357*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 147617040384-184490*zDen+438097*degY+548502*nThree+595722*nOne ≤ 169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1191404*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 7374937216-9130*zDen+21917*degY+29743*nThree-9757*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    exact .c8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
