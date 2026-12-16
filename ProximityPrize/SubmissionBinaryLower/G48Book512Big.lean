import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G45512Big
import ProximityPrize.SubmissionBinaryLower.G48512BigK2
import ProximityPrize.SubmissionBinaryLower.G48512BigK4
import ProximityPrize.SubmissionBinaryLower.G48512BigK5

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch512Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=512 ∨ 1024≤ H) (b1 : 3072≤ degY) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 0 ⟨10857,13874,6677,7296,24700,420,694,0,0,0,49400,50428,32357,0,505⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45512Big
  simp only [Weight.score] at paid0
  have paid1 := all 0 ⟨10941,13790,6719,7235,24700,423,696,0,0,0,29516,32387,14727,0,501⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48512BigK2
  simp only [Weight.score] at paid1
  have paid2 := all 0 ⟨32561,41556,20061,21963,74100,1309,2092,0,0,0,89152,165634,75852,0,1512⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48512BigK4
  simp only [Weight.score] at paid2
  have paid3 := all 0 ⟨10857,13874,6677,7296,24700,420,694,0,0,0,29744,17549,-9834,0,505⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48512BigK5
  simp only [Weight.score] at paid3
  have level : 512≤ H := by clear * - hh;omega
  have b0 : 4*zDen+1024≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 29304926208+11792*zDen+87775*degY+197600*nThree+129428*nOne ≤ 21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+201712*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 14632542208+6020*zDen+43928*degY+59032*nThree+29454*nOne ≤ 10941*(degK-4*db-2*dt)+27580*(degU-db-dt)+13438*(degR-db)+64774*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 88135000064+35852*zDen+263339*degY+356608*nThree+303408*nOne ≤ 65122*(degK-4*db-2*dt)+166224*(degU-db-dt)+80244*(degR-db)+662536*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 29304926208+11792*zDen+87775*degY+118976*nThree-39336*nOne ≤ 21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+70196*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c16m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
  · rw [max_eq_right cut] at hs41
    have q0 : 29304926208-36688*zDen+87775*degY+197600*nThree+129428*nOne ≤ 33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+201712*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 14632542208-18028*zDen+43928*degY+59032*nThree+29454*nOne ≤ 16953*(degK-4*db-2*dt)+15556*(degU-db-dt)+1414*(degR-db)+64774*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 88135000064-109300*zDen+263339*degY+356608*nThree+303408*nOne ≤ 101410*(degK-4*db-2*dt)+93648*(degU-db-dt)+7668*(degR-db)+662536*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 29304926208-36688*zDen+87775*degY+118976*nThree-39336*nOne ≤ 33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+70196*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c16m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
