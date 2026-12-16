import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4864MidK2
import ProximityPrize.SubmissionBinaryLower.G4864MidK3
import ProximityPrize.SubmissionBinaryLower.G4864MidK4

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch64Mid {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=64) (b1 : degY≤8320) (cm : 3*joint≤8448+degY) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 64 ⟨10541,14190,7127,7063,17266,912,662,0,0,0,49400,50428,32357,24314,493⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4564Mid
  simp only [Weight.score] at paid0
  have paid1 := all 64 ⟨32580,41581,20902,21767,51696,2706,1994,0,0,0,88549,150584,97071,72345,1537⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4864MidK2
  simp only [Weight.score] at paid1
  have paid2 := all 64 ⟨108515,138516,69676,72641,172322,9018,6644,0,0,0,297174,551762,252416,241147,5121⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4864MidK3
  simp only [Weight.score] at paid2
  have paid3 := all 64 ⟨32580,41581,20902,21767,51696,2706,1994,0,0,0,89199,100887,15623,72345,1537⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4864MidK4
  simp only [Weight.score] at paid3
  have level : 64≤ H := by clear * - hh;omega
  have b0 : 4*zDen+128≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 88454650368+35100*zDen+76141*degY+592800*nThree+388284*nOne ≤ 63246*(degK-4*db-2*dt)+170280*(degU-db-dt)+85524*(degR-db)+605136*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 88668995072+30744*zDen+75341*degY+354196*nThree+388284*nOne ≤ 65160*(degK-4*db-2*dt)+166324*(degU-db-dt)+83608*(degR-db)+602336*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 887237406720+309096*zDen+753599*degY+3566088*nThree+3028992*nOne ≤ 651090*(degK-4*db-2*dt)+1662192*(degU-db-dt)+836112*(degR-db)+6621144*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3 : 88668995072+30744*zDen+75341*degY+356796*nThree+62492*nOne ≤ 65160*(degK-4*db-2*dt)+166324*(degU-db-dt)+83608*(degR-db)+403548*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    exact .c3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
  · rw [max_eq_right cut] at hs41
    have q0 : 88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne ≤ 98742*(degK-4*db-2*dt)+99288*(degU-db-dt)+14532*(degR-db)+605136*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 88668995072-116808*zDen+75341*degY+354196*nThree+388284*nOne ≤ 102048*(degK-4*db-2*dt)+92548*(degU-db-dt)+9832*(degR-db)+602336*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 887237406720-1165752*zDen+753599*degY+3566088*nThree+3028992*nOne ≤ 1019802*(degK-4*db-2*dt)+924768*(degU-db-dt)+98688*(degR-db)+6621144*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3 : 88668995072-116808*zDen+75341*degY+356796*nThree+62492*nOne ≤ 102048*(degK-4*db-2*dt)+92548*(degU-db-dt)+9832*(degR-db)+403548*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    exact .c3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
