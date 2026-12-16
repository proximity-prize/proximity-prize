import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48256FiveK2
import ProximityPrize.SubmissionBinaryLower.G48256FiveK4
import ProximityPrize.SubmissionBinaryLower.G48256FiveK5
import ProximityPrize.SubmissionBinaryLower.G48256FiveK6
import ProximityPrize.SubmissionBinaryLower.G48256FiveK7

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch256Five {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=256) (b1 : degY=2560) (b2 : zDen=512) (cm : joint≤1600) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256Five
  simp only [Weight.score] at paid0
  have paid1 := all 256 ⟨33037,41094,20410,21577,74100,1381,1993,0,0,0,88549,97101,43654,74100,1514⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256FiveK2
  simp only [Weight.score] at paid1
  have paid2 := all 256 ⟨108216,138793,67019,73433,247000,4646,7182,0,0,0,297175,552016,252774,97384,4968⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256FiveK4
  simp only [Weight.score] at paid2
  have paid3 := all 256 ⟨32533,41628,20194,22007,74100,1587,2146,0,0,0,89210,84174,0,64087,1496⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256FiveK5
  simp only [Weight.score] at paid3
  have paid4 := all 256 ⟨108406,138611,67379,73404,247000,5376,7109,0,0,0,297609,692896,435730,236852,4998⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256FiveK6
  simp only [Weight.score] at paid4
  have paid5 := all 256 ⟨32456,41653,20096,22039,74100,1390,2166,0,0,0,88824,193522,96766,26275,1487⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256FiveK7
  simp only [Weight.score] at paid5
  have level : 256≤ H := by clear * - hh;omega
  have b0 : 4*zDen+512≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 7328129088+2942*zDen+21917*degY+49400*nThree+32357*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 87580921856+35248*zDen+263225*degY+354196*nThree+174616*nOne ≤ 66074*(degK-4*db-2*dt)+164376*(degU-db-dt)+81640*(degR-db)+388404*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 146966644736+62956*zDen+439513*degY+594350*nThree+505548*nOne ≤ 108216*(degK-4*db-2*dt)+277586*(degU-db-dt)+134038*(degR-db)+1104032*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3 : 88093952256+36792*zDen+263397*degY+356840*nThree ≤ 65066*(degK-4*db-2*dt)+166512*(degU-db-dt)+80776*(degR-db)+336696*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4 : 146867388416+60898*zDen+438833*degY+595218*nThree+871460*nOne ≤ 108406*(degK-4*db-2*dt)+277222*(degU-db-dt)+134758*(degR-db)+1385792*nLow := by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have q5 : 88197557504+38072*zDen+263783*degY+355296*nThree+387064*nOne ≤ 64912*(degK-4*db-2*dt)+166612*(degU-db-dt)+80384*(degR-db)+774088*nLow := by
      linarith only [hk,hc,hl,hi,paid5,hs41,level,cm]
    exact .c11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast q5)
  · rw [max_eq_right cut] at hs41
    have q0 : 7328129088-9130*zDen+21917*degY+49400*nThree+32357*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 87580921856-110096*zDen+263225*degY+354196*nThree+174616*nOne ≤ 102410*(degK-4*db-2*dt)+91704*(degU-db-dt)+8968*(degR-db)+388404*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 146966644736-175508*zDen+439513*degY+594350*nThree+505548*nOne ≤ 167832*(degK-4*db-2*dt)+158354*(degU-db-dt)+14806*(degR-db)+1104032*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    have q3 : 88093952256-106824*zDen+263397*degY+356840*nThree ≤ 100970*(degK-4*db-2*dt)+94704*(degU-db-dt)+8968*(degR-db)+336696*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level,cm]
    have q4 : 146867388416-179006*zDen+438833*degY+595218*nThree+871460*nOne ≤ 168382*(degK-4*db-2*dt)+157270*(degU-db-dt)+14806*(degR-db)+1385792*nLow := by
      linarith only [hk,hc,hl,hi,paid4,hs41,level,cm]
    have q5 : 88197557504-104680*zDen+263783*degY+355296*nThree+387064*nOne ≤ 100600*(degK-4*db-2*dt)+95236*(degU-db-dt)+9008*(degR-db)+774088*nLow := by
      linarith only [hk,hc,hl,hi,paid5,hs41,level,cm]
    exact .c11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast q5)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
