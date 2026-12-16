import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4864BigK2
import ProximityPrize.SubmissionBinaryLower.G4864BigK4
import ProximityPrize.SubmissionBinaryLower.G4864BigK5

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch64Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=64) (b1 : 65536+zDen≤8*degY) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 64 ⟨10445,14316,6811,6974,24700,412,656,0,0,0,49400,50458,32357,0,488⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4564Big
  simp only [Weight.score] at paid0
  have paid1 := all 64 ⟨32248,41883,19952,21569,74100,1213,1974,0,0,0,88549,149287,97071,0,1522⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4864BigK2
  simp only [Weight.score] at paid1
  have paid2 := all 64 ⟨107451,139566,66507,71939,247000,3064,6578,0,0,0,297174,551994,252736,0,5071⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4864BigK4
  simp only [Weight.score] at paid2
  have paid3 := all 64 ⟨32248,41883,19952,21569,74100,955,1974,0,0,0,89200,100223,15031,0,1522⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4864BigK5
  simp only [Weight.score] at paid3
  have level : 64≤ H := by clear * - hh;omega
  have b0 : 4*zDen+128≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 14454704128+6250*zDen+44070*degY+98800*nThree+64714*nOne ≤ 10445*(degK-4*db-2*dt)+28632*(degU-db-dt)+13622*(degR-db)+100916*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 87076353536+33384*zDen+263225*degY+354196*nThree+388284*nOne ≤ 64496*(degK-4*db-2*dt)+167532*(degU-db-dt)+79808*(degR-db)+597148*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 290343989760+115564*zDen+878445*degY+1188696*nThree+1010944*nOne ≤ 214902*(degK-4*db-2*dt)+558264*(degU-db-dt)+266028*(degR-db)+2207976*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 87076353536+34416*zDen+263483*degY+356800*nThree+60124*nOne ≤ 64496*(degK-4*db-2*dt)+167532*(degU-db-dt)+79808*(degR-db)+400892*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
  · rw [max_eq_right cut] at hs41
    have q0 : 14454704128-17174*zDen+44070*degY+98800*nThree+64714*nOne ≤ 16301*(degK-4*db-2*dt)+16920*(degU-db-dt)+1910*(degR-db)+100916*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 87076353536-112728*zDen+263225*degY+354196*nThree+388284*nOne ≤ 101024*(degK-4*db-2*dt)+94476*(degU-db-dt)+6752*(degR-db)+597148*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 290343989760-371252*zDen+878445*degY+1188696*nThree+1010944*nOne ≤ 336606*(degK-4*db-2*dt)+314856*(degU-db-dt)+22620*(degR-db)+2207976*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 87076353536-111696*zDen+263483*degY+356800*nThree+60124*nOne ≤ 101024*(degK-4*db-2*dt)+94476*(degU-db-dt)+6752*(degR-db)+400892*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
