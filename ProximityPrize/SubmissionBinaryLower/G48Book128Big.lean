import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48128BigK2
import ProximityPrize.SubmissionBinaryLower.G48128BigK4
import ProximityPrize.SubmissionBinaryLower.G48128BigK5
import ProximityPrize.SubmissionBinaryLower.G48128BigK6

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch128Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=128) (b1 : 4608≤ degY) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 128 ⟨32969,41148,20139,21518,74100,1132,2221,0,0,0,88549,114738,61630,0,1436⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48128BigK2
  simp only [Weight.score] at paid0
  have paid1 := all 128 ⟨108341,138668,66072,72457,247000,2774,6585,0,0,0,494000,647148,323570,0,5125⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48128BigK4
  simp only [Weight.score] at paid1
  have paid2 := all 128 ⟨108058,138959,66779,72799,247000,4082,6874,0,0,0,297175,552033,252786,0,5035⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48128BigK5
  simp only [Weight.score] at paid2
  have paid3 := all 128 ⟨10820,13897,6664,7285,24700,404,693,0,0,0,29730,37162,8514,0,503⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48128BigK6
  simp only [Weight.score] at paid3
  have level : 128≤ H := by clear * - hh;omega
  have b0 : 4*zDen+256≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 43681099008+20738*zDen+132556*degY+177098*nThree+123260*nOne ≤ 32969*(degK-4*db-2*dt)+82296*(degU-db-dt)+40278*(degR-db)+229476*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 290519740928+112520*zDen+877601*degY+1976000*nThree+1294280*nOne ≤ 216682*(degK-4*db-2*dt)+554672*(degU-db-dt)+264288*(degR-db)+2588592*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 292719801344+119044*zDen+878183*degY+1188700*nThree+1011144*nOne ≤ 216116*(degK-4*db-2*dt)+555836*(degU-db-dt)+267116*(degR-db)+2208132*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 29253528064+11928*zDen+87833*degY+118920*nThree+34056*nOne ≤ 21640*(degK-4*db-2*dt)+55588*(degU-db-dt)+26656*(degR-db)+148648*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
  · rw [max_eq_right cut] at hs41
    have q0 : 43681099008-48190*zDen+132556*degY+177098*nThree+123260*nOne ≤ 50201*(degK-4*db-2*dt)+47832*(degU-db-dt)+5814*(degR-db)+229476*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 290519740928-379480*zDen+877601*degY+1976000*nThree+1294280*nOne ≤ 339682*(degK-4*db-2*dt)+308672*(degU-db-dt)+18288*(degR-db)+2588592*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 292719801344-364316*zDen+878183*degY+1188700*nThree+1011144*nOne ≤ 336956*(degK-4*db-2*dt)+314156*(degU-db-dt)+25436*(degR-db)+2208132*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 29253528064-36360*zDen+87833*degY+118920*nThree+34056*nOne ≤ 33712*(degK-4*db-2*dt)+31444*(degU-db-dt)+2512*(degR-db)+148648*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
