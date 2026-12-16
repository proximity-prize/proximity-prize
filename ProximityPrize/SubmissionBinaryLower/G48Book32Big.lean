import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G4832BigK2
import ProximityPrize.SubmissionBinaryLower.G4832BigK4
import ProximityPrize.SubmissionBinaryLower.G4832BigK5
import ProximityPrize.SubmissionBinaryLower.G4832BigK6

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch32Big {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=32) (b1 : 15104≤ degY) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 32 ⟨108701,138308,61447,74645,247000,227,7719,0,0,0,295165,493723,323570,0,4864⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4832BigK2
  simp only [Weight.score] at paid0
  have paid1 := all 32 ⟨10869,13862,6152,7440,24700,24,772,0,0,0,49070,64744,32357,0,486⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4832BigK4
  simp only [Weight.score] at paid1
  have paid2 := all 32 ⟨31806,42311,20062,20893,74100,625,1723,0,0,0,89152,165546,75738,0,1557⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4832BigK5
  simp only [Weight.score] at paid2
  have paid3 := all 32 ⟨31932,42199,19824,21104,74100,544,1810,0,0,0,89210,84144,0,0,1543⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4832BigK6
  simp only [Weight.score] at paid3
  have level : 32≤ H := by clear * - hh;omega
  have b0 : 4*zDen+64≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 285406598016+134884*zDen+885629*degY+1180660*nThree+1294280*nOne ≤ 217402*(degK-4*db-2*dt)+553232*(degU-db-dt)+245788*(degR-db)+1974892*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 14252294400+6724*zDen+44285*degY+98140*nThree+64714*nOne ≤ 10869*(degK-4*db-2*dt)+27724*(degU-db-dt)+12304*(degR-db)+129488*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 42944540352+15266*zDen+131539*degY+178304*nThree+151476*nOne ≤ 31806*(degK-4*db-2*dt)+84622*(degU-db-dt)+40124*(degR-db)+331092*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 85832468736+31924*zDen+263453*degY+356840*nThree ≤ 63864*(degK-4*db-2*dt)+168796*(degU-db-dt)+79296*(degR-db)+336576*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
  · rw [max_eq_right cut] at hs41
    have q0 : 285406598016-332060*zDen+885629*degY+1180660*nThree+1294280*nOne ≤ 334138*(degK-4*db-2*dt)+319760*(degU-db-dt)+12316*(degR-db)+1974892*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1 : 14252294400-16604*zDen+44285*degY+98140*nThree+64714*nOne ≤ 16701*(degK-4*db-2*dt)+16060*(degU-db-dt)+640*(degR-db)+129488*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2 : 42944540352-59470*zDen+131539*degY+178304*nThree+151476*nOne ≤ 50490*(degK-4*db-2*dt)+47254*(degU-db-dt)+2756*(degR-db)+331092*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3 : 85832468736-116204*zDen+263453*degY+356840*nThree ≤ 100896*(degK-4*db-2*dt)+94732*(degU-db-dt)+5232*(degR-db)+336576*nLow := by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    exact .c2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
