import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48256OneK2
import ProximityPrize.SubmissionBinaryLower.G48256OneK3

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branch256One {db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ}
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hi : low ≤ nLow)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S)
    (minY : 4*zDen+2*H≤ degY)
    (hh : H=256) (b1 : degY=512) (b2 : zDen=0) (cm : joint≤1) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have paid0 := all 256 ⟨10884,13847,6756,7316,24700,568,696,0,0,0,49400,50428,32357,49400,506⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256One
  simp only [Weight.score] at paid0
  have paid1 := all 256 ⟨11009,13722,6882,7176,24700,607,666,0,0,0,29516,32387,14496,49400,504⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256OneK2
  simp only [Weight.score] at paid1
  have paid2 := all 256 ⟨108700,138331,67562,73295,247000,5672,6958,0,0,0,297175,552030,252764,335124,5054⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG48256OneK3
  simp only [Weight.score] at paid2
  have level : 256≤ H := by clear * - hh;omega
  have b0 : 4*zDen+512≤ degY := by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0 : 14755819024+5756*zDen+43803*degY+98800*nThree+64714*nOne ≤ 10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+100856*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 29482247200+11468*zDen+87609*degY+118064*nThree+57984*nOne ≤ 22018*(degK-4*db-2*dt)+54888*(degU-db-dt)+27528*(degR-db)+129548*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 147702161880+58102*zDen+438097*degY+594350*nThree+505528*nOne ≤ 108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1104060*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    exact .c7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
  · rw [max_eq_right cut] at hs41
    have q0 : 14755819024-18532*zDen+43803*degY+98800*nThree+64714*nOne ≤ 16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+100856*nLow := by
      linarith only [hk,hc,hl,hi,paid0,hs41,level,cm]
    have q1 : 29482247200-36916*zDen+87609*degY+118064*nThree+57984*nOne ≤ 34114*(degK-4*db-2*dt)+30696*(degU-db-dt)+3336*(degR-db)+129548*nLow := by
      linarith only [hk,hc,hl,hi,paid1,hs41,level,cm]
    have q2 : 147702161880-184490*zDen+438097*degY+594350*nThree+505528*nOne ≤ 169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1104060*nLow := by
      linarith only [hk,hc,hl,hi,paid2,hs41,level,cm]
    exact .c7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
