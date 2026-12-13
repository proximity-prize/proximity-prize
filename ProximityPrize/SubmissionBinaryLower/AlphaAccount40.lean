import ProximityPrize.SubmissionBinaryLower.AlphaAccount39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200

def degreeOneWeight : Weight := ⟨490,498,287,283,220,56,36,33,10,0,1164,2620,1315,0,0⟩

theorem degreeOne_row (count : ℕ) (degR zDen degK degU degY nLow nOne nThree K c Λ X V low joint S bonus : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ 0)
    (hx : 4*X ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price .e zDen degY)
    (hi : low ≤ nLow)
    (hb : bonus ≤ (count:ℤ))
    (h : 0 ≤ degreeOneWeight.score K degU (524288+zDen-degR) (524288+zDen) degY c Λ X V zDen
      nThree low nOne joint S + 777*bonus) :
    9000 ≤ count ∨
       (7500 ≤ count ∧ (2280*524288+1152*zDen+711*degY+4656*nThree+5260*nOne ≤ 980*degK+1992*degU+1148*degR+10480*nLow+3108*9000)) ∨
       (2280*524288+1152*zDen+711*degY+4656*nThree+5260*nOne ≤ 980*degK+1992*degU+1148*degR+10480*nLow+3108*7500) := by
  by_cases large : 9000≤count
  · exact Or.inl large
  right
  by_cases middle : 7500≤count
  · refine Or.inl ⟨middle,?_⟩
    have sm : bonus≤9000 := by omega
    simp only [degreeOneWeight,Weight.score] at h
    simp only [FifthJet.Price] at hv
    linarith only [hk,hc,hl,hx,hi,hv,h,sm]
  right
  have sm : bonus≤7500 := by omega
  simp only [degreeOneWeight,Weight.score] at h
  simp only [FifthJet.Price] at hv
  linarith only [hk,hc,hl,hx,hi,hv,h,sm]

def degreeDWeight : Weight := ⟨584,404,265,306,168,49,39,44,9,26,1164,2620,1315,0,0⟩

theorem degreeD_row (count : ℕ) (degR zDen degK degU degY nLow nOne nThree K c Λ X V low joint S bonus : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ 0)
    (hx : 4*X ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price .d zDen degY)
    (hi : low ≤ nLow)
    (hb : bonus ≤ (count:ℤ))
    (h : 0 ≤ degreeDWeight.score K degU (524288+zDen-degR) (524288+zDen) degY c Λ X V zDen
      nThree low nOne joint S + 849*bonus) :
    9000 ≤ count ∨
       (7500 ≤ count ∧ (2284*524288+1344*zDen+543*degY+4656*nThree+5260*nOne ≤ 1168*degK+1616*degU+1060*degR+10480*nLow+3396*9000)) ∨
       (2284*524288+1344*zDen+543*degY+4656*nThree+5260*nOne ≤ 1168*degK+1616*degU+1060*degR+10480*nLow+3396*7500) := by
  by_cases large : 9000≤count
  · exact Or.inl large
  right
  by_cases middle : 7500≤count
  · refine Or.inl ⟨middle,?_⟩
    have sm : bonus≤9000 := by omega
    simp only [degreeDWeight,Weight.score] at h
    simp only [FifthJet.Price] at hv
    linarith only [hk,hc,hl,hx,hi,hv,h,sm]
  right
  have sm : bonus≤7500 := by omega
  simp only [degreeDWeight,Weight.score] at h
  simp only [FifthJet.Price] at hv
  linarith only [hk,hc,hl,hx,hi,hv,h,sm]

theorem row40_of_scores (count : ℕ) (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (degR zDen degK degU degY nLow nOne nThree K c Λ X V low joint S : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ 0)
    (hx : 4*X ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hj : t=.sp → joint ≤ 256)
    (hzz : 0 ≤ zDen)
    (hs41 : 2*S ≤ k.price42 zDen (degY-4*zDen) (8*zDen+2*degK-4*degU-4*degR))
    (h : 0 ≤ (tariff39 t d k).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ X V zDen
      nThree low nOne joint S)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256)
    (special : t=.h32 → d=.e → 9000 ≤ count ∨
       (7500 ≤ count ∧ (2280*524288+1152*zDen+711*degY+4656*nThree+5260*nOne ≤ 980*degK+1992*degU+1148*degR+10480*nLow+3108*9000)) ∨
       (2280*524288+1152*zDen+711*degY+4656*nThree+5260*nOne ≤ 980*degK+1992*degU+1148*degR+10480*nLow+3108*7500))
    (specialD : t=.h32 → d=.d → 9000 ≤ count ∨
       (7500 ≤ count ∧ (2284*524288+1344*zDen+543*degY+4656*nThree+5260*nOne ≤ 1168*degK+1616*degU+1060*degR+10480*nLow+3396*9000)) ∨
       (2284*524288+1344*zDen+543*degY+4656*nThree+5260*nOne ≤ 1168*degK+1616*degU+1060*degR+10480*nLow+3396*7500)) :
    t.row40 count degR zDen degK degU degY nLow nOne nThree := by
  exact row_of_scores t d k degR zDen degK degU degY nLow nOne nThree K c Λ X V low joint S hk hc hl hx hv hi hj hzz hs41 h skip41

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
