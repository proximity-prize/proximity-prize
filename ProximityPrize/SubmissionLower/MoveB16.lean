import ProximityPrize.SubmissionLower.MoveY16
import ProximityPrize.SubmissionLower.SevenMean18
import ProximityPrize.SubmissionLower.SevenMean18
import ProximityPrize.SubmissionLower.MoveProof18
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
namespace Aster71.Swell.MarkMove18
private theorem high16_6 : Reach18.High 16 6 54600000000000000 2699470 := by
  refine ⟨by decide,by decide +kernel,[⟨6140,3664,6200,107,2701321,88821544085937⟩,⟨5000,2979,5048,87,2702534,38933483061574⟩,⟨5620,3357,5680,98,2718536,62574354344783⟩,⟨2601,1540,2630,45,2755605,2828191012589⟩,⟨4857,2972,4978,86,2841223,37631868802584⟩,⟨3547,2220,3660,61,3027907,11630506424712⟩,⟨3703,2496,3939,64,3366768,17369715330821⟩,⟨3504,2523,3823,57,3922490,17791624697668⟩],?_⟩
  decide +kernel
theorem part16 : ∀ n,3≤n → n≤6 → Contact.FluxSix18.Split 16 2699470 16400 7000 n := by
  intro n h₁ h₂
  interval_cases n
  · refine ⟨_,_,_,_,_,_,_,_,_,Contact.FluxSeven18.jet_net3,by decide,by decide,?_,?_⟩
    · intro L S hi hj hp
      change 49999*S+170520604832 ≤ 73514*L+172648249797 at hp
      omega
    intro m U hm hk
    change 73514*m+10255956633 < 49999*U+73514*132145 at hk
    omega
  · refine ⟨_,_,_,_,_,_,_,_,_,Contact.FluxSeven18.jet_net4,by decide,by decide,?_,?_⟩
    · intro L S hi hj hp
      change 50000*S+173485470640 ≤ 73515*L+175178898536 at hp
      omega
    intro m U hm hk
    change 73515*m+10229174878 < 50000*U+73515*132145 at hk
    omega
  · refine ⟨_,_,_,_,_,_,_,_,_,Contact.FluxSeven18.jet_net4,by decide,by decide,?_,?_⟩
    · intro L S hi hj hp
      change 50000*S+178388087728 ≤ 73515*L+178056923658 at hp
      omega
    intro m U hm hk
    change 73515*m+10229174878 < 50000*U+73515*132145 at hk
    omega
  · refine ⟨_,_,_,_,_,_,_,_,_,Contact.FluxSeven18.jet_net4,by decide,by decide,?_,?_⟩
    · intro L S hi hj hp
      change 50000*S+179462091696 ≤ 73515*L+180934948780 at hp
      omega
    intro m U hm hk
    change 73515*m+10229174878 < 50000*U+73515*132145 at hk
    omega
private theorem grantb16thind0 : Info 0 16 6 54600000000000000 54600000000000000 54550685012 ⟨6,15,4,1,1,88209⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,300,5072906,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb16thind0_1 : Scope 0 16 6 54600000000000000 0 2112384 2699470 0 0 ⟨178295,0,262144,7798784000,0,0⟩ :=
  grantb16thind0.paid ⟨⟨720000,319663,3698855,551219,1419,0,⟨4086931784858612103335,309028592185100693942,0⟩⟩,⟨8961216423136681685918213,365675226,[(106554,138316259),(213108,251611190)]⟩⟩ (by decide +kernel)
theorem scopeb16thind0 : Scope 0 16 6 54600000000000000 0 2112384 2699470 0 0 ⟨178295,0,262144,7798784000,0,0⟩ :=
  entryb16thind0_1
theorem allb16thin : Scope 0 16 6 54600000000000000 0 2112384 2699470 0 0 ⟨178295,0,262144,7798784000,0,0⟩ :=
  scopeb16thind0
private theorem grantb16tagd0 : Info 0 16 6 54600000000000000 54600000000000000 54550685012 ⟨6,15,4,1,1,88209⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,300,5072906,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb16tagd0_1 : Scope 0 16 6 54600000000000000 1 2112384 2406895 132145 171295 ⟨178295,0,0,1028257218560,36476026880,262144⟩ :=
  grantb16tagd0.paid ⟨⟨389713,186534,2924097,432137,7110,7,⟨1108285630874123183141,0,285204698155056675163⟩⟩,⟨923915770753759142806028,203604089,[(62178,76096231),(124356,138419082)]⟩⟩ (by decide +kernel)
private theorem entryb16tagd0_2 : Scope 0 16 6 54600000000000000 1 2406896 2553183 132145 171295 ⟨178295,0,0,1028257218560,36476026880,262144⟩ :=
  grantb16tagd0.paid ⟨⟨368615,190178,2761849,405113,6593,6,⟨1028016616555350986793,0,228242725399802586763⟩⟩,⟨935162127485947685997749,207293318,[(63392,76795966),(126785,140697031)]⟩⟩ (by decide +kernel)
private theorem entryb16tagd0_3 : Scope 0 16 6 54600000000000000 1 2553184 2699470 132145 171295 ⟨178295,0,0,1028257218560,36476026880,262144⟩ :=
  grantb16tagd0.paid ⟨⟨356587,203618,2633902,391831,6419,5,⟨1111197852205626609162,0,210163933019622212177⟩⟩,⟨1126884518750834059669710,221535975,[(67872,81103001),(135745,150038201)]⟩⟩ (by decide +kernel)
theorem scopeb16tagd0 : Scope 0 16 6 54600000000000000 1 2112384 2699470 132145 171295 ⟨178295,0,0,1028257218560,36476026880,262144⟩ :=
  (Scope.joinL entryb16tagd0_1 (Scope.joinL entryb16tagd0_2 entryb16tagd0_3))
theorem allb16tag : Scope 0 16 6 54600000000000000 1 2112384 2699470 132145 171295 ⟨178295,0,0,1028257218560,36476026880,262144⟩ :=
  scopeb16tagd0
theorem bound_16_6 : Contact.Bound18 16 6 54600 :=
  Contact.FluxSix18.settle_split high16_6 moneyb16 (by decide) (by decide) part16
    allb16thin allb16tag
end Aster71.Swell.MarkMove18
