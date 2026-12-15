import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2
import ProximityPrize.SubmissionLower.R6960RescueGeometryBills

set_option Elab.async false

-- merged module R6966ProofFarSourceData
section Merged_R6966ProofFarSourceData

namespace Research6966.FarSourceData
open FarSourceArithmetic (Request)
open Lower6960

def free (i : Fin 17) : Request :=
  ⟨FreeSource.bank i, FreeSource.reserve i, (FreeSource.bank i).shape.J+1, 0, 0⟩

def helper (test : HelperSource.HelperTest) : Request :=
  ⟨HelperSource.helperBank, 10, test.slope, test.excess, test.seed⟩

def rescue (rect : Fin 4) (i : Fin 17) : Request :=
  ⟨RescueSource.bank rect i, RescueSource.reserve i, 1, RescueSource.excess rect, RescueSource.seed rect⟩

end Research6966.FarSourceData

end Merged_R6966ProofFarSourceData

-- merged module R6966ProofFarFreeChecks
section Merged_R6966ProofFarFreeChecks

namespace Research6966.FarSourceData
open FarSourceArithmetic (Checked value)
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem free0_first : value (free 0) 2500 = 7268145703125 := by decide +kernel
private theorem free0_next : value (free 0) 2501 = 7376408729595 := by decide +kernel






private theorem free1_first : value (free 1) 2500 = 10566169977600 := by decide +kernel
private theorem free1_next : value (free 1) 2501 = 10729975828800 := by decide +kernel






private theorem free2_first : value (free 2) 2500 = 16430271908080 := by decide +kernel
private theorem free2_next : value (free 2) 2501 = 16681769415560 := by decide +kernel






private theorem free3_first : value (free 3) 2500 = 21236405460230 := by decide +kernel
private theorem free3_next : value (free 3) 2501 = 21587164742080 := by decide +kernel






private theorem free4_first : value (free 4) 2500 = 31093336045930 := by decide +kernel
private theorem free4_next : value (free 4) 2501 = 31597351762194 := by decide +kernel






private theorem free5_first : value (free 5) 2500 = 40406879330580 := by decide +kernel
private theorem free5_next : value (free 5) 2501 = 41084929192104 := by decide +kernel






private theorem free6_first : value (free 6) 2500 = 66001518342930 := by decide +kernel
private theorem free6_next : value (free 6) 2501 = 67189260557724 := by decide +kernel






private theorem free7_first : value (free 7) 2500 = 133303487782080 := by decide +kernel
private theorem free7_next : value (free 7) 2501 = 135808055952723 := by decide +kernel






private theorem free8_first : value (free 8) 2500 = 442419842201400 := by decide +kernel
private theorem free8_next : value (free 8) 2501 = 451256785811832 := by decide +kernel






private theorem free9_first : value (free 9) 2500 = 131679140701032 := by decide +kernel
private theorem free9_next : value (free 9) 2501 = 134149143402486 := by decide +kernel






private theorem free10_first : value (free 10) 2500 = 808001622327240 := by decide +kernel
private theorem free10_next : value (free 10) 2501 = 824969118911212 := by decide +kernel






private theorem free11_first : value (free 11) 2500 = 3532829609178400 := by decide +kernel
private theorem free11_next : value (free 11) 2501 = 3616357064951636 := by decide +kernel






private theorem free12_first : value (free 12) 2500 = 3202757854075344 := by decide +kernel
private theorem free12_next : value (free 12) 2501 = 3276935010864703 := by decide +kernel






private theorem free13_first : value (free 13) 2500 = 11097452075067252 := by decide +kernel
private theorem free13_next : value (free 13) 2501 = 11375372834708342 := by decide +kernel






private theorem free14_first : value (free 14) 2500 = 83095799901290500 := by decide +kernel
private theorem free14_next : value (free 14) 2501 = 85381953778954055 := by decide +kernel






private theorem free15_first : value (free 15) 2500 = 98068442122375360 := by decide +kernel
private theorem free15_next : value (free 15) 2501 = 100756157138732840 := by decide +kernel






private theorem free16_first : value (free 16) 2500 = 357338824773737328 := by decide +kernel
private theorem free16_next : value (free 16) 2501 = 367663243703907264 := by decide +kernel






end Research6966.FarSourceData

end Merged_R6966ProofFarFreeChecks
