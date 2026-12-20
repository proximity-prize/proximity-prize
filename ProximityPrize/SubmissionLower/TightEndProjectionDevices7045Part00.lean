import ProximityPrize.SubmissionLower.TightEndProjectionRank7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def tightEnddev002 : Device := ⟨⟨89,122,35,35,12,7,100⟩, 8500000, 12⟩
theorem tightEnddev002_ok : proved 3201 3439 tightEnddev002 := by
  change skewCheck 3201 3439 8500000 12 ⟨89,122,35,35,12,7,100⟩ = true
  exact skewCheck_of_vals tightEndstats001 tightEndrank001 tightEndug002 tightEndug001 (by decide +kernel)

def tightEnddev003 : Device := ⟨⟨64,88,25,25,9,4,99⟩, 8500000, 9⟩
theorem tightEnddev003_ok : proved 3201 3439 tightEnddev003 := by
  change skewCheck 3201 3439 8500000 9 ⟨64,88,25,25,9,4,99⟩ = true
  exact skewCheck_of_vals tightEndstats002 tightEndrank002 tightEndug004 tightEndug003 (by decide +kernel)

def tightEnddev004 : Device := ⟨⟨51,70,19,19,7,2,108⟩, 8500000, 7⟩
theorem tightEnddev004_ok : proved 3201 3439 tightEnddev004 := by
  change skewCheck 3201 3439 8500000 7 ⟨51,70,19,19,7,2,108⟩ = true
  exact skewCheck_of_vals tightEndstats003 tightEndrank003 tightEndug006 tightEndug005 (by decide +kernel)

def tightEnddev011 : Device := ⟨⟨72,98,30,30,12,14,74⟩, 459, 1⟩
theorem tightEnddev011_ok : proved 3201 3439 tightEnddev011 := by
  change skewCheck 3201 3439 459 1 ⟨72,98,30,30,12,14,74⟩ = true
  exact skewCheck_of_vals tightEndstats004 tightEndrank004 tightEndug008 tightEndug007 (by decide +kernel)

def tightEnddev012 : Device := ⟨⟨41,56,17,17,7,4,64⟩, 229, 0⟩
theorem tightEnddev012_ok : proved 3201 3439 tightEnddev012 := by
  change skewCheck 3201 3439 229 0 ⟨41,56,17,17,7,4,64⟩ = true
  exact skewCheck_of_vals tightEndstats005 tightEndrank005 tightEndug010 tightEndug009 (by decide +kernel)

def tightEnddev013 : Device := ⟨⟨32,44,12,12,4,1,89⟩, 229, 0⟩
theorem tightEnddev013_ok : proved 3201 3439 tightEnddev013 := by
  change skewCheck 3201 3439 229 0 ⟨32,44,12,12,4,1,89⟩ = true
  exact skewCheck_of_vals tightEndstats006 tightEndrank006 tightEndug012 tightEndug011 (by decide +kernel)


end Koala7039.Projection
